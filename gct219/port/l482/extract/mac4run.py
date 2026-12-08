#!/usr/bin/env python3
"""t528u route A, step 2: modular degree-D Macaulay solve (mac4/macsolve, C++) over several 31-bit primes, CRT +
rational reconstruction, exact re-verification over QQ (sympy ring) of 1 = sum c_{i,m} m g_i in the eliminated system.
Usage: mac4run.py LEAF [D] [maxprimes]. Writes ../mac4/LEAF.cert.json (status E-mod-p / exact) and prints a summary."""
import os, sys, json, subprocess, time
import sympy as sp
from sympy import QQ
from sympy.polys.rings import ring
HERE = os.path.dirname(os.path.abspath(__file__)); M4 = os.path.join(HERE, '..', 'mac4')
PR = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549, 2147483543, 2147483497, 2147483489,
      2147483477, 2147483423, 2147483399, 2147483353, 2147483323, 2147483269, 2147483249, 2147483237, 2147483179,
      2147483171, 2147483137, 2147483123, 2147483077, 2147483069, 2147483059, 2147483053, 2147483033, 2147483029,
      2147482951, 2147482949, 2147482943, 2147482937, 2147482921, 2147482877, 2147482873, 2147482867, 2147482859]
def modrun(d, D, p):
    nv = len(d['vars']); lines = [f"{p} {nv} {D} {len(d['gens'])}"]
    for g in d['gens']:
        lines.append(f"{g['deg']} {len(g['terms'])}")
        for mo, a in g['terms']: lines.append(' '.join(map(str, mo)) + f' {a % p}')
    t = time.time()
    r = subprocess.run([os.path.join(M4, 'macsolve')], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    out = r.stdout.split('\n')
    if not out[0].startswith('CERT'): return None, out[0], time.time() - t, r.stderr.split('\n')[0]
    k = int(out[0].split()[1]); cert = {}
    for ln in out[1:1 + k]:
        xs = list(map(int, ln.split())); cert[(xs[0], tuple(xs[1:-1]))] = xs[-1]
    return cert, out[1 + k], time.time() - t, r.stderr.split('\n')[0]
def ratrec(a, m):
    # rational reconstruction of a mod m, |num|,den <= sqrt(m/2)
    import math
    B = math.isqrt(m // 2); r0, r1, s0, s1 = m, a % m, 0, 1
    while r1 > B: q = r0 // r1; r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    if s1 == 0 or abs(s1) > B: return None
    from fractions import Fraction
    f = Fraction(r1, s1)
    return f if math.gcd(abs(f.numerator), f.denominator) == 1 else None
def main(leaf, D=4, maxp=12):
    d = json.load(open(os.path.join(M4, leaf + '.json')))
    t0 = time.time(); log = []
    res = []; mod = 1; acc = None; ph = None; rec = None
    for p in PR[:maxp]:
        cert, tail, dt, info = modrun(d, D, p)
        log.append(f'p={p} {"CERT" if cert else tail} {dt:.1f}s {info} {tail if cert else ""}')
        print(leaf, log[-1], flush=True)
        if cert is None: break
        h = tail.split()[1]
        if ph is None: ph = h
        elif h != ph: log.append(f'pivot structure differs at p={p} (unlucky prime), skipped'); continue
        if acc is None: acc = {k: v for k, v in cert.items()}; keys = set(cert)
        else:
            if set(cert) != keys: log.append(f'support differs at p={p}, skipped'); continue
            for k in keys:  # CRT
                a, b = acc[k], cert[k]; acc[k] = (a + mod * ((b - a) * pow(mod, -1, p) % p)) % (mod * p)
        mod = mod * p if mod > 1 or acc is not None else p
        if mod == p and len(res) == 0: pass
        res.append(p)
        if len(res) >= 2:
            cand = {k: ratrec(v, mod) for k, v in acc.items()}
            if all(v is not None for v in cand.values()):
                if rec is not None and rec == cand: break
                rec = cand
    out = {'leaf': leaf, 'D': D, 'primes': res, 'log': log, 'status': 'NONE', 'time': time.time() - t0}
    if acc is None:
        json.dump(out, open(os.path.join(M4, leaf + '.cert.json'), 'w'), sort_keys=True); return out
    out['status'] = 'E-modp'; out['nterms'] = len(acc); out['ngens_used'] = len({k[0] for k in acc})
    if rec is not None:
        vs = d['vars']; R, *X = ring(vs, QQ)
        G = [R({tuple(mo): QQ(a) for mo, a in g['terms']}) for g in d['gens']]
        tot = R.zero
        for (i, mo), c in rec.items():
            tot += G[i] * R({mo: QQ(c.numerator, c.denominator)})
        ok = tot == R.one
        out['exact'] = ok; out['status'] = 'exact-QQ' if ok else 'E-modp (lift WRONG)'
        out['maxbits'] = max(max(abs(c.numerator).bit_length(), c.denominator.bit_length()) for c in rec.values())
        out['cert'] = [[i, list(mo), str(c)] for (i, mo), c in sorted(rec.items())]
    out['time'] = time.time() - t0
    json.dump(out, open(os.path.join(M4, leaf + '.cert.json'), 'w'), sort_keys=True)
    print(leaf, out['status'], 'terms', out.get('nterms'), 'gens', out.get('ngens_used'), 'primes', len(res), 'bits', out.get('maxbits'), f"{out['time']:.0f}s", flush=True)
    return out
if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 4, int(sys.argv[3]) if len(sys.argv) > 3 else 12)
