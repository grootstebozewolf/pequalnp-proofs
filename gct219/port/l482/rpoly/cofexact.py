#!/usr/bin/env python3
"""t532u step 3: exact per-fact cofactors for the dependency cone of a route-B chain.
Replays chain_<LEAF>_p<i>.json for i in PIS with macsolve factstrack (per-fact cofactors), keeps the cone of the final
certificate, CRT + rational reconstruction (stability: all primes vs all but the last), then exact verification over QQ
(python-flint fmpq_mpoly) of every cone fact  f_j = Σ c·m·g  and of the final  1 = Σ c·m·g.
Writes cert_<LEAF>.json: {vars, gens(orig, integer), cone:[fact idx], facts:{idx: [[mono, "num/den"]]},
 cofs:{idx: [[gen idx, mono, "num/den"]]}, final:[[gen idx, mono, "num/den"]]}.  Deterministic.
Usage: cofexact.py LEAF NPRIMES"""
import os, sys, json, subprocess, time
from fractions import Fraction
import flint
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'extract'))
from mac4run import PR, M4, ratrec
from cofsize import run
def replay(leaf, pi, cone=None):
    d = json.load(open(os.path.join(M4, leaf + '.json'))); nv = len(d['vars'])
    ch = json.load(open(os.path.join(M4, f'chain_{leaf}_p{pi}.json'))); p = ch['p']; D = ch['D']; K = ch['K']
    orig = [(g['deg'], [(tuple(mo), a) for mo, a in g['terms']]) for g in d['gens']]
    extra = []; cofs = {}; final = None
    for s, st in enumerate(ch['stages'] + [None], 1):
        gens = orig + extra
        if st is None:
            out = run(nv, gens, D, p, [], 1400); assert out[0].startswith('CERT'), out[0]
            n = int(out[0].split()[1]); final = {(e[0], tuple(e[1:-1])): e[-1] for e in (list(map(int, l.split())) for l in out[1:1 + n])}
            break
        out = run(nv, gens, D, p, ['factstrack', str(ch['K'])], 1400); assert out[0].startswith('NONE'), out[0]
        nf = int(out[1].split()[1]); facts = {}
        for k in range(nf):
            xs = list(map(int, out[2 + 2 * k].split())); n = xs[0]
            f = tuple((tuple(xs[1 + j * (nv + 1): 1 + j * (nv + 1) + nv]), xs[1 + j * (nv + 1) + nv]) for j in range(n))
            tr = list(map(int, out[3 + 2 * k].split()[1:])); m = tr[0]; w = nv + 2
            facts[f] = tr[1:]
        for f in st:
            gi = len(orig) + len(extra)
            if cone is None or gi in cone:
                tr = facts[tuple((tuple(m), v) for m, v in f)]; w = nv + 2
                cofs[gi] = {(tr[j * w], tuple(tr[j * w + 1: j * w + 1 + nv])): tr[j * w + 1 + nv] for j in range(len(tr) // w)}
            extra.append((max(sum(m) for m, _ in f), [(tuple(m), v) for m, v in f]))
    return d, nv, p, len(orig), extra, cofs, final
def conef(norig, cofs, final):
    need = set(); stack = [g for g, _ in final]
    while stack:
        g = stack.pop()
        if g < norig or g in need: continue
        need.add(g); stack.extend(e for e, _ in cofs[g])
    return need
def main(leaf, npr):
    T0 = time.time()
    d, nv, p0, norig, extra0, cofs0, fin0 = replay(leaf, 0)
    cone = conef(norig, cofs0, fin0)
    print('cone', len(cone), f'{time.time() - T0:.0f}s', flush=True)
    data = [(p0, {g: cofs0[g] for g in cone}, fin0, extra0)]
    for i in range(1, npr):
        _, _, p, _, ex, cf, fn = replay(leaf, i, cone)
        assert set(fn) == set(fin0) and all(set(cf[g]) == set(cofs0[g]) for g in cone), f'support differs at prime {i}'
        data.append((p, cf, fn, ex)); print('prime', i, 'ok', f'{time.time() - T0:.0f}s', flush=True)
    def lift(vals_by_prime, k):
        mod = 1; a = 0
        for (p, v) in vals_by_prime[:k]:
            a = (a + mod * ((v - a) * pow(mod, -1, p) % p)) % (mod * p); mod *= p
        return ratrec(a, mod)
    def liftall(get):
        full = lift(get, len(get)); part = lift(get, len(get) - 1)
        return full, part
    unstable = 0; fail = 0; bits = 0
    def L(get):
        nonlocal unstable, fail, bits
        f, pt = liftall(get)
        if f is None: fail += 1; return None
        if f != pt: unstable += 1
        bits = max(bits, abs(f.numerator).bit_length(), f.denominator.bit_length()); return f
    cofQ = {g: {k: L([(dd[0], dd[1][g][k]) for dd in data]) for k in cofs0[g]} for g in sorted(cone)}
    finQ = {k: L([(dd[0], dd[2][k]) for dd in data]) for k in fin0}
    factQ = {}
    for g in sorted(cone):
        j = g - norig; ms = [m for m, _ in extra0[j][1]]
        factQ[g] = {m: L([(dd[0], dict(dd[3][j][1])[m]) for dd in data]) for m in ms}
    print('lift: fail', fail, 'unstable(vs one prime fewer)', unstable, 'max bits', bits, f'{time.time() - T0:.0f}s', flush=True)
    if fail or unstable: sys.exit(2)
    # exact verification over QQ
    R = flint.fmpq_mpoly_ctx.get(tuple(d['vars']), 'lex') if hasattr(flint.fmpq_mpoly_ctx, 'get') else flint.fmpq_mpoly_ctx(nv, flint.Ordering.lex, d['vars'])
    def P(terms): return R.from_dict({tuple(m): flint.fmpq(c.numerator, c.denominator) if isinstance(c, Fraction) else flint.fmpq(c) for m, c in terms})
    G = {i: P([(tuple(mo), a) for mo, a in g['terms']]) for i, g in enumerate(d['gens'])}
    for g in sorted(cone): G[g] = P(list(factQ[g].items()))
    def comb(cf):
        acc = R.from_dict({})
        for (gi, mo), c in cf.items(): acc += P([(mo, c)]) * G[gi]
        return acc
    bad = [g for g in sorted(cone) if comb(cofQ[g]) != G[g]]
    one = comb(finQ)
    print('exact: facts ok', len(cone) - len(bad), '/', len(cone), 'final == 1:', one == R.from_dict({(0,) * nv: 1}), f'{time.time() - T0:.0f}s', flush=True)
    S = lambda c: f'{c.numerator}/{c.denominator}'
    json.dump({'leaf': leaf, 'vars': d['vars'], 'norig': norig, 'cone': sorted(cone),
               'facts': {g: [[list(m), S(c)] for m, c in sorted(factQ[g].items())] for g in sorted(cone)},
               'cofs': {g: [[gi, list(m), S(c)] for (gi, m), c in sorted(cofQ[g].items())] for g in sorted(cone)},
               'final': [[gi, list(m), S(c)] for (gi, m), c in sorted(finQ.items())], 'bad': bad},
              open(f'cert_{leaf}.json', 'w'))
    print('RESULT', leaf, 'EXACT_OK' if not bad and one == R.from_dict({(0,) * nv: 1}) else 'EXACT_FAIL', flush=True)
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]))
