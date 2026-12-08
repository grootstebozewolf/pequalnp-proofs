#!/usr/bin/env python3
"""t529u route B (staged degree-D Macaulay, "finer GB split"): stage s runs the degree-D Macaulay elimination mod p on
(original generators + facts of stage s-1); if 1 is not reached, the subspace of the Macaulay span of degree <= K
(pivot rows with leading degree <= K, macsolve `facts K`) is put in RREF and becomes the fact set of stage s.
Each fact has a degree-<=D certificate over the previous stage, so a chain ending in 1 is a staged Nullstellensatz proof.
Stops on FOUND, on no rank growth (STUCK), or after S stages. Usage: mac6stage.py LEAF D K S PRIMEIDX"""
import os, sys, json, subprocess, time
import flint
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mac4run import PR, M4
def runm(nv, gens, D, p, K, TL):
    lines = [f'{p} {nv} {D} {len(gens)}']
    for dg, ts in gens:
        lines.append(f'{dg} {len(ts)}')
        for mo, a in ts: lines.append(' '.join(map(str, mo)) + f' {a % p}')
    r = subprocess.run([os.path.join(M4, 'macsolve'), 'facts', str(K)], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=TL)
    out = r.stdout.split('\n')
    if out[0].startswith('FOUND'): return 'FOUND', out[1], None
    facts = []
    if len(out) > 1 and out[1].startswith('FACTS'):
        for ln in out[2:2 + int(out[1].split()[1])]:
            xs = list(map(int, ln.split())); n = xs[0]; t = []
            for k in range(n):
                blk = xs[1 + k * (nv + 1): 1 + (k + 1) * (nv + 1)]; t.append((tuple(blk[:nv]), blk[nv]))
            facts.append(t)
    return 'NONE', out[0], facts
def main(leaf, D, K, S, pi, TL=700):
    d = json.load(open(os.path.join(M4, leaf + '.json'))); nv = len(d['vars']); p = PR[pi]
    orig = [(g['deg'], [(tuple(mo), a) for mo, a in g['terms']]) for g in d['gens']]
    extra = []; saved = []; prank = -1; hist = []; T0 = time.time(); TOT = int(os.environ.get('MAC6_TOTAL', '700'))
    for s in range(1, S + 1):
        left = TOT - (time.time() - T0)
        if left < 5: print(leaf, 'TIMEOUT total', TOT, flush=True); return 'T', hist
        t = time.time()
        try: st, info, facts = runm(nv, orig + extra, D, p, K, min(TL, left))
        except subprocess.TimeoutExpired: print(leaf, f'stage {s} TIMEOUT', flush=True); return 'T', hist
        dt = time.time() - t
        if st == 'FOUND':
            hist.append((s, 'FOUND', round(dt))); print(leaf, f'D={D} K={K} stage {s} FOUND {dt:.0f}s', info, flush=True); return 'FOUND', hist
        # base = degree-<=K Macaulay span of the current generators (their own shifts); new facts = sparse pivot rows
        # of the degree-D span that are independent of base (chosen sparsest-first), added as generators (t529u v2).
        _, _, base = runm(nv, orig + extra, K, p, K, max(5, min(TL, TOT - (time.time() - T0))))
        allf = base + sorted(facts, key=len)
        mons = sorted({m for f in allf for m, _ in f}, key=lambda m: (-sum(m), m))
        ix = {m: i for i, m in enumerate(mons)}
        Mt = flint.nmod_mat(len(mons), len(allf), p)
        for c, f in enumerate(allf):
            for m, v in f: Mt[ix[m], c] = v
        R, rk = Mt.rref()
        piv = []; row = 0
        for c in range(len(allf)):
            if row < rk and int(R[row, c]) != 0 and all(int(R[row, cc]) == 0 for cc in range(c)): piv.append(c); row += 1
        new = [allf[c] for c in piv if c >= len(base)]
        hist.append((s, rk, len(base), len(new), len(orig + extra), round(dt)))
        print(leaf, f'D={D} K={K} stage {s} NONE span(deg<={K}) {rk} base {len(base)} new {len(new)} gens {len(orig + extra)} {dt:.0f}s', flush=True)
        if not new: print(leaf, 'STUCK', flush=True); return 'STUCK', hist
        for f in new: extra.append((max(sum(m) for m, _ in f), f))
        if os.environ.get('MAC6_SAVE'):  # t529u exact pipeline: keep the chain (new facts per stage, lead-normalised mod p)
            saved.append([[[list(m), v] for m, v in f] for f in new])
            json.dump({'leaf': leaf, 'p': p, 'D': D, 'K': K, 'vars': d['vars'], 'stages': saved}, open(os.environ['MAC6_SAVE'], 'w'))
    return 'MAXSTAGE', hist
if __name__ == '__main__':
    a = sys.argv; r = main(a[1], int(a[2]), int(a[3]), int(a[4]), int(a[5]), int(os.environ.get('MAC6_TL', '700')))
    print('RESULT', a[1], r[0], r[1], flush=True)
