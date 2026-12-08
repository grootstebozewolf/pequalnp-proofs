#!/usr/bin/env python3
"""t532u step 3 (size probe): replay the saved route-B chain of LEAF at prime index PI with per-fact cofactor
tracking (macsolve factstrack), and report per-stage cofactor sizes and product counts (= work for an exact check).
Usage: cofsize.py LEAF PI [OUTJSON]"""
import os, sys, json, subprocess, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'extract'))
from mac4run import PR, M4
MS = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'macsolve_t')
def run(nv, gens, D, p, mode, TL):
    lines = [f'{p} {nv} {D} {len(gens)}']
    for dg, ts in gens:
        lines.append(f'{dg} {len(ts)}')
        for mo, a in ts: lines.append(' '.join(map(str, mo)) + f' {a % p}')
    r = subprocess.run([MS] + mode, input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=TL)
    return r.stdout.split('\n')
def main(leaf, pi, outj=None):
    d = json.load(open(os.path.join(M4, leaf + '.json'))); nv = len(d['vars'])
    ch = json.load(open(os.path.join(M4, f'chain_{leaf}_p{pi}.json'))); p = ch['p']; D = ch['D']; K = ch['K']
    orig = [(g['deg'], [(tuple(mo), a) for mo, a in g['terms']]) for g in d['gens']]
    extra = []; rep = []; allent = []; T0 = time.time(); TL = int(os.environ.get('COF_TL', '700'))
    for s, st in enumerate(ch['stages'] + [None], 1):
        gens = orig + extra; t = time.time()
        if st is None:
            out = run(nv, gens, D, p, [], TL)
            assert out[0].startswith('CERT'), out[0]
            n = int(out[0].split()[1]); ent = [list(map(int, l.split())) for l in out[1:1 + n]]
            prod = sum(len(gens[e[0]][1]) for e in ent)
            allent.append(('final', ent))
            rep.append({'stage': s, 'final': True, 'cof_terms': n, 'products': prod, 'gens': len(gens), 'sec': round(time.time() - t)})
            print(rep[-1], flush=True); break
        out = run(nv, gens, D, p, ['factstrack', str(K)], TL)
        assert out[0].startswith('NONE'), out[0]
        nf = int(out[1].split()[1]); facts = {}
        for k in range(nf):
            xs = list(map(int, out[2 + 2 * k].split())); n = xs[0]
            f = tuple((tuple(xs[1 + j * (nv + 1): 1 + j * (nv + 1) + nv]), xs[1 + j * (nv + 1) + nv]) for j in range(n))
            tr = list(map(int, out[3 + 2 * k].split()[1:])); m = tr[0]; w = nv + 2
            facts[f] = [tr[1 + j * w: 1 + (j + 1) * w] for j in range(m)]
        cof = []; prod = 0
        for f in st:
            key = tuple((tuple(m), v) for m, v in f)
            ent = facts[key]; cof.append(len(ent)); allent.append((len(orig) + len(extra) + len(cof) - 1, ent)); prod += sum(len(gens[e[0]][1]) for e in ent)
        rep.append({'stage': s, 'facts': len(st), 'cof_terms': sum(cof), 'cof_max': max(cof), 'products': prod, 'gens': len(gens), 'sec': round(time.time() - t)})
        print(rep[-1], flush=True)
        for f in st: extra.append((max(sum(m) for m, _ in f), [(tuple(m), v) for m, v in f]))
    # dependency cone of the final certificate: only these facts need exact cofactors
    cofs = {gi: ent for gi, ent in allent if gi != 'final'}; need = set(); stack = [e[0] for e in allent[-1][1]]
    while stack:
        g = stack.pop()
        if g < len(orig) or g in need: continue
        need.add(g); stack.extend(e[0] for e in cofs[g])
    gl = [len(t) for _, t in orig + extra]
    cone_prod = sum(gl[e[0]] for g in need for e in cofs[g]) + sum(gl[e[0]] for e in allent[-1][1])
    cone_cof = sum(len(cofs[g]) for g in need) + len(allent[-1][1])
    print('CONE facts', len(need), 'of', len(extra), 'cof_terms', cone_cof, 'products', cone_prod, 'orig used', len({e[0] for g in need for e in cofs[g] if e[0] < len(orig)}), flush=True)
    rep.append({'cone_facts': len(need), 'cone_cof_terms': cone_cof, 'cone_products': cone_prod, 'cone': sorted(need)})
    tot = sum(r.get('products', 0) for r in rep)
    print('TOTAL products', tot, 'cof_terms', sum(r.get('cof_terms', 0) for r in rep), f'{time.time() - T0:.0f}s', flush=True)
    if outj: json.dump(rep, open(outj, 'w'))
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else None)
