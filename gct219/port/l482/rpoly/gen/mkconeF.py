#!/usr/bin/env python3
"""t550u step 4: whole cone of one fact as RPF kernel checks, every fact theorem with explicit hypotheses
(the generators it uses), plus `cone<J>` deriving G_J from the ORIGINAL generators of its cone only.
Same literals / chunking as mkchainF.py. Variable count NV (packing unchanged: key = sum e_i 256^i) so that
the 26 chart variables can sit in front of further atoms (bridge uses NV=44).
Deterministic. Usage: mkconeF.py LEAF OUTNAME PRODUCT_BUDGET_PER_STEP NV J"""
import sys, json
from fractions import Fraction
from math import lcm
from collections import defaultdict
leaf, outn, CH, NV, J = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
assert NV >= len(c['vars'])
key = lambda m: sum(e << (8 * i) for i, e in enumerate(m))
F = lambda s: Fraction(*map(int, s.split('/')))
gens = {i: {key(m): Fraction(a) for m, a in g['terms']} for i, g in enumerate(d['gens'])}
scale = {i: Fraction(1) for i in gens}
for g in c['cone']:
    f = {key(m): F(v) for m, v in c['facts'][str(g)]}
    cofs = [(e[0], F(e[2])) for e in c['cofs'][str(g)]]
    Dj = lcm(*[v.denominator for v in f.values()], *[(cc / scale[gi]).denominator for gi, cc in cofs])
    gens[g] = {m: v * Dj for m, v in f.items()}; scale[g] = Fraction(Dj)
norig = c['norig']
facts, orig, st = set(), set(), [J]
while st:
    g = st.pop()
    if g < norig: orig.add(g); continue
    if g in facts: continue
    facts.add(g); st.extend(e[0] for e in c['cofs'][str(g)])
facts, orig = sorted(facts), sorted(orig)
raw = lambda k, a: f'(Int.ofNat {a}, {k})' if a >= 0 else f'(Int.negSucc {-a - 1}, {k})'
def lit(p):
    items = sorted((k, int(a)) for k, a in p.items() if a != 0)
    chunks = [items[i:i + 500] for i in range(0, len(items), 500)] or [[]]
    return [f"[{', '.join(raw(k, a) for k, a in ch)}]" for ch in chunks]
out = ["import RPF", "set_option profiler true", f"namespace {outn}", ""]
def emit(name, p):
    parts = lit(p)
    for k, s in enumerate(parts): out.append(f"noncomputable def {name}_{k} : RK.Poly := {s}")
    out.append(f"noncomputable def {name} : RK.Poly := " + ' ++ '.join(f'{name}_{k}' for k in range(len(parts))))
for gi in orig + facts: emit(f"G{gi}", gens[gi])
pf = ["variable {R : Type*} [CommRing R]"]
stats = []
for j in facts:
    deps = sorted({e[0] for e in c['cofs'][str(j)]})
    binders = ' '.join(f'(h{g} : RK.eval x {NV} G{g} = 0)' for g in deps)
    hargs = ' '.join(f'h{g}' for g in deps)
    items = []
    for e in c['cofs'][str(j)]:
        gi, k, cc = e[0], key(e[1]), F(e[2]) * scale[j] / scale[e[0]]
        assert cc.denominator == 1; items.append((gi, k, int(cc)))
    items.sort()
    S = defaultdict(int); prev = None; nst = 0
    chunks = []; cur_ch = []; cur_p = 0
    for it in items:
        np_ = len(gens[it[0]])
        if cur_ch and cur_p + np_ > CH: chunks.append(cur_ch); cur_ch = []; cur_p = 0
        cur_ch.append(it); cur_p += np_
    if cur_ch: chunks.append(cur_ch)
    for ci, ch in enumerate(chunks):
        for gi, k, a in ch:
            for kk, b in gens[gi].items(): S[k + kk] += a * int(b)
        last = ci == len(chunks) - 1
        cur = {k: v for k, v in S.items() if v}
        if last: assert cur == {k: int(v) for k, v in gens[j].items()}, f'fact {j} mismatch'
        name = f"G{j}" if last else f"S{j}_{nst}"
        if not last: emit(name, cur)
        byg = defaultdict(dict)
        for gi, k, a in ch: byg[gi][k] = byg[gi].get(k, 0) + a
        cofl = lambda dct: '[' + ', '.join(raw(k, a) for k, a in sorted(dct.items()) if a) + ']'
        pairs = [f"({cofl(byg[gi])}, G{gi})" for gi in sorted(byg)] + ([f"([(Int.ofNat 1, 0)], {prev})"] if prev else [])
        npieces = len(ch) + (1 if prev else 0)
        out.append(f"theorem c{j}_{nst} : RF.checkCombF {NV} {npieces} [{', '.join(pairs)}] {name} = true := by decide +kernel")
        tn = f"fact{j}" if last else f"z{j}_{nst}"
        pf.append(f"theorem {tn} (x : Nat → R) {binders} : RK.eval x {NV} {name} = 0 := by")
        pf.append(f"  refine RF.checkCombF_sound c{j}_{nst} ?_")
        pf.append(f"  intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
        pf.append(f"  rcases hcg with {'|'.join(['h'] * len(pairs))} <;> subst h")
        pf.append(f"  all_goals first | exact (z{j}_{nst - 1} x {hargs}) | assumption" if prev else "  all_goals assumption")
        prev = name; nst += 1
    stats.append((j, len(items), nst))
pf.append(f"/-- G{J} from the original generators of its cone only. -/")
pf.append(f"theorem cone{J} (x : Nat → R) " + ' '.join(f'(h{g} : RK.eval x {NV} G{g} = 0)' for g in orig) + f" : RK.eval x {NV} G{J} = 0 := by")
for j in facts:
    deps = sorted({e[0] for e in c['cofs'][str(j)]})
    pf.append(f"  have h{j} := fact{j} x {' '.join('h' + str(g) for g in deps)}")
pf.append(f"  exact h{J}")
out += pf + [f"#print axioms {outn}.cone{J}", f"end {outn}", ""]
open(f'{outn}.lean', 'w').write('\n'.join(out))
print('orig', orig, 'facts', facts, stats)
