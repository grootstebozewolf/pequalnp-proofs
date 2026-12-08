#!/usr/bin/env python3
"""t550u: FAST chained variant (RPF: raw Int.ofNat/Int.negSucc literals, recursor-based ops, RF.checkCombF). Derived from t549u chained variant of mkfact.py. Fact j's certificate Σ_t c_t·m_t·g_{i_t} is cut into chunks of CH single-term
cofactors; Python supplies every partial sum S_k as an integer literal, and each step is one small kernel check
  checkComb nv ((1, S_{k-1}) :: chunk_k) S_k = true      (S_0 = [], S_last = G_j)
so the kernel never builds a deep lazy merge tree. Soundness: RK.checkComb_sound, applied step by step.
Deterministic. Usage: mkchainF.py LEAF OUTNAME PRODUCT_BUDGET_PER_STEP j1 [j2 ...]   (several facts share one file; deps must come earlier)"""
import sys, json
from fractions import Fraction
from math import lcm
from collections import defaultdict
leaf, outn, CH, js = sys.argv[1], sys.argv[2], int(sys.argv[3]), [int(a) for a in sys.argv[4:]]
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
NV = len(c['vars']); B = 8 * NV
key = lambda m: sum(e << (8 * i) for i, e in enumerate(m))
F = lambda s: Fraction(*map(int, s.split('/')))
gens = {i: {key(m): Fraction(a) for m, a in g['terms']} for i, g in enumerate(d['gens'])}
scale = {i: Fraction(1) for i in gens}
for g in c['cone']:
    f = {key(m): F(v) for m, v in c['facts'][str(g)]}
    cofs = [(e[0], F(e[2])) for e in c['cofs'][str(g)]]
    Dj = lcm(*[v.denominator for v in f.values()], *[(cc / scale[gi]).denominator for gi, cc in cofs])
    gens[g] = {m: v * Dj for m, v in f.items()}; scale[g] = Fraction(Dj)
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
need = set()
for j in js: need |= {e[0] for e in c['cofs'][str(j)]}
base = sorted(need - set(js))
for gi in sorted(need | set(js)): emit(f"G{gi}", gens[gi])
pf = ["variable {R : Type*} [CommRing R] (x : Nat → R)"] + [f"variable (h{gi} : RK.eval x {NV} G{gi} = 0)" for gi in base] + ["include " + ' '.join(f'h{gi}' for gi in base)]
stats = []
for j in js:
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
        hyps = ([prev] if prev else []) + [f'G{gi}' for gi in sorted(byg)]
        npieces = len(ch) + (1 if prev else 0)
        out.append(f"theorem c{j}_{nst} : RF.checkCombF {NV} {npieces} [{', '.join(pairs)}] {name} = true := by decide +kernel")
        tn = f"fact{j}" if last else f"z{j}_{nst}"
        hz = {h: (f"(z{j}_{nst - 1} x {' '.join('h' + str(g) for g in base)})" if h == prev else f"h{h[1:]}") for h in hyps}
        pf.append(f"theorem {tn} : RK.eval x {NV} {name} = 0 := by")
        pf.append(f"  refine RF.checkCombF_sound c{j}_{nst} ?_")
        pf.append(f"  intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
        pf.append(f"  rcases hcg with {'|'.join(['h'] * len(pairs))} <;> subst h")
        for h in [prev] if prev else []: pass
        pf.append(f"  all_goals first | exact {hz[prev]} | assumption" if prev else "  all_goals assumption")
        prev = name; nst += 1
    stats.append((j, len(items), nst))
    if j != js[-1] and False: pass
out += pf + [f"#print axioms {outn}.fact{j}" for j in js] + [f"end {outn}", ""]
open(f'{outn}.lean', 'w').write('\n'.join(out))
print(stats)
