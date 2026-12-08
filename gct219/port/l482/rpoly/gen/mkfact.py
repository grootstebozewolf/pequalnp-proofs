#!/usr/bin/env python3
"""t532u: emit a Lean slice proving `RK.eval x nv F_j = 0` for cone facts j of a route-B certificate, from the
hypotheses that their dependencies vanish. Integer scaling: every fact is stored as D_j·f_j (primitive in D_j), cofactors
rescaled accordingly. Deterministic (byte-identical on rerun). Usage: mkfact.py LEAF OUTNAME j1 [j2 ...]"""
import sys, json
from fractions import Fraction
from math import lcm
leaf, outn, js = sys.argv[1], sys.argv[2], [int(a) for a in sys.argv[3:]]
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
NV = len(c['vars']); B = 8 * NV
key = lambda m: sum(e << (8 * i) for i, e in enumerate(m))
F = lambda s: Fraction(*map(int, s.split('/')))
gens = {i: {tuple(m): Fraction(a) for m, a in g['terms']} for i, g in enumerate(d['gens'])}
scale = {i: Fraction(1) for i in gens}           # stored literal = scale * true polynomial
for g in c['cone']:
    f = {tuple(m): F(v) for m, v in c['facts'][str(g)]}
    cofs = [(e[0], tuple(e[1]), F(e[2])) for e in c['cofs'][str(g)]]
    Dj = lcm(*[v.denominator for v in f.values()], *[(cc / scale[gi]).denominator for gi, _, cc in cofs])
    gens[g] = {m: v * Dj for m, v in f.items()}; scale[g] = Fraction(Dj)
enc = lambda m, a: ((2 * abs(a) + (1 if a < 0 else 0)) << B) + key(m)
def lit(p):
    items = sorted(((key(m), m, a) for m, a in p.items() if a != 0))
    assert all(a.denominator == 1 for _, _, a in items)
    chunks = [items[i:i + 1000] for i in range(0, len(items), 1000)] or [[]]
    return [f"RK.decL {NV} [{', '.join(str(enc(m, int(a))) for _, m, a in ch)}]" for ch in chunks]
out = ["import RPK", "set_option profiler true", f"namespace S{outn}", ""]
need = set(); 
for j in js: need |= {e[0] for e in c['cofs'][str(j)]}
def emit(name, p):
    parts = lit(p)
    for k, s in enumerate(parts): out.append(f"noncomputable def {name}_{k} : RK.Poly := {s}")
    out.append(f"noncomputable def {name} : RK.Poly := " + ' ++ '.join(f'{name}_{k}' for k in range(len(parts))))
for gi in sorted(need | set(js)): emit(f"G{gi}", gens[gi])
for j in js:
    byg = {}
    for gi, m, cc in ((e[0], tuple(e[1]), F(e[2])) for e in c['cofs'][str(j)]):
        byg.setdefault(gi, {})[m] = byg.get(gi, {}).get(m, 0) + cc * scale[j] / scale[gi]
    deps = sorted(byg)
    for gi in deps: emit(f"C{j}_{gi}", byg[gi])
    nprod = sum(len(byg[gi]) * len(gens[gi]) for gi in deps)
    out.append(f"-- fact {j}: {len(deps)} generators, {sum(len(v) for v in byg.values())} cofactor terms, {nprod} products, {len(gens[j])} result terms")
    out.append(f"theorem chk{j} : RK.checkComb {NV} [{', '.join(f'(C{j}_{gi}, G{gi})' for gi in deps)}] G{j} = true := by decide +kernel")
    hs = ' '.join(f"(h{gi} : RK.eval x {NV} G{gi} = 0)" for gi in deps)
    out.append(f"theorem fact{j} {{R : Type*}} [CommRing R] (x : Nat → R) {hs} : RK.eval x {NV} G{j} = 0 :=")
    out.append(f"  RK.checkComb_sound chk{j} (by")
    out.append(f"    intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
    out.append(f"    rcases hcg with {'|'.join(['h'] * len(deps))} <;> subst h <;> assumption)")
out += [f"#print axioms fact{j}" for j in js] + [f"end S{outn}", ""]
open(f'{outn}.lean', 'w').write('\n'.join(out))
