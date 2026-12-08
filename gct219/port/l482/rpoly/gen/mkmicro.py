#!/usr/bin/env python3
"""t550u: per-primitive kernel microbenchmarks for RPK (deterministic). N items of realistic shape (26 vars, degree <= 3,
73-bit coefficients). One theorem per file so the profiler time is that primitive alone."""
import random
NV = 26; N = 2000; B = 8 * NV
rng = random.Random(550)
def rmon():
    m = [0] * NV
    for _ in range(rng.randint(0, 3)): m[rng.randrange(NV)] += 1
    return sum(e << (8 * i) for i, e in enumerate(m))
terms = sorted({rmon(): rng.randint(-(1 << 73), 1 << 73) for _ in range(4 * N)}.items())[:N]
terms2 = sorted({rmon() + 1: rng.randint(-(1 << 73), 1 << 73) for _ in range(4 * N)}.items())[:N]  # +1: x0 exponent, keys disjoint-ish
enc = lambda k, a: ((2 * abs(a) + (1 if a < 0 else 0)) << B) + k
lit = lambda ts: '[' + ', '.join(str(enc(k, a)) for k, a in ts) + ']'
rawlit = lambda ts: '[' + ', '.join(f'(Int.ofNat {a}, {k})' if a >= 0 else f'(Int.negSucc {-a - 1}, {k})' for k, a in ts) + ']'
hdr = "import RPK\nset_option profiler true\nset_option profiler.threshold 1\n"
def chunks(name, s_items, f):
    out = []
    for i in range(0, len(s_items), 500): out.append(f"noncomputable def {name}{i // 500} : RK.Poly := {f(s_items[i:i + 500])}")
    out.append(f"noncomputable def {name} : RK.Poly := " + ' ++ '.join(f'{name}{i // 500}' for i in range(0, len(s_items), 500)))
    return '\n'.join(out) + '\n'
data = chunks('P', terms, lambda t: 'RK.decL 26 ' + lit(t)) + chunks('Q', terms2, lambda t: 'RK.decL 26 ' + lit(t))
raw = chunks('P', terms, rawlit) + chunks('Q', terms2, rawlit)
tests = {
 'M0': (data, "-- baseline: walk the list (decode only keys)\ntheorem m : (P.foldl (fun a t => a + t.2) 0 == 0) = false := by decide +kernel"),
 'M1': (data, "-- coefficient multiplication (Int, 73-bit), 2000x\ntheorem m : (P.foldl (fun a t => a + t.1 * t.1) 0 == 0) = false := by decide +kernel"),
 'M2': (data, "-- monomial multiplication (Nat.add of packed keys) + compare (Nat.blt), 2000x\ntheorem m : (P.foldl (fun a t => bif Nat.blt (t.2 + t.2) a then a else t.2 + t.2) 0 == 0) = false := by decide +kernel"),
 'M3': (data, f"-- merge {N}+{N} decoded terms (RK.add)\ntheorem m : (RK.add P Q).length > 0 := by decide +kernel"),
 'M4': (raw, f"-- merge {N}+{N} raw-literal terms (Int.ofNat/Int.negSucc, no decL)\ntheorem m : (RK.add P Q).length > 0 := by decide +kernel"),
 'M5': (data, f"-- mulTerm: one term times {N}-term poly\ntheorem m : (RK.mulTerm 12345678901234567890 (2^8) P).length = {N} := by decide +kernel"),
 'M6': (data, f"-- final equality of two equal {N}-term polys\ntheorem m : (P == P) = true := by decide +kernel"),
 'M7': (data, f"-- final equality, structurally different but equal lists (P ++ [] vs P)\ntheorem m : ((P ++ []) == P) = true := by decide +kernel"),
}
for k, (d, t) in tests.items(): open(f'{k}.lean', 'w').write(hdr + f"namespace {k}\n" + d + t + f"\nend {k}\n")
