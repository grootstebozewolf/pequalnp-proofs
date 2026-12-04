# L-gct-219 step 1: port audit (plan rev 3), dim-7 MidCase u=3

Written 2026-12-04 Europe/Amsterdam. Scratch only: nothing committed, pushed or posted.
Scratch module: `gct219/port/Port7.lean`. It imports `PEqualNP.Outside.L_gct_215` and re-declares the u=3 chain as `P7…`
(namespace `PEqualNP.Outside.L_gct_215.Ac.Af`), a copy of 215 lines 7073–7549.
Changes: `h8 : aX L = 8` → `h7 : aX L = 7`; conclusions `aX L' = 8` → `7`; hypotheses `finrank (W L i) = 6` → `5`
(aCs, aAk, aEl, sV); aCr's `(m : ∀ A, #A = 4 → r A = 5)`.

Statement: `abbrev MidCase7u3 := ∀ L : Submodule ℂ aC, aD L → aX L = 7 → ∀ i, u L i = 3 → False`
Proved by `lemma P7sV : MidCase7u3` **modulo 6 sorries** (k = 6).
`#print axioms P7sV` → `[propext, sorryAx, Classical.choice, Quot.sound]`.

Fidelity check: `Port7_fid.lean` appends 215's `sV : lT` verbatim (dim 8). It compiles with no sorry
(`[propext, Classical.choice, Quot.sound]`), and diff shows it identical to 215 lines 7517–7549.

## pN first: pN does NOT survive at dim 7

- Faithful pass (`Port7_pass0.lean`, aCr left with `r A = 6`): pN fails at line 115,
  `have := jP hL i; … omega`, goal `⊢ finrank (W L i) = 6`. At dim 7, jP gives finrank W = 7 + 1 − 3 = 5.
- With aCr's `m` set to the value pN can supply (`r A = 5`): pN's own omega goes through. But aCr itself now fails at two omegas:
  - dL (Port7 line 65): goal `⊢ r {x, y} ≤ 2`. From `5 + r{x,y} ≤ r{x,y,z} + r{x,y,k} ≤ 8` one gets only ≤ 3.
  - j (Port7 line 70): goal `⊢ False`. From `5 + r(∩) ≤ r{x,y} + r{z,k} ≤ 2 + 3` there is no contradiction.
- So the normalization step "η takes only the values 0 and 1" (the source of the B3/B4 split) is **not** proved at dim 7.
- The abstract aCr statement with `r A = 5` is false. Countermodel (`port/cal/acr_counter.py`): r(S) = |S| + 1 for S ≠ ∅,
  r(∅) = 0. It is submodular, r(4-set) = 5, pair ≤ 3, triple ≤ 4, and η can take 3 values. So s0/s0b cannot be closed as stated.
  Closing s0 needs extra input (the actual constraints on the rank function, or a third case "η has 3 values").
  This is a **new residual not in the plan's (a)/(b)/(c) list**. Call it **(0)**.
- The transport `aX L' = 7` (aCq) survives.

## Sorry table

| sorry id | Port7 line | 215 step it descends from | expected place (plan) | exact Lean goal | dim-6 witness value (step 4) |
|---|---|---|---|---|---|
| s0_pN_aCr_dL | 65 | aCr (7111), helper dL (7119), used by pN (7137) | not anticipated: **(0) pN/aCr normalization** | `⊢ r {x, y} ≤ 2` | witness η has 2 values (B4); no counterexample at dim 6 |
| s0b_pN_aCr_j | 70 | aCr (7111), helper j (7125), used by pN (7137) | not anticipated: **(0)** | `⊢ False` | same; abstract aCr(5) is false (countermodel) |
| sA_sV_B3 | 482 | sV (7517), case B3, `n : 4 ≤ rank W|_{0,1,2}` via vZ | **(a)** | `⊢ finrank (map (aK A) (W L' i)) + finrank (map (aK {3, 4}) (W L' i)) ≤ finrank (W L' i)` with `A = {0,1,2}`, `G : rank W|_A < 4` | witness is B4, so (a)'s case is not realized; for B3 = {0,1,2}: rank 3 |
| sB_aCs_a1 | 246 | aCs (7291), `a1 : 2 ≤ dim E` | **(b)** | `⊢ 2 ≤ finrank E`, `E = K ⊓ ker (gL 0 1 1 1)`, `K = W ⊓ ker (aK {3,4})` | dim E = 0 (normalized B3 = {0,1,2}); goal false at dim 6 |
| sC1_aAk_surj | 382 | aAk (7400) via aEl (7494), `a4 : (W).map f = ⊤` | **(c)** | `⊢ finrank (map f (W L i)) = 1 + 4` | dim f(W) = 1 of 5; goal false at dim 6 |
| sC2_aAk_ker | 385 | aAk (7400) via aEl (7494), nonzero `r ∈ W ⊓ ker f` | **(c)** | `⊢ False`, in the branch `e : W ⊓ ker f = ⊥` (context has `a4 : f(W) = ⊤`, itself sC1) | dim(W ⊓ ker f) = 3 ≠ 0; the goal `≠ ⊥` holds at the witness, but the dimension count cannot give it |

Full pp contexts (all hypotheses) are in `port/ctx/<sorry id>.txt`.

Survived at dim 7 with no sorry: aCq (dim transport), the qR call and cube-root parametrization, the B4 branch of sV
(`n : 4 ≤ rank W|_{0,1,2,3}`, via fJ kernel ≤ 1 and dim W = 5), and sV's `e : finrank W = 5`.

k = 6 named sorries: 2 at (0) pN/aCr, 1 at (a), 1 at (b), 2 at (c).
Caveat on counting: s0/s0b sit in a lemma whose abstract statement is false at dim 7. And sV's B3/B4 split is reached
only through pN, so (a)/(b)/(c) are conditional on (0).

## Step 2: mapping the 62 open charts

The "62" is Subcase C at the end of R27: 180 − 118 exact E = 62 = 3 E_modStd + 26 Mp_only + 33 unresolved
(reconstructed from r17/r18/r19/r20/r21/r24/r26 summaries; status counts match). After R28, 5 of them are exact E, so **57** C charts are not exact now.

What the labels mean (r14/gen_ab.py, r17 summary):
- `Cab` = Subcase C: dim X_0 = 2, plus two extra vectors y1, y2 with s(y1) = 1, s(y2) = η.
- `m` = the η-stratum, η = (0,…,0, 1 at index m, e_(m+1..4)).
- `p…` = the Schubert pivot set of X in Gr(2, C^10), in cube-root coordinates (a, b).

None of these is 215's B3/B4 case. That case is the size of the largest level set of an η ∈ eQ(U), fixed by pN after a column permutation.
None is a c-pattern either (the (ω, ω²) pattern on B from qR). The chart systems are built from η-strata × Schubert cells of X, and X is not W.

Result: **the 62 charts do not collapse onto (B-case, c-class, sorry id).** The label carries no B-case or c-class data, so every row below is "not determined".
What can be said:
- Every chart is downstream of (0), because the B3/B4 split comes from pN, which is not proved at dim 7.
- The η-strata: m=1: 24, m=2: 18, m=3: 12, m=4: 8 charts.
- r15/symmetry_audit.json: S_5 × ℤ/2 does not permute the RREF cells. Generic images move to more open cells, and the open charts form a sink.
  So symmetry does not reduce the chart count either.

m35z_P2nz r2 and e4_bothnz r11 are Subcase **A** leaves. Both are leaves of the same chart `ab_m2_p0-1-2-3` (A, k = 4).
They are not among the 62 C charts. They share η-stratum m = 2 and the same Schubert pivots, so they share every label-level datum.
But neither has a B-case, c-class or sorry id attached, so "same sorry and same c-class" cannot be confirmed or refuted from the chart data.
Per the plan: the chart system ignores 215's structure. Rebuild charts from the audit (by B-case and c-class, starting with (0)), not the other way round.

| chart | subcase | eta stratum | Schubert cell | status (R27 → R28) | B-case | c-pattern class | sorry id |
|---|---|---|---|---|---|---|---|
| Cab_m1_p0-1 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-1 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-7 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-7 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p0-8 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 0-8 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-7 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-7 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p1-8 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 1-8 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p2-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 2-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p2-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 2-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only → exact E in R28 | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p2-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 2-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p2-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 2-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only → exact E in R28 | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p3-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 3-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | E_modStd | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p3-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 3-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p4-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 4-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only → exact E in R28 | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p5-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 5-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m1_p5-7 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=1 | Schubert pivots 5-7 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-1 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-1 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-7 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-7 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p0-8 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 0-8 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only → exact E in R28 | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p1-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 1-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p1-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 1-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p1-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 1-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p1-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 1-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p1-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 1-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p2-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 2-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p2-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 2-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p2-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 2-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p2-7 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 2-7 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m2_p5-6 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=2 | Schubert pivots 5-6 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p0-1 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 0-1 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p0-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 0-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p0-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 0-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p0-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 0-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p0-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 0-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p1-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 1-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p1-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 1-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p1-4 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 1-4 in Gr(2, C^10) coords (a0..a4,b0..b4) | E_modStd | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p1-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 1-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p2-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 2-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p2-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 2-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m3_p3-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=3 | Schubert pivots 3-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only → exact E in R28 | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p0-1 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 0-1 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p0-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 0-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p0-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 0-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p0-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 0-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p1-2 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 1-2 in Gr(2, C^10) coords (a0..a4,b0..b4) | unresolved | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p1-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 1-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p1-5 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 1-5 in Gr(2, C^10) coords (a0..a4,b0..b4) | Mp_only | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |
| Cab_m4_p2-3 | C (dim X_0 = 2 + two extra vectors) | eta stratum m=4 | Schubert pivots 2-3 in Gr(2, C^10) coords (a0..a4,b0..b4) | E_modStd | not determined | not determined | (0) first (B3/B4 split unproved at dim 7), then (a)/(b) or (c) |

## Step 4: calibration at the known 6-dim 4×5 witnesses

Scripts (exact, sympy 1.14 over QQ, venv `port/venv`): `port/cal/wit_calib.py`, `port/cal/w_analysis3.py`, `port/cal/w_resid.py`.
Outputs: `port/cal/*.out`.

| witness | F ≡ 120 | dim L | u = (u_0,u_1,u_2,u_3) | dim W (i=0) | η level sets | normalized case |
|---|---|---|---|---|---|---|
| W1 = r13/wit_u3.py: {row 0: Σ=0, t(0,2)=0} ⊕ {col 2, col sum 0} | yes | 6 | (3,0,0,0) | 4 | {0,1,3,4}, {2} | B4 |
| T2b: row 0 without corner ⊕ col 0 incl. corner, col sum 0 | yes | 6 | (3,0,0,0) | 4 | {1,2,3,4}, {0} | B4 |
| T2a: row 0 incl. corner ⊕ col 0 rows 1–3, col sum 0 | yes | 6 | (4,0,0,0) | 3 | — | — |

Two exact 6-dim witnesses have u_i = 3 (W1 and T2b). Both normalize to **B4**, with a level set of size 4 and one of size 1.
So η has exactly 2 values at both. They give no dim-6 example of a 3-valued η, which is the (0) gap.

Dim-6 values of the quantities in the sorries (aK uses the centred aA; columns in the normalized order):

| quantity | goal in sorry | W1 | T2b | verdict at dim 6 |
|---|---|---|---|---|
| rank W\|_B, B = {0,1,2,3} | qR needs ≥ 4 | 3 | 3 | fails: the chain does not reach aAk |
| rank W\|_{0,1,2} (B3 candidate) | (a): ≥ 4 | 3 | 3 | fails |
| dim E = W ∩ ker aK_{3,4} ∩ ker aV_0 | (b): ≥ 2 | 0 | 0 | fails |
| dim f(W), f = (V, q_0..q_3) | (c) sC1: = 5 | 1 | 1 | fails |
| dim(W ∩ ker f) | (c) sC2: ≠ 0 | 3 | 3 | holds |

Reading: at dim 6 every dimension count in (a), (b) and (c) fails except the nonzero kernel. The witnesses are killed earlier,
by the rank threshold of qR (rank W|_B = 3 < 4). That threshold is proved at dim 7 in the B4 branch (fJ: kernel ≤ 1, dim W = 5), but not at dim 6.
So a residual lemma for (a)/(b)/(c) that is proved only from dimension counting would also fail at dim 6, which is consistent.
Any extra-vector lemma (plan step 3 i) must be checked against W1/T2b: it must not force rank W|_B ≥ 4, dim E ≥ 2, or f(W) = ⊤ at these witnesses.
None of this is status V for a residual; it is calibration only.

## Residual (0): s0_pN_aCr_dL / s0b_pN_aCr_j (step 3), status as of 2026-12-04 12:50 Europe/Amsterdam

Question. At dim 7 with u L i = 3, pN uses aCr to prove that η is two-valued (η c ∈ {0,1} after normalization).
aCr's hypothesis `m : ∀ A, #A = 4 → r A = 6` becomes `r A = 5`, and with that value the abstract aCr is false
(countermodel r(S) = |S| + 1, port/cal/acr_counter.py). So (0) asks whether a **three-valued** η can occur for a level
L with aD L, aX L = 7, u L i = 3. If yes, 215's route needs a separate branch for that case. That would not by itself
disprove MidCase7u3.

Setup (notes R13). L = U_η ⊕ graph(X), U_η = {w : Σw = 0, η·w = 0}, X ⊂ ℂ^{3×5} (rows 1..3) of dimension 4,
and eQ(U_η) = span(1, η). perm(1+t) − 120 = c0(x) + Σ_j r0_j · G_j(1+x), with G_j the 3×4 permanent of 1+x with column j deleted.
The level condition forces, for all x ∈ X: the vector (G_j(1+x))_j ∈ span(1, η), degree by degree, plus scalar conditions
coming from the row-0 section r0 = (−T − τ) e_ja + τ e_jb (ja, jb columns with η = 0 and η = 1).

### Proved exactly (sympy over ℚ, reproducible scripts in port/r0)

Let C_j(x) be the cubic part of G_j(1+x), i.e. the 3×4 permanent of x with column j deleted.
Let D_S(x) = Σ_{l,m,n ∈ S all distinct} x_{0l} x_{1m} x_{2n} (for |S| = 3 this is the 3×3 permanent of the block on S).

1. **Cubic identity** (cubic_support.py, checked for every column support S and every j):
   D_S − C_j = Σ_r x_{rj} · Φ_{bc}(S \ {j}), where Φ_{bc}(R) = Σ_{l ≠ m ∈ R} x_{bl} x_{cm}.
   Corollaries, for x supported on a 3-column set S:
   - j ∉ S ⇒ C_j = D_S;
   - j ∈ S ⇒ C_j = 0.
   So the cubic G-vector equals D_S(x) · 1_{S^c}.
2. **Indicator lemma** (cubic_indicator.py, elimination of a, b; all ten 3-sets S):
   1_{S^c} ∈ span(1, η) ⇒ η is constant on S and constant on S^c. Hence η takes at most 2 values.
   (One direction only. The converse fails when η is constant: then span(1, η) = span(1) does not contain 1_{S^c}.
   The elimination output lists the equalities, which include that degenerate case.)
3. **Consequence (exact).** Suppose X is supported on a set of 3 columns S and D_S ≢ 0 on X.
   Then the cubic condition gives 1_{S^c} ∈ span(1, η), so **η is two-valued**.
   Contrapositive: a three-valued η with X supported on 3 columns forces D_S ≡ 0 (the 3×3 permanent vanishes identically on X).
   This holds for every position of S relative to η; no normalization is used.
4. **Scalar s⁰ condition under 3-column support** (exact): with S = {2,3,4}, ja = 0, jb = 2, λ := τ + T,
   the s⁰ scalar condition is −per3(x) · λ = 0. So per3 ≢ 0 on X forces λ = 0 (τ = −T).

Limits of 3: the hypothesis "X supported on 3 columns" is a genuine restriction. For |S| = 4 the correction terms
in 1 do not vanish for j ∈ S, so the cubic vector is not a multiple of an indicator. Also, 4-dimensional subspaces of
3×3 matrices on which the permanent vanishes exist (per-vanishing charts: 3 of 7 orbit representatives have a large
non-unit GB; the other 4 hit the 4 GiB watchdog and were killed). So 3 alone does not exclude three-valued η,
even within 3-column support.

### Finder-only (CAS; not status V)

| system | size | result | tool |
|---|---|---|---|
| column-supported family: X ⊂ 3×3 block on columns S = {2,3,4}, dim X = 4, η = (0,0,1,e3,e4), row-0 section included, full level condition; 7 Schubert-chart orbit representatives under S₃(rows) × S₃(columns of S), covering all 126 charts | 26 unknowns, 130–133 generators | GB = [1] over ℚ for all 7 | msolve 0.11.0 |
| same, chart 0-1-2-3, branch e3 = e4 = 1 (η two-valued), after linear elimination to 16 vars | 84 generators | unit mod 32003 | sympy groebner |
| same, chart 0-1-2-3, branches e3 = 1 and e4 = 1 | | GB = [1] over ℚ | msolve |

Reading: no 7-dimensional level space has X supported on the 3 columns {2,3,4}, for any η of the form (0,0,1,e3,e4).
Up to column permutation this is one relative position of S to η. The msolve/sympy results have **no cofactor certificate**:
sparse modular Nullstellensatz searches found none at degree 4 (26 vars) or 5 (18 vars); one timed out at 700 s.
So this is status M_p / finder-only, not V.

Numerical probe (evidence only), dim 7, default pivot chart, 8 restarts: (3,1,1) best fresh rms 4.66, (2,2,1) 4.68.
The probe is calibrated: it recovers the dim-6 witness W1 (fresh rms 7e-11). No three-valued point was found.

### Classification of (0)

**Undetermined.** No three-valued point has been found, so (0) is not shown to be a mathematical obstruction.
No proof rules out three-valued η in general, so it is not shown to be purely computational either.
Ruled out exactly: three-valued η with X supported on 3 columns **and** per3 ≢ 0 on X.
Ruled out by CAS only: all level spaces (any η) with X supported on the 3 columns {2,3,4}.
Not a counterexample to MidCase7u3: nothing found.

Lean: no new lemma compiled. k = 6 sorries unchanged in port/Port7.lean.
A Lean statement is ready to formalize (not written): "X supported on a 3-column set S, and the cubic G-vector in span(1, η)
for all x ∈ X, and D_S ≢ 0 on X ⇒ η constant on S and on S^c". It is an elementary finite-sum identity (G3 is defined in
L_gct_215.lean:178 as the sum over distinct l, m, n ≠ j) plus a 3×3-minor argument. It would not close either (0) sorry by itself.

Next move: (a) formalize the cubic-support lemma in Lean as a recorded partial result; (b) for the case per3 ≡ 0 on X
within 3-column support, use the quadratic parts (Q_out − Q_k = 2[cs_k(T − cs_k) − Σ_r x_rk(rs_r − x_rk)]) and the s²/s¹
scalar conditions; (c) obtain a cofactor certificate for the column-supported unit ideal, e.g. by a case split on the
visible factors (e3 − 1), (e4 − 1), m1_6, (e4·m1_6 − m1_8), to lift it to V.
