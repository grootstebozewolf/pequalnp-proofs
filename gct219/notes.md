# L-gct-219 — RGR log (run of Tue 24 Nov 2026, 06:35–07:30 Europe/Amsterdam)

Goal: no 7-dim linear L ⊆ ℂ^{4×5} with F(t) = Σ_{f:4↪5} ∏(1+t_{i,f(i)}) ≡ 120 on L.
Nothing was claimed or submitted on the desk or GitHub. Numerics are evidence, not proof.

## Context from the repo (upstream main, fetched 07:37 +0200 = 06:37 CET)
- L-gct-215 (Outside, 7559 lines, PR #806): Q1..Q4 vanish on L ⊆ 4×5 ⇒ dim L ≤ 7. L-gct-219 is the
  same with ≤ 6 (plus the easy reduction F ≡ 120 ⇒ P1..P4 vanish).
- L-gct-180: 6-dim witness with every row sum 0. L-gct-208: 4×6 has 7 = p+q-3. This fits the
  pattern "max = p+q-3" (2×q: STwoRow q-1; 3×3: LevelThree 3; 4×4 row-centred: 197/217 give 5).
- Proven helpers: L-gct-156 (3×q level ⇒ ≤ q+1, one more than conjectured), L-gct-157 (row-centred 3×q ⇒ ≤ q-1),
  STwoRow, RealLevel (over ℝ, only degrees ≤ 2, gives p+q-2), Rado (L-gct-171), MincExpansion (square case).

## Red/Green/QEX
| # | Test | Result |
|---|------|--------|
| T1 | Rectangular Minc expansion F = Σ_k (5-k)! P_k (exact sympy) | GREEN |
| T1b | F≡120 on L ⇔ P1..P4 vanish on L (scale t→st) | GREEN (one-line argument) |
| T2 | Two 6-dim witnesses (row 0 + column 0, with the corner given to the row or to the column) satisfy F≡120 exactly | GREEN |
| T3 | Desk hint: on H={P1=0} (19-dim) the P2 form has rank 19 ⇒ isotropic ≤ 9 | GREEN as computed; **QEX for the hint**: degree ≤ 2 can't go below 9 |
| T4 | Witness is not extendable: first-order extension space K(W) (exact) | First version RED: dim K = 7, not 6. Refactored to a second-order test: the unique candidate W+span(v) gives F−120 = −120c²(3c²+8c+6) ≠ 0 ⇒ **GREEN, exact: both witnesses are inclusion-maximal** |
| T5 | Central claim: no 7-dim level space | **QEX**. No exact method fits the budget. Gröbner/Fano on Gr(7,19) means 84 unknowns and ~320 equations of degree ≤ 4. Numerical evidence is below. |
| T5a | Numerical LM search (search.py), 4×5 d=6 (calibration) | 12/80 random starts converge (plus 1/10 earlier); 3×3 d=3: 5/20, d=4: 0/20 |
| T5b | 4×5 d=7 | 0/740 starts; best relative residual 8.7e-2 (no near-solutions) |
| T5c | Calibration 4×6 d=7 (known to exist) | 0/26 ⇒ **the search is NOT calibrated at d=7**. T5b is weak evidence only. |
| T5d | Every found 6-dim solution is maximal (extend_test.py) | 12/12: exactly one first-order extension direction, and it fails at Q2 (O(1) residual). Matches T4. |
| T5e | Solution families (classify2.py) | The 6-dim solutions have many different support/rank patterns, not only row+column. F_6 has many components. |
| T6 | Centred variants, 4×5 (CENTRING=rows/both) | row-centred: d=4 8/20, d=5 1/20, d=6 0/20; doubly centred: d=2 20/20, d=3 0/20 (best 5e-3, inconclusive), d=4 0/20 |

## Refactor done
- esym gradient via e_{k-1}(a\i)=Σ(-a_i)^j e_{k-1-j}(a), one-hot einsum scatter (≈10× speed), gradient self-test (selftest_grad.py).
- Stall detection, incremental progress files, CENTRING switch.
- LM limits are singular (slow linear convergence, ~1e-4 leftovers), so rank/support classification uses tol 1e-2.

## Assessment
- Reduction 219 ⇐ "Q1..Q4 vanish ⇒ dim ≤ 6" + T1b: routine in Lean.
- The bound 6 itself is open research. 215 needed 7.5k lines for 7, and the 6-dim solution set has many components.
- Promising structure: every known 6-dim level space has a 1-dim first-order extension that dies at Q2.
  Row restriction: L ∩ ker(row i) is a 3×5 level space, so dim L ≤ r_i + LS(3,5) with r_i = rank of row i ≤ 4 (Frobenius–König: 1 ∉ π_i(L)).
  Two-row restriction gives dim L ≤ rank π_{ij}(L) + 4 (STwoRow).

## Next Red steps
1. Calibrate the d=7 search: get 4×6 d=7 to succeed, by warm starts near the 208 witness or with deflated Newton, then rerun 4×5 d=7.
2. Formulate the Lean-shaped lemma: "if LS(3,5) ≤ 5 (sharpen L-gct-156 at q=5), then a 7-dim 4×5 level space has all row ranks r_i ≥ 2",
   and test the profiles numerically. Equivalent Red: prove LS(3,5) = 5 (exactly 156's bound minus one).

---
# Round 2 (Tue 24 Nov 2026, 08:00–08:25 Europe/Amsterdam)

## Reading
- **Mignon–Ressayre 2004** (mr.txt). The technique: if f vanishes (or is constant) on y + L, then T_y f kills L and
  T²_y f is isotropic on L. Lemma 3.1: restricting to an affine subspace can't raise the Hessian rank. Prop 3.3: perm_d has a zero
  (J with corner 1−d) where the Hessian has full rank d². Prop 3.8: det_n has Hessian rank ≤ 2n at singular points.
  For us this gives a **single-point** bound dim L ≤ (n−r) + ⌊r/2⌋ on n = dim ker ∇F(y) ≥ 19, which is never below 9.
- **Meshulam 1989** (me.txt). Thm 1: a linear space of symmetric n×n matrices of rank ≤ r has dim ≤ f(n,r) =
  max(C(r+1,2), kn − C(k,2) [+1 if r odd]), k = ⌊r/2⌋. f(20,r) = 0,1,20,21,39 for r = 0..4, so it bounds dim L ≤ 6 only if
  the Hessians on L have rank ≤ 1. Thm 2 (affine spaces of rank ≥ k) is about det-type rank and doesn't apply here.

## Tests
| # | Test | Result |
|---|------|--------|
| R2-1 | hessian_test.py: Hessian of F at y = J and at y = J+t (t in the witness) on ker ∇F(y) | rank 19 on 19 dims everywhere ⇒ bound 9. **QEX**: no base point can beat 9 (n ≥ 19 ⇒ (n−r)+⌊r/2⌋ ≥ 9). Using two base points (a pencil) gives at most 8 by the standard count for two quadrics (not proved here). Only all points of L together carry the full information, and that is the original problem. |
| R2-2 | meshulam_test.py: ranks of Hess P3(t), Hess P4(t), Hess F(J+t) at witness points | 18, 8–12, 20 ⇒ Meshulam bounds 74–210. **QEX**: restricted to L these Hessians are 0 by polarization (no information); on the ambient space ranks ≥ 2 give f ≥ 20. |
| R2-3a | Calibration: warm starts near the L-gct-208 witness (4×6, d=7) | ε = 0: exact; ε = 0.05 and 0.3 converge (verify 6e-9, 9e-10, slow linear convergence); ε = 1.0: 0/8. |
| R2-3b | Weight continuation (Q2 first, then Q3/Q4) | 4×6 d=7 0/1 within the cap; 4×5 d=6 0/8 (plain LM gets ~15%). Worse than plain LM, dropped. |
| R2-3c | 4×5 d=7 warm starts from the 12 maximal 6-dim solutions + their unique first-order direction | 0/24 (best 0.10). Consistent with T5d, but not independent of it. |
| R2-3 verdict | | **QEX**: the d=7 basin is local (radius between 0.3 and 1). Random-start LM does not find the known 4×6 7-dim space, so 0/740 on 4×5 is **not** evidence. A calibrated global method (e.g. homotopy continuation on the chart equations) is needed. |
| R2-4a | exact_35.py: 3×5 dim-5 witness (row 0 + column 0) gives F ≡ 60 | GREEN (exact) |
| R2-4b | 3×5 search: d=5 2/20, d=6 0/80 (best 7e-3) | Consistent with "max = 5", but this search is uncalibrated in the same way ⇒ not evidence of ≤ 5. LS(3,5) ≤ 5 is **QEX** (proved: ≤ 6, L-gct-156). |
| R2-4c | exact_35.py: row restriction F_{4×5}(row i = 0) = 2·F_{3×5} | GREEN (exact). So L ∩ ker π_i is a 3×5 level space and dim L = r_i + dim(L ∩ ker π_i). |
| R2-4d | "LS(3,5) ≤ 5 ⇒ every row rank of a 7-dim 4×5 level space is ≥ 2" | GREEN as an argument (rank–nullity + R2-4c). As a lever it is **weak**: 6-dim solutions already have every row rank ≥ 2 (e.g. ranks [3,2,2,3], classify2.py), so the case r_i ≥ 2 is the generic case, not a residue. "No 7-dim space with all r_i ≥ 2" is then just the original problem ⇒ **QEX**. |

## Assessment after round 2
Neither paper sharpens the bound. Point-wise second-order (Hessian) methods stop at 9 (or 8 with a pencil). The gap 9 → 6 needs
degree 3/4 information used along all of L, which is what L-gct-215 does by hand (≤ 7, 7.5k lines). A Lean proof of ≤ 6 is not
within near reach. The pieces that are cheap in Lean: the reduction F ≡ 120 ⇔ P1..P4 = 0, the row restriction identity, and
maximality of the witnesses.

## Next Red step
Write a calibrated certificate search: a homotopy-continuation or Gröbner computation on the chart equations,
**first on 4×6 d=7** (must find L-gct-208) and on 3×5 d=6 (expected empty). Only if it passes calibration, run 4×5 d=7. A Lean-usable
outcome would be a finite case split (charts × row-rank profiles) with unit-ideal certificates, as LevelThree does for 3×3.

---
# Round 3 (Tue 24 Nov 2026, 08:28–09:50 Europe/Amsterdam): exact Schubert-cell solver

## What was tried
1. **Coordinate charts mod S_p×S_q** (chart_system.py, exact/): few charts, but each one is a big cell
   ((h−d)·d unknowns: 3×3 d4 = 16, 4×5 d7 = 84). Singular std over Q and mod 32003 stalled on most 3×3 charts (>300 s).
   msolve 0.7 (Debian) crashed (free(): invalid next size) on this input. **Dropped.**
2. **Greedy flag search** (greedy.py, numerical): stuck at dim 2 in 3×3 and dim 3 in 3×5 (max is 3 / 5). **Dropped**, uncalibrated.
3. **Random-start LM at 4×6 d7** (G1 numeric retry): 0/116 (best 1.3e-2). Confirms round 2: random LM is useless here.
4. **Schubert cells (RREF pivot sets)** following Lakshmibai–Brown (schubert.py, cell_solve.py): a canonical, finite,
   disjoint partition of Gr(d, pq). Each cell is an affine space; P1 is linear per basis row: a row with no free
   coordinate is a unit vector, so it is killed, and otherwise P1 eliminates one coordinate. Equations = all x-coefficients of P_k(Σ x_b row_b),
   k = 2..p. Singular std over **Q** (exact); unit=1 ⇔ 1 ∈ ideal, i.e. the cell has no level space.
   S_p×S_q does NOT act on one Schubert decomposition (cells depend on the coordinate order), so no symmetry reduction was
   used. Cells were solved smallest first.

## Cell counts (non-empty after P1)
| case | cells | P1-killed | remain | max unknowns |
|---|---|---|---|---|
| 3×3 d4 | 126 | 56 | 70 | 16 |
| 3×5 d6 | 5005 | 2002 | 3003 | 48 |
| 4×5 d7 | 77520 | 27132 | 50388 | 84 |

## Gates
| gate | test | result |
|---|---|---|
| G0 (sanity) | 3×3 d3: finds non-empty cells; 3×3 d4: all 70 cells unit over Q | **PASS**: 20 non-empty cells at d3 (7 timeouts); **all 70 cells unit at d4**. This is a complete exact re-proof of "3×3 level spaces ≤ 3" (LevelThree). |
| G1 | 4×6 d7: Schubert cell of the L-gct-208 witness image (last row + last column), S = (5,11,18,19,20,21,22), 17 unknowns | **PASS**: unit=0, dim 0 (non-empty) |
| G2 | 4×5 d6 witness cell S = (4,9,15..18), 14 unknowns; 3×5 d5 witness cell S = (4,10,11,12,13), 5 unknowns | **PASS**: both non-empty (dim 0) |
| G3 | 3×5 d6: no level space | **PARTIAL PASS**: 1657 cells unit, 0 non-empty, 46 timeouts (30 s); every cell with ≤ 20 unknowns is unit; cells with 26–48 unknowns not reached |

## 4×5 d7 (after the gates)
- Cells with ≤ 30 unknowns: 8572 cells, **8534 unit over Q, 0 non-empty, 38 timeouts (30 s)**. Every cell with ≤ 25 unknowns is unit.
- Cells with 31–40 unknowns: see the final tally (runD) appended below.
- Not reached: 27668 cells with 41–84 unknowns, including the big cell (84).
- Strength: each unit cell is an **exact** statement over Q (std; lift() gives cofactors). Not yet exported or Lean-checked.
  The claim is: no 7-dim level space lies in those cells. It is NOT a proof of L-gct-219: 38+ timeouts and the large cells remain.

## Certificate structure (cert_sample.py)
- In 5 of 6 sampled unit cells (15–25 unknowns) the coefficient ideal already contains a **nonzero constant**: some
  x-coefficient of P_k on the cell is a nonzero rational independent of the cell coordinates. In Lean that is a one-line `norm_num`.
- The 6th cell: 64 generators; the lift cofactor for 1 has 7 terms.
- So Lean-usable certificates exist and look small for small cells. The open problem is the ~28k large cells, plus the size
  of a 50k-case Lean file. A Lean proof would need either symmetry (choose coordinate orders per S4×S5 orbit) or a
  structural lemma that collapses most cells, e.g. "constant coefficient" cells as one lemma about pivot patterns.

## Next Red step
1. Classify which pivot patterns are killed by a constant coefficient (pattern lemma, no Gröbner basis), and how many cells remain.
2. Re-run timeouts with 300 s, then cells with 41–84 unknowns mod p first (screening), Q only for survivors.
3. Prototype the Lean side on 3×3 d4: 70 cells, all unit (G0). Generate cofactors with lift() and check them in Lean (`linear_combination`).
   This tests the whole certificate pipeline end to end on a proved case.

### runD final tally (09:48 CET): 4×5 d7 cells with 31–35 unknowns (stopped at the 28-min cap)
5138 cells: 4904 unit over Q, 234 timeouts (30 s), 0 non-empty.
**Round-3 total for 4×5 d7:** 13710 of 50388 non-empty-after-P1 cells attempted; 13438 unit (exact over Q), 272 timeouts,
0 non-empty. Every cell with ≤ 25 unknowns is unit. Not reached: 36,678 cells (all cells with 36–84 unknowns, and the rest of 35).

## Round 4 (2026-11-24, 09:53–11:12 CET): covering rule, retries and mod-p screen, Lean pipeline on 3×3 d4

### Step 1: covering rule IU (iterated uniformity). rule4.py; checked with cmp_rule.py against const_detect.py
- Setup: in a cell, row_b = e_{s_b} + w_b, with supp w_b ⊆ F_b and Σ w_b = −1 (from P1). For a multiset of k rows (slots), the x-coefficient of P_k equals C/∏mult!, where
  C = Σ_{c_i ∈ {s_i}∪F_i} ∏ val_i(c_i) · [the c_i lie in distinct rows and distinct columns].
- Collapse step: slot i may be replaced by (+1 at s_i, −1 at one r_i ∈ F_i) when, for every choice of cells in the uncollapsed slots, the weighted match function over the collapsed slots is constant on F_i. This works because Σ_{c∈F_i} w_c g = −g. Iterate. If every slot collapses, C is an explicit integer. C ≠ 0 means that coefficient is a nonzero constant, so the cell is empty over Q (and over ℂ).
- Paper proof of soundness: the collapse identity, multilinearity in the slots (still valid when a row repeats), and the scaling argument (F ≡ 120 ⇔ P1..P4 = 0). Status: **QED, sufficient rule**. Greedy order affects completeness only, not soundness.
- Exact agreement with the Singular constant detector:
  - 3×3 d4: 29 = 29.
  - 3×5 d6: 912 = 912 (0 missed, 0 false).
  - 4×5 d7: 360 = 360, plus 3163 NOCONST = not IU, on the 3523 cells the detector reached. The detector run was stopped at 3523 of 50388 because it was too slow.
- Coverage:
  - 3×3 d4: 29 of 70 cells; 41 not covered.
  - 3×5 d6: 912 of 3003; 2091 not covered.
  - 4×5 d7: 14912 of 50388; 35476 not covered. By slot size: k=2: 6724, k=3: 4134, k=4: 4054. Values: C=1: 11888, C=−1: 1235, C=−2: 1789.
- Every IU cell is an exact closure over Q, because C is computed exactly.

### Step 2: retries and mod-p screen
- retry300 (Q, 300 s): 6 cells attempted, all 6 timed out. Stopped after 23 min (no yield).
- Mod 32003 screen of unreached cells not covered by IU (screen.py, smallest first):
  - 3×5: 261 cells. 185 unit mod p, 74 timeouts (60 s), 2 errors from a kill. 0 non-empty.
  - 4×5: 187 cells. 61 unit mod p, 126 timeouts (30 s). 0 non-empty.
- Re-checked over Q, 4 random 3×5 mod-p units: 1 unit over Q (cell 0,3,5,10,11,13; 48 s), 3 timeouts (240 s).
- Tally (tally4.py; plus the 1 qsample cell for 3×5):
  - 3×3 d4: 70/70 empty over Q (29 IU, 41 by Gröbner basis).
  - 3×5 d6: 1992 empty over Q (912 IU), 0 non-empty, 184 mod-p only, 76 timeouts, 751 unreached.
  - 4×5 d7: 21323 empty over Q (14912 IU, 6411 by Gröbner basis only), 0 non-empty, 61 mod-p only, 212 timeouts, 28792 unreached.

### Step 3: Lean pipeline, 3×3 d4 (gen_lean.py → lean/Cells3x3d4.lean)
- Per cell, the certificate is 1 = Σ_j μ_j(a)(perm(J + t(x_j)) − 6) over the 35 simplex-lattice points x_j with |x| ≤ 3. Here μ = (Singular lift cofactors) × (inverse Vandermonde). Each certificate was re-verified in sympy.
- Lean proof per cell: `h` at those points → `rw [perm_bridge]` → `have key : (1:ℂ) = 0 := by linear_combination …` → `exact one_ne_zero key`.
- Build: 70 theorems `PEqualNP.Gct.Scratch219.cell_k`. `lake build` succeeded (built temporarily as PEqualNP/Scratch219, then removed from the checkout; nothing committed).
- `#print axioms`: all 70 depend only on [propext, Classical.choice, Quot.sound]. No sorry, no native_decide, no axiom.
- Glue still missing (QEX):
  - (a) Every 4-dim subspace of ℂ^9 has an RREF basis for some pivot set. Mathlib has no ready lemma for this.
  - (b) A pivot row with no free position gives perm(J + x e_s) = 6 + 2x, so P1 ≠ 0. Easy, not written.
  - (c) From L ⊆ level set to `h` for the cell parametrisation, including the P1 elimination of the last free entry. Routine.

### Next Red
State and prove an RREF-existence lemma for Submodule ℂ (Fin n → ℂ) of finrank d (glue a). Then assemble a top-level 3×3 theorem from the 70 cells. Separately: a stronger rule beyond IU (e.g. constant after one linear substitution), aimed at the 35476 uncovered 4×5 cells.

## Round 5 (2026-11-24, 12:10–13:35 CET)

### A. Lean 3×3 d4 end to end: QED (top-level theorem builds)
- File: lean5/Level3x3d4.lean (generated by gen_lean5.py, plus Glue.lean, plus a postprocess that adds the import of MethodCeiling and the bridge to the repo-style statement).
- Built with `lake build` as PEqualNP/Scratch219, then removed from the checkout (git status clean).
- Top-level theorems:
  - `no_four_dim_level : ¬ ∃ L : Submodule ℂ (Fin 3 × Fin 3 → ℂ), Level L ∧ finrank L = 4`
  - `level_three_no_four (L) (h : ∀ t ∈ L, MvPolynomial.eval (fun p => 1 + t p) (permPoly ℂ 3) = 6) : finrank L ≠ 4`
- `#print axioms`: both depend on [propext, Classical.choice, Quot.sound]. No sorry, no native_decide, no axiom.
- The glue (no Gaussian elimination; Plücker-style minimality):
  - `exists_inj`: some chart S with card S = finrank L on which L → ℂ^S is injective (nonzero minor). Proof: take a minimum-card injective S; by duality-dimension, a card that is too large is linearly dependent in L*, so an element can be dropped.
  - `exists_ech`: among such charts, take the one minimising Σ pos (row-major). The rows v_p are the preimages of e_p.
  - Zero pattern by exchange: if v_p(q) ≠ 0 with q ∉ S and pos q < pos p, then S − p + q is a chart of smaller weight.
  - Difference from the brief: the minimised quantity is position weight rather than lex order. Both are "least nonzero Plücker coordinate" arguments. For the cell lemmas only the RREF zero pattern matters.
  - `sum_zero` (P1) and `killed` (a pivot with no later free position gives Σ = 1).
  - `fin_cases` over powersetCard 4, then the 70 cell lemmas in Ech form.

### B. G = S_p × S_q orbit-minimal pivot sets (orbit.py, exact enumeration over all of G)
- Canonical form: replace L by gL with lex-least pivot set. Since p_{hI}(hL) = ±p_I(L), the pivot set I must satisfy I ≤_lex sort(hI) for all h. The extra hypotheses p_{h⁻¹J}(L) = 0 (J <_lex I) are available but not used (dropping them is sound).
- Counts:

| family | C(n,d) | orbit-minimal | not P1-killed |
|---|---|---|---|
| 3×3 d4 | 126 | 7 | 5 |
| 3×5 d6 | 5005 | 26 | 21 |
| 4×5 d7 | 77,520 | 80 | 63 |

  The top cell is orbit-minimal in each case.
- Status of the 63 live 4×5 d7 orbit-minimal cells: see the C table and the final report (tally5_4x5_d7.json).

### C. Coverage by cell dimension (tally5.py). Retract the "27 %" framing.
- Cell counts are dominated by small cells. The hard cells are the large ones; the earlier per-cell percentages do not measure progress.

### D. Top cell (pivots 0..6; 91 coordinates before P1, 84 after)
- Singular std mod 32003: unit in 4 s. Mod 31991: unit in 3 s. Over Q: unit=1, dim=−1 in 4 s (exact Singular computation; no lift certificate exported yet).
- So the generic case is empty over Q by computer algebra. Other large orbit-minimal cells (unknowns 74–81) exhaust memory (> 4 GB per job) both over Q and mod p in this setup.

### Rule LP (step 2 of the old plan; nearly done when it was deprioritised)
- Rule: repeatedly take the degree ≤ 1 elements of the coefficient ideal, std them, and reduce the rest; a constant is a certificate (ideal membership, so sound).
- Coverage beyond IU: 3×3: 52 of 70 cells; 3×5 d6: 785 of the 2091 cells not covered by IU; 4×5 d7: 10,056 of the 35,046 cells run.
- Validation: no hit on any of the 80 known non-empty 3×5 d5 cells. The witness cells for 3×5 d5 and 4×5 d6 come out NOLIN.

### Round 5, late items (12:55–13:22 CET; per the user checklist)
- Orbit counts verified independently: Burnside count, matching the lex-min enumeration (3x3 k4: 7; 3x5 k6: 26; 4x5 k7: 80).
  Every dropped orbit representative is P1-killed: some pivot has no free position after it (always includes the last cell (p-1,q-1)). Lemma `killed` covers this case.
- Minor hypotheses: they were NOT in the earlier Singular ideals. They are now added for degree <= 2 (|K ∩ S| >= d-2) in minors.py.
  Positive control (minors_check.py): the canonical forms of the 3x5 d5 and 4x5 d6 witnesses violate 0 of the 0 and 71 added minors respectively.
- P1 had already been substituted before Groebner: the 'unknowns' counts are after P1 (top cell 91 -> 84).
- 3x5 d6 live orbit-minimal reps: [(0, 1, 2, 3, 4, 5), (0, 1, 2, 3, 5, 6), (0, 1, 2, 3, 5, 9), (0, 1, 2, 3, 5, 10), (0, 1, 2, 3, 5, 11), (0, 1, 2, 5, 6, 7), (0, 1, 2, 5, 6, 8), (0, 1, 2, 5, 6, 10), (0, 1, 2, 5, 6, 12), (0, 1, 2, 5, 6, 13), (0, 1, 2, 5, 8, 9), (0, 1, 2, 5, 8, 10), (0, 1, 2, 5, 8, 11), (0, 1, 2, 5, 8, 13), (0, 1, 2, 8, 9, 13), (0, 1, 5, 6, 10, 11), (0, 1, 5, 6, 10, 12), (0, 1, 5, 6, 12, 13), (0, 1, 5, 7, 10, 13), (0, 1, 5, 7, 11, 12), (0, 1, 5, 7, 11, 13)]
- 4x5 d7 live orbit-minimal reps: [(0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 4, 5, 10), (0, 1, 2, 3, 4, 5, 11), (0, 1, 2, 3, 5, 6, 7), (0, 1, 2, 3, 5, 6, 9), (0, 1, 2, 3, 5, 6, 10), (0, 1, 2, 3, 5, 6, 12), (0, 1, 2, 3, 5, 6, 14), (0, 1, 2, 3, 5, 9, 10), (0, 1, 2, 3, 5, 9, 11), (0, 1, 2, 3, 5, 9, 14), (0, 1, 2, 3, 5, 10, 15), (0, 1, 2, 3, 5, 10, 16), (0, 1, 2, 3, 5, 11, 17), (0, 1, 2, 5, 6, 7, 10), (0, 1, 2, 5, 6, 7, 13), (0, 1, 2, 5, 6, 8, 10), (0, 1, 2, 5, 6, 8, 12), (0, 1, 2, 5, 6, 8, 14), (0, 1, 2, 5, 6, 10, 11), (0, 1, 2, 5, 6, 10, 12), (0, 1, 2, 5, 6, 10, 13), (0, 1, 2, 5, 6, 10, 15), (0, 1, 2, 5, 6, 10, 16), (0, 1, 2, 5, 6, 10, 17), (0, 1, 2, 5, 6, 10, 18), (0, 1, 2, 5, 6, 12, 13), (0, 1, 2, 5, 6, 12, 17), (0, 1, 2, 5, 6, 12, 18), (0, 1, 2, 5, 6, 13, 14), (0, 1, 2, 5, 6, 13, 18), (0, 1, 2, 5, 8, 9, 10), (0, 1, 2, 5, 8, 9, 11), (0, 1, 2, 5, 8, 10, 13), (0, 1, 2, 5, 8, 10, 14), (0, 1, 2, 5, 8, 10, 15), (0, 1, 2, 5, 8, 10, 16), (0, 1, 2, 5, 8, 10, 18), (0, 1, 2, 5, 8, 11, 13), (0, 1, 2, 5, 8, 11, 14), (0, 1, 2, 5, 8, 11, 16), (0, 1, 2, 5, 8, 11, 17), (0, 1, 2, 5, 8, 11, 18), (0, 1, 2, 5, 8, 13, 14), (0, 1, 2, 5, 8, 13, 18), (0, 1, 2, 5, 13, 14, 18), (0, 1, 2, 8, 9, 13, 14), (0, 1, 2, 8, 9, 13, 18), (0, 1, 5, 6, 10, 11, 15), (0, 1, 5, 6, 10, 11, 17), (0, 1, 5, 6, 10, 12, 15), (0, 1, 5, 6, 10, 12, 16), (0, 1, 5, 6, 10, 12, 17), (0, 1, 5, 6, 10, 12, 18), (0, 1, 5, 6, 10, 17, 18), (0, 1, 5, 6, 12, 13, 17), (0, 1, 5, 7, 10, 13, 15), (0, 1, 5, 7, 10, 13, 16), (0, 1, 5, 7, 10, 16, 17), (0, 1, 5, 7, 10, 16, 18), (0, 1, 5, 7, 11, 12, 18), (0, 1, 5, 7, 11, 13, 17), (0, 1, 5, 7, 13, 14, 18)]
3x5 d6 orbit-minimal live cells: 21 {'emptyQ': 2, 'timeout': 8, 'modp+minors': 2, 'emptyQ+minors': 9}
  unknowns 20-29: 5 {'emptyQ+minors': 5}
  unknowns 30-39: 9 {'timeout': 2, 'modp+minors': 2, 'emptyQ+minors': 4, 'emptyQ': 1}
  unknowns 40-49: 7 {'emptyQ': 1, 'timeout': 6}
  top cell: (48, 'emptyQ')
4x5 d7 orbit-minimal live cells: 63 {'emptyQ': 9, 'timeout': 21, 'unreached': 12, 'modp+minors': 1, 'emptyQ+minors': 20}
  unknowns 40-49: 4 {'emptyQ+minors': 3, 'emptyQ': 1}
  unknowns 50-59: 15 {'emptyQ': 4, 'timeout': 4, 'emptyQ+minors': 7}
  unknowns 60-69: 27 {'unreached': 4, 'timeout': 11, 'modp+minors': 1, 'emptyQ+minors': 10, 'emptyQ': 1}
  unknowns 70-79: 14 {'emptyQ': 1, 'timeout': 5, 'unreached': 8}
  unknowns 80-89: 3 {'emptyQ': 2, 'timeout': 1}
  top cell: (84, 'emptyQ')
- Open items: item 5 (several primes / msolve) and item 6 (incremental Krull dimension) were not run, item 7 (symmetry Lean glue) was not started, and L-gct-215 tightening is still to do.

## Round 6 (2026-11-24, from 13:25 CET; the box clock is unreliable, so times are approximate)

### Item 1: top cell of 4×5 d7 (pivots 0..6). Verdict: empty, for a simple reason, verified independently.
- Lift: `r6/top_cert.py` uses labelled generators and gives `r6/cert_4x5_d7_0-1-2-3-4-5-6.json`. Of 317 generators, 120 have nonzero cofactors, and all of those are constants:
  - −1/20 on every P2 coefficient of a monomial in x1..x5,
  - +1/60 on the P3 ones,
  - −1/120 on the P4 ones.
- Meaning: the pivots fill matrix row 0, so t* = row_0 + … + row_4 ∈ L has row 0 equal to (1,…,1) (the other basis rows are 0 at pivots). Then J − t* has a zero row, so F(J − t*) = 0 ≠ 120. Expanding, 120 − 24·P1 + 6·P2 − 2·P3 + P4 = 0 at t*, and P1 = 0 gives exactly the certificate.
- Independent check (`r6/top_verify.py`: sympy, F built from all 120 injections, no Singular, no schubert.py):
  - row 0 of t* is all ones;
  - F(J + s·t*) is 0 at s = −1 and 120 at s = 0;
  - P1(t*) = 0;
  - −P2/20 + P3/60 − P4/120 = 1.
- The "top cell is generic, so a positive control" premise is false: every top cell whose pivots contain a full row (4×5 d6, 4×6 d7, 3×5 d5) is empty for the same reason. Positive controls must use the canonical cells of real witnesses instead (item 2).
- General rule FK (Frobenius–König): if the pivots contain R×C with |R| + |C| ≥ q + 1, the cell is empty. In 4×5 d7 only full rows fit in 7 pivots.

### Item 2: minors positive control: PASS
- Lex generator, deg ≤ 2, at the canonical cells of witnesses:
  - 3×4 d4: 0 minors.
  - 3×5 d5 (row and column witnesses): 0 minors.
  - 4×5 d6 (row and column witnesses): 71 minors, 0 violated; Singular with 12 coordinates free gives not unit.
  - 4×6 d7: 106 minors, 0 violated, not unit.
- Weight (exp) generator `minorsw.py`, the same code as the 4×5 runs, through `r6/wcontrol.py`:
  - 4×5 d6, both witnesses: deg ≤ 2: 60 minors; deg ≤ 3: 240 minors. 0 violated, not unit.
  - 4×6 d7: deg ≤ 3: 580 minors, 0 violated, not unit.
- Bug found and fixed: det strings with a leading "+" were rejected by Singular. It only affected the first weight control, which was rerun.

### Weight criterion (matches the Lean glue)
- Σpos ('lin') has ties: 4×5 d7 gives 608 reps / 573 live.
- Adopted Σ 2^pos ('exp'): no ties, exactly one rep per orbit. Reps: 3×3 d4: 7; 3×5 d6: 26; 3×5 d5: 18; 4×5 d6: 53; 4×5 d7: 80.
- With exp, no rep is P1-killed. Under lin, every dropped rep is P1-killed.
- `r6/lean_crit_check.py` is an independent plain-Python implementation of the Lean predicate `wt2 S ≤ wt2 (S.image (σ,τ))`. It gives sets identical to orbitw for 3×3, 3×5 and 4×5.
- Reps containing a full row (FK): 3 of 80 under exp, 4 of 573 under lin.
- Minors under weight: p_K = 0 whenever min_h ω(hK) < ω(I) (strictly less).
- R6 uses COLEX (ω = 2^pos) throughout, with no switch mid-round. In the minor generator (minorsw.py line 40), a minor is included iff `int(OM[H[:, K]].sum(axis=1).min()) < wI`, where OM = 2^c (line 12) and wI = ω(I) (line 34). mwq.py and wcontrol.py both call this same generator with mode "exp" and deg 3.

### Lean (R6): QED
- File: lean5/Level3x3Sym.lean (built by lean5/build_sym.py from Level3x3d4.final.lean, sym_section.lean and fk_section.lean).
- `lake build` succeeded. The first build took 157 s (the second build's timing was lost). Heartbeats are scoped per cell lemma (`set_option maxHeartbeats 400000 in`).
- The following all have `#print axioms` = [propext, Classical.choice, Quot.sound]:
  - `no_four_dim_level`
  - `level_three_no_four`
  - `finrank_le_three_level` (the ≤ 3 corollary)
  - `level_three_le'` (repo style)
  - `no_four_dim_level_sym` (7 colex reps + exclusion by `decide` over 36 permutations)
  - `no_four_dim_level_sym2` (3 reps via the Frobenius–König `fk_block`, single evaluation; 4 via lattice certificates)
- The checkout was cleaned afterwards.

### 4×5 d7 under colex (80 reps; r6/table6_final.txt)
- Closed over Q: 37 (3 FK, 2 by plain Groebner basis, 32 with deg-3 colex minors).
- Open: 43 (8 mod-p only, 26 timeout/OOM, 9 unreached).
- Krull probe (r6/probe.jsonl): 6 cells probed. None completed stage A within 120 s. 2 of them finished the minors-only std (dim 18 and dim 28). So these are 'stuck at start'.

### R7 first step (not started)
- Compare open cells under lex vs colex, by count and by unknowns.
- Lex in Lean via the weight f(x) = 2^20 − 2^(19−x). Only the lemma `pos q < pos p → f q < f p` changes.
- Lex gives 63 live 4×5 reps and 5 live 3×3 reps; reuse the R5 lex results. Under colex all 80 reps are live.

## Round 7 (24 Nov 2026, 14:40–16:00 CET; colex Σ2^pos as in R6; ulimit -v 4 GB; mod p first)
**Top-cell correction.** The 4×5 d7 top cell is FK-trivial: it has a full matrix row among its pivots, so F(J − t*) = 0. It is not the generic case. The hard core is the mid-size orbit-minimal cells, with roughly 55–81 unknowns.

### Item 1: new generators (r7/gens.py)
- **FK separator.** Take a block B = R×C with |R|+|C| ≥ q+1. Every injection hits B. So if t ∈ L had π_B(t) = 1_B, then F(J + (−t)) = 0 ≠ 120. Hence 1_B ∉ π_B(L). Equivalently, there is a λ_B ∈ ℂ^B with ⟨λ_B, π_B(row_b)⟩ = 0 for all b and Σλ_B = 1. This adds |B| new unknowns per block.
- **Row rank.** rank π_i(L) ≤ q−1 for every matrix row i, written as all q×q minors of the d×q row restriction. This uses no λ. It follows from the full-row separator.
- **POSITIVE CONTROL (r7/control.py): PASS.** On each witness's canonical colex cell:
  - No row-rank minor is violated at the witness: 3×5 d5 0/2; 4×5 d6 0/12 (row and column witnesses give the same cell (0,1,2,3,5,10)); 4×6 d7 0/14.
  - A λ exists for every FK block at the witness: 3×5 d5 28/28 blocks (1×5, 2×4, 3×3); 4×5 d6 4/4 rows; 4×6 d7 4/4 rows.
  - Singular over ℚ, with all generators added and K witness coordinates freed, gives NOT unit:
    - 3×5 d5: K=8, dim 139 (λ included).
    - 4×5 d6: K=12, dim 69.
    - 4×6 d7: K=14, dim 103 (580 colex minors + 29 FK equations + 14 row-rank minors).
  - Extra check: rr generators on all 18 colex 3×5 d5 reps mod p. Several cells stay non-unit: (1,2,5,6,10) dim 0 and (0,2,5,6,10) dim 0. So the generators do not kill every d5 cell, where level spaces exist.

### Item 2: 3×5 d6 under colex (26 reps)
- Not 8 timed-out of 21: that count was the R5 lex set. Under colex, R6 had FK 1, emptyQ 1, timeout 4, unreached 20.
- R7 run 'rr' (colex deg-3 minors + row rank):
  - 18 unit mod 32003.
  - 15 confirmed by std over ℚ; 1 more ((0,2,3,4,5,6)) by std over ℚ.
  - 2 by Singular modStd(J,1) over ℚ (exactness flag; no certificate exported).
- Status: 20/26 closed over ℚ. **6 OPEN**: (0,1,2,5,6,10) 39u, (0,1,2,3,6,10) 41u, (0,1,3,5,6,7) 41u, (0,1,2,3,5,10) 42u, (0,1,2,5,6,7) 42u, (0,1,2,3,5,6) 46u. These hit timeout 240 s or OOM, and also time out with the full-row FK λ variant.
- **LS(3,5)=5 is NOT closed.**
- Attribution: rerunning the 18 without row rank ('m3', deg-3 colex minors only) gives 17/17 tested still unit mod p, at the same speed. So these closures come from the colex minors, which R6 never ran on 3×5. The row-rank generators were not needed.
- Krull data (r7/krull356.log), colex minors + row rank without P_k (stage A): dims 27, 29, 27, 36, 34, 42. Adding P2 times out after 90 s on all 6.

### Item 3: the 8 mod-p-only 4×5 cells
- `lift` over ℚ directly (no reconstruction needed) for 7 of 8, using λ-free generators.
- Every certificate is tiny: 7–31 nonzero cofactors, 7–142 terms, cofactor degree ≤ 2.
- r7/cert_verify.py is an independent sympy check that does not use Singular. For each certificate it:
  - checks Σ μ_j g_j = 1 by exact expansion;
  - re-identifies every g_j, up to a rational scalar, as a hypothesis recomputed from scratch: an x-coefficient of P_k, a colex minor, or a row-rank minor.
- Result: 7/7 identities hold and all generators are identified. They are mostly colex minors of degree 1–2, plus a few P2 or P4 coefficients. No row-rank generator was used. Example: (0,2,4,7,8,11,15) needs only 7 degree-1 colex minors. They kill row 5's free entries, so the last entry equals −1.
- The 8th cell, (1,2,5,7,10,11,15), ran out of memory in `lift` (over ℚ and mod 32003/31991). It was closed by modStd(J,1) over ℚ in 110 s, so there is no certificate for it yet.
- Bonus: (1,2,6,7,11,12,15) was a timeout cell. It became unit mod p under rr, then got a ℚ lift with 18 generators, sympy-verified.

### Item 4: 26 timeout + 9 unreached 4×5 cells (rr, mod 32003, 180 s, 3 jobs)
- See r7/run_4x5_d7_rr_c32003.jsonl. Apart from (1,2,6,7,11,12,15), every cell run so far timed out.
- Krull probe (r7/krull457.log): stage A (colex minors + row rank only) times out within 30 s on 7 of 8. The exception is (2,3,5,6,7,10,11): dim 27.
- Full-row FK λ variant: tried only on 3×5 (no gain); not run on 4×5.

### Item 5: lex vs colex (r7/lexcolex.py)
- See the final report. Lex 'closed' includes 20 cells closed with LEX minors, which were never positive-controlled under lex (held as conditional in R6).

### R7 final (15:57 CET)
- Item 4 batch finished. All 35 cells ran (no 'unreached' left). 34 stayed open: 32 TIMEOUT at 180 s, 2 OOM ((0,1,2,5,6,7,10) and (0,1,2,3,5,6,10)). The one exception, (1,2,6,7,11,12,15), was closed with a ℚ certificate.
- 4×5 d7 colex: 46/80 closed over ℚ, 34 open (55–81 unknowns, Σu = 2314). Table: r7/table7.py → r7/table7_4x5_d7.json. 'Not run' = 2 is a label bug: those 2 are the OOM cells.
- Lex vs colex, by unknowns only (lex closures NOT counted, since they have no positive control and Lean uses colex wt2): lex has 63 reps with Σu = 4026; colex has 80 reps with Σu = 5003. Colex open after R7: 34 cells, Σu = 2314, unknowns 55..81.
- R8 is not started.

## Round 8 (24 Nov 2026, 15:57–17:05 CET; colex; FK-λ and row-rank generators DROPPED; 4 GB cap)
Generators: P_k x-coefficients plus colex minors of degree ≤ 3, unless stated otherwise.

### Positive control at minor degree 4 and 5 (r7/control.py, MDEG=4/5, RR=0): PASS
- 4×5 d6 witness canonical cell (0,1,2,3,5,10), K=12 coordinates freed, over ℚ:
  - degree 4: 450 minors, NOT unit (dim 60);
  - degree 5: 843 minors, NOT unit (dim 60).
- 4×6 d7 witness cell, K=14 freed, degree 4: 1230 minors, NOT unit (dim 91).
- 4×6 d7 at degree 5 was not run.

### Item 1: subset minimisation and certificates
- 8th 4×5 cell (1,2,5,7,10,11,15):
  - The subset M1+P2+M2 (582 generators: degree-1 and degree-2 colex minors plus P2) is already unit mod p, at degBound B=6.
  - `lift` and `liftstd` over that subset run out of memory (4 GB), including with degBound.
  - Greedy block-dropping (each test a degBound-6 std) did not finish its first level in about 20 min, so I killed it.
  - No certificate yet. The status stays emptyQ-trusted (modStd).
- 3×5 cell (0,2,3,5,6,10), one of the two modStd-only cells: unit at B=7. `lift` and `liftstd` run out of memory, and greedy timed out. No certificate.
- What B bounds: Singular `degBound=B` discards every S-polynomial of total degree > B. Under dp, reductions never raise degree. So "unit at B" means 1 lies in the F_p-span of {m·g_j : deg m + deg g_j ≤ B}, i.e. a mod-p Macaulay certificate exists with deg μ_j ≤ B − deg g_j.
  - 8th cell (generators of degree ≤ 2): μ of degree ≤ 4 on the quadratic generators.
  - 3×5 (0,2,3,5,6,10) (generators of degree ≤ 3): μ of degree ≤ 4 on the cubic generators.
  - Failure at a smaller B is NOT a proof that no lower-degree certificate exists (degree falls in the inhomogeneous case).
  - So D ≤ 2 certificates do not appear here. The certificate degree is rising (D ≈ 4).

### Item 2: LP substitution (all linear generators, r8/lp*.jsonl)
- Unknowns after substitution:
  - 4×5 open cells: 33..81. Smallest: (1,2,5,6,10,11,15) 55→33, (0,2,5,6,10,11,15) 56→37, (0,1,5,6,10,11,15) 57→39, (2,3,5,6,7,10,11) 61→41.
  - 3×5 open cells: 39→39, 41→36, 41→34, 42→38, 42→36, 46→46.
- This yields no closure by itself. The reduced count is now the run order.

### Item 3: degree-4 and degree-5 minors
- 3×5 open cells, full std mod p with degree-4 minors: 6/6 TIMEOUT at 150 s.
- Krull dim of stage A (minors only, no P_k, no row rank) for degree 3 → 4 → 5:
  - (0,1,2,5,6,10): 27 → 27 → 27
  - (0,1,2,3,6,10): 29 → 25 → TIMEOUT
  - (0,1,3,5,6,7): 29 → TIMEOUT → TIMEOUT
  - (0,1,2,3,5,10): 38 → 33 → 33
  - (0,1,2,5,6,7): 36 → 30 → 30
  - (0,1,2,3,5,6): 44 → 44 → 42
- For comparison, R7 stage A with row rank gave 27/29/27/36/34/42, so row rank did cut 0–2 dims in stage A.

### Item 4: bounded-degree search and case splits
- degBound std on the 6 open 3×5 cells: no unit up to B=4. B=5 does not finish within 240 s, or runs out of memory.
- Case splits on v = the variable making the most generators constant at v=0:
  - (0,1,2,3,6,10), v=a0_4: v=0 unit mod p (msolve); v≠0 crash/timeout.
  - (0,1,2,5,6,7), v=a0_8: v≠0 unit mod p (Singular 0 s, and msolve); v=0 crash/timeout.
  - (0,1,2,5,6,10), v=a5_11: both branches timeout/crash.
  - (0,1,2,3,5,6), v=a0_4: both branches timeout/crash.
- Incremental Krull by basis rows: not run.

### Item 5: msolve built from source (git HEAD 0ae16f2, 23 Nov 2026), `-g 2 -t 2`, mod p
- Control: the non-empty 3×5 d5 cell (1,2,5,6,10) gives a 52-element GB (NOT unit). Correct.
- Agreement: the R7-closed 3×5 (0,2,3,5,6,10) is unit in msolve in 0.2 s.
- New mod-p units, all confirmed at both p=32003 and p=65521:
  - 3×5: (0,1,3,5,6,7) and (0,1,2,3,5,10). Singular had timed out on both.
  - 4×5: (1,2,5,6,10,11,15), (2,3,5,6,7,10,11) (0.6 s, vs Singular TIMEOUT 180 s), (0,2,3,5,6,11,15), (0,1,3,6,7,10,15), (1,2,3,6,7,10,15), (1,2,3,4,6,7,10), (1,3,4,5,6,7,10).
- Failures: 20 4×5 cells crash or run out of memory at 4 GB; 7 were not reached.
- These are mod p only, so they stay OPEN until a ℚ proof exists. msolve gives no ℚ certificate.
- Benchmark on (2,3,5,6,7,10,11):

| Method | Result |
|---|---|
| msolve | unit in 0.6 s |
| Singular std mod p | TIMEOUT 180 s |
| Singular stage A | dim 27 |
| degBound search | not run on this cell |

### Lean: mask witness table (r8/gen_wtable.py → r8/lean/WT*.lean; core Lean, `decide +kernel`)
- Masks are n-bit (ω = mask value = colex). For each d-subset the file stores one (σ,τ) digit with mask(hI) < mask(I), or a rep marker.
- The checker walks `subsets n d` (increasing by construction) in step with the digit list. It also checks the rep count.
- 3×3 d4: 126 subsets, 7 reps (= orbitw). Builds in about 1.3 s. Axioms: [propext].
- 3×5 d6: 5005 subsets, 26 reps (= orbitw). Builds in 21 s. Axioms: [propext].
- 4×5 d7: table generated (77,520 subsets, 80 reps = orbitw, 358 KB file). The kernel check was killed (exit 137, memory) after about 110 s, twice. Next: split into one theorem per chunk of subsets.
- Not yet linked to the Finset glue (Level3x3Sym). No commits.

### Status (r8/table8.py fixes the table7 label bug: the 2 'not run' cells were OOM)
- 4×5 d7 (80 reps):
  - Closed over ℚ: 45 = 8 with sympy-verified certificates + 34 by exact Singular std over ℚ + 3 FK.
  - emptyQ-trusted (modStd only): 1.
  - Open: 34 = 7 mod-p units (msolve, 2 primes) + 27 with no result.
- 3×5 d6 (26 reps):
  - Closed over ℚ: 18 = exact std over ℚ 16 + FK 1 + R6 1.
  - emptyQ-trusted: 2.
  - Open: 6, of which 2 are mod-p units under msolve.
- LS(3,5)=5 NOT closed.

## Round 9 (24 Nov 2026, from 17:07 CET; colex; 4 GB caps)
Status vocabulary, one per cell: V (explicit μ over ℚ, sympy-expanded, every g_j recomputed independently) > E (exact ℚ Gröbner, incl. FK) > T (modStd multimodular) > M_p (unit mod 2 primes, NOT a proof) > O (open).

### Task 1: certificate extraction (r9/dd.py)
- Method:
  1. Sort generators by (degree, length) and binary-search the shortest unit prefix with msolve.
  2. Run ddmin on that prefix. Each membership test is msolve -g 2 mod 32003, with a 10 s cap; a timeout counts as "not unit", which is the conservative direction.
  3. Lift over ℚ on the support, then run cert_verify.
- Progress when stopped (support size after ~105–125 tests):

| Cell | Generators | Unit prefix | Support so far |
|---|---|---|---|
| (2,3,5,6,7,10,11) | 1621 | 1277 | 198 |
| (1,2,3,4,6,7,10) | 824 | 764 | 260 |
| (1,2,5,6,10,11,15) | 4056 | 4025 | 405 |

- ddmin did not converge within budget, so no ℚ lift was attempted. **No new V.** The other 9 targets were not reached.
- The user's amendment (minors before P_k in the prefix order) was not rerun.
- Lean risk: supports of about 200 generators with cofactors of degree about 4 (B=6–7) are probably too big for `linear_combination`.
- Case-split branches still owed: (0,1,2,3,6,10) a0_4≠0 and (0,1,2,5,6,7) a0_8=0. Not done; both cells stay O.

### Task 2: Theorem A gate (LS(3,5)=5 via K = L ∩ R°)
- **P2|_H formula** P2 = ½(|w|² − q(q−1)|a|² − p(p−1)|b|²): checked exactly in sympy for 3×5 and 4×5 (r9/p2check.py).
- **L-gct-157 check** (pequalnp-proofs/lean/PEqualNP/Gct/L157.lean, `theorem PEqualNP.Gct.L157`, proved via centred_of_rado L171):
  - Hypotheses: L ⊆ (Fin 3 × Fin q → ℂ); every t ∈ L has all row sums 0 and P2(t) = P3(t) = 0, written as explicit matching sums.
  - Conclusion: finrank L + 1 ≤ q.
  - Field ℂ. There is no explicit base point or level value: the level conditions F(J+t) = F(J) = q!/(q−p)! with J = all-ones are equivalent to P1=P2=P3=0 on L by the Minc expansion.
  - It matches Cor 4.2: K = L ∩ R° satisfies these hypotheses, so dim K ≤ 4. Lemma 4.1 gives dim K ≥ 6 − 2. So dim K = 4 and L → V_r is onto.
  - I did not re-run axioms for L157 this round.
- **𝒦 gate** (r9/kgate.py: cells of Gr(4,12) in coordinates f_ij = e_ij − e_i4; level ⇔ x-coefficients of P2, P3 vanish; std mod p):
  - First pass, 225 of 495 cells, in order of size: 123 empty, 18 dim 0, 28 dim 1, 21 dim 2, 12 dim 3, 5 dim 4, 3 dim 5, 15 TIMEOUT.
  - So **dim 𝒦 ≥ 5, and the gate is NOT passed** (𝒦 is not small).
  - The S3×S4 lex-orbit reduction (no extra minors: I ≤ piv(hgK) ≤ sorted(hI)) leaves 11 cells. These are the largest cells, 20–24 unknowns, and they time out at 240 s. Components up to G were not computed.
- **Positive control:**
  - Row witness: L5 ∩ R° = row-0 sum-zero space (dim 4), the origin of the 𝒦-cell (0,1,2,3).
  - Column witness: L5 ∩ R° = span{f01, f02, f03} (dim 3; Lemma 4.1 bound d−2 = 3). Its 3-dim cell (1,2,3) timed out at 200 s.
  - Fibre-system control (r9/fibre.py), with K fixed at the row-witness point:
    - one V_r row (d=5): NOT unit, so the witness L5 is recovered;
    - two V_r rows (d=6): unit (consistent).
- **Fibre systems on the 18 zero-dim 𝒦 cells** (16 σ unknowns + cell params, mod p): 14 unit, meaning no level 6-dim L over these K, mod p only. 4 TIMEOUT at 60 s: (0,2,10,11), (1,8,10,11), (2,4,9,11), (2,5,8,11).
- **No counterexample** (non-empty orbit-minimal cell) found anywhere.

### Task 3: Lean witness lemma (r9/gen_chunks.py → r9/WC*.lean; core Lean, no Mathlib)
- Statement: `all_good : ∀ m ∈ subsets n d, Good m`, where `Good m := m ∈ reps ∨ ∃ i j, act (rowPerms.getD i []) (colPerms.getD j []) m < m`. Masks have ω = colex value.
- Chunked by the two largest elements: one `decide +kernel` theorem per chunk. Assembly uses a proved membership lemma for `subsets` and case analysis by `omega`/`rcases`.

| Case | Chunks | Reps | Build time | Axioms |
|---|---|---|---|---|
| 3×3 d4 | 21 | 7 | ~1 s | [propext, Classical.choice, Quot.sound] |
| 3×5 d6 | 55 | 26 | 25 s | [propext, Classical.choice, Quot.sound] |
| 4×5 d7 | 105 | 80 | 352 s, no memory kill | [propext, Classical.choice, Quot.sound] |

- **Not yet linked** to the Finset glue (wt2 on Finset (Fin p × Fin q)). The missing bridge is mask(S) = wt2 S plus the image lemma.
- The conditional Theorem B (one hypothesis 1 ∈ J_I per open cell) needs a 4×5 glue analogous to Level3x3Sym, which does not exist yet. Only the plan exists; there is no Lean draft.

### Status per cell (r9/status9.py → r9/status9.json)
- 3×5 d6 (26): V 0, E 18 (incl. FK 1), T 2, M_p 2, O 4. LS(3,5)=5 NOT closed.
- 4×5 d7 (80): V 8, E 37 (incl. FK 3), T 1, M_p 7, O 27.

### Claims ledger
| Claim | Level | Where | Notes |
|---|---|---|---|
| 3×3: no 4-dim level space; finrank ≤ 3 | V (Lean Qed) | lean5/Level3x3Sym.lean | axioms propext/choice/Quot.sound |
| 4×5 cells closed with sympy-checked μ (8) | V | r7/cert_*_0.txt, cert_verify.py | |
| 4×5 cells closed by exact ℚ std / FK (37) | E | qorbit, mw_exp deg-3, R6 | Singular output, no exported μ |
| 3×5 cells closed by exact ℚ std / FK (18) | E | r7/run_3x5_d6_rr_c0.jsonl | |
| modStd closures (4×5: 1; 3×5: 2) | T | r7/modstd*.log | |
| msolve units (4×5: 7; 3×5: 2) | M_p | r8/ms_*.out (p=32003, 65521) | not a proof |
| 14/18 zero-dim 𝒦 cells admit no level L | M_p | r9/fibre.jsonl | mod p only |
| dim 𝒦 ≥ 5 | M_p (lower bound) | r9/kgate_k4_c32003.jsonl | gate not passed |
| Witness lemmas WC334/WC356/WC457 | V (Lean, core) | r9/WC*.lean | not linked to glue |
| P2|_H formula (3×5, 4×5) | V (sympy identity) | r9/p2check.py | |
| LS(3,5)=5 | O | | 4 O + 2 M_p + 2 T cells remain |
| "27% of 4×5 cells closed" | SUPERSEDED (R5) | | cell count, not by unknowns; retracted |
| "Top cell = generic case / positive control" | SUPERSEDED (R6/R7) | | top cell is FK-trivial |
| "Lex minors closures" (R5, 20 cells) | SUPERSEDED / not counted | | no lex positive control; Lean uses colex |
| "FK λ separators / row-rank minors cut cells" | SUPERSEDED (R8) | | λ condition open-dense; row rank redundant for closures (0 certs used it) |
| "LP rule closes large cells" | SUPERSEDED | | LP reduces ≤ 23 unknowns, closes none of the open cells |

## Round 10 (go 18:17 CET, [pt402u]) — eliminate σ analytically; change the proof object

### Item 1: A_K and the push-down (3×5, d = 6)
- Set-up (r10/ak.py). For K ∈ 𝒦 ⊂ Gr(4, R°), L = K ⊕ span{v_i + σ_i}, σ_i = Σ_{c∉piv K} s_{i,c} f_c. The σ-linear equations are B(κ_a, v_i+σ_i) = 0 (4) and C(κ_a, κ_b, v_i+σ_i) = 0, a ≤ b (10). So A_K is 14×8, the same matrix for i = 1, 2, and the 16-unknown matrix is A_K ⊕ A_K. "Rank 16" means rank A_K = 8.
- Positive control (row witness, K = row-r sum-zero space, r = 0, 1, 2): rank A_K = 4 (the B-rows have rank 4; the C-rows are identically 0, because two κ's in one row kill every P3 term). The control point is therefore itself a rank-drop point.
- **Generic rank is not 16 on all of 𝒦.** Rank is component-dependent:
  - zero-dim cells, exact over ℚ per minimal prime of I_K (r10/fibprime.py → r10/fibprime_final.jsonl; ranks cross-checked by sympy at the explicit algebraic points in r10/ak_points.json): primes with rank 8, 7, 6 and 5 all occur. Cells (4,9,10,11), (5,8,10,11), (1,8,10,11), (1,6,8,11), (2,5,8,11), (3,5,8,10) have rank 7 only; (6,8,9,11) and (3,6,8,9) rank 6; (7,8,9,10) rank 5. The rest mix 8 and 7.
  - positive-dim cells (r10/akslice.py: j random rational hyperplane slices; zero-dim primes of a j-slice are generic points of j-dim components): ranks 8, 7 and 6 at the sample points (partial run, r10/akslice.jsonl). Lower bounds are certain. "= generic rank" is probabilistic (random slice), not proof.
  - Rank 8 with [A|b] of rank 9 (σ-system inconsistent, so the fibre is empty by linear algebra alone) occurs on primes of (2,4,9,11), (3,4,9,10), (0,2,10,11) and (0,3,9,11).
- **Kernel at the rational rank-drop points** (r10/kernel.py → r10/kernel.json): every such K seen has row-projection ranks (0,1,3), or (0,0,4) for the witness. The kernel vectors are supported on the rows K misses, e.g. at (7,8,9,10) ker = <[−1,0,0,½,½ | 1,0,0,0,−1 | 0]>, …. Mechanism: C(κ,κ',·) ≡ 0 for κ, κ' in the same row, so a row-concentrated K loses C-rows. Conjecture, not proved: rank A_K < 8 ⇔ K is row-degenerate in this sense.
- **Push-down, the per-prime proof object.** For each minimal prime P of I_K: if rank 8, σ is the unique Q[a]/P-point (Cramer) and the remaining equations B(w_i,w_j), C(κ,w_i,w_j), C(w,w,w) become a K-ideal; if rank < 8, the σ-kernel parameters (8 − r per i) stay as variables. Computed as std(P + all fibre equations) over ℚ.
  - **All 18 zero-dim 𝒦 cells, every minimal prime: fibre empty over ℚ (E).** 59 primes in total. This supersedes R9 (14 M_p + 4 timeouts).
  - Positive-dim cells, whole-cell fibre std over ℚ (r10/fibcell.py, partial): empty (E) for (8,9,10,11), (4,8,10,11), (5,8,9,11), (6,8,9,10), (5,8,9,10), (4,5,10,11), (4,6,9,11), (4,7,9,10), (5,6,8,11), (5,7,8,10), (6,7,8,9) — 11 cells at snapshot; timeouts (150 s): (4,8,9,11), (4,8,9,10), (2,8,9,11), (3,8,9,10); run still going (r10/fibcell.jsonl). Every sampled point fibre in akslice is also empty.
  - Not yet covered: the rest of the 69 non-empty positive-dim cells and the 15–19 kgate timeouts. **LS(3,5) = 5 is NOT closed.**
- Stop condition (1), as instructed: the rank is below 16 on whole components, so the rank and kernel are reported above. The push-down was still done per prime, which is the case split the instruction asks for.

### Item 2: certificates
- E18 lifts (r10/lift18.sh, RR=0, mdeg 3, ℚ): **16/18 lifted and sympy-verified → V.** Every generator is identified as a P2/P3 coefficient or a colex minor (≤ 3); supports are 3–50 generators. The two others, (0,1,2,6,7,10) and (0,2,3,4,5,6), run out of memory in Singular lift at 4 GB with mdeg 3 and with mdeg 2. They stay E.
- **Stop rule triggered.** The difficult cells (R9 ddmin supports 198/1621, 260/824, 405/4056) still need ~200+ generators, and nothing in R10 reduced that. ddmin/minors-first is abandoned as the main route.
- **Structural decomposition, stated precisely (3×5, d = 6)**, replacing the per-L-cell certificates:
  0. (Lean, L157, done) level L ⊂ H, dim L = 6 ⇒ K = L ∩ R° has dim exactly 4 (≥ 6 − 2, ≤ 4).
  1. (algebra) L = K ⊕ graph(σ), σ: V_r → R°/K. The equations split as I_K (K-level), A_K σ_i = −b_i, and the residual R(σ) (B(w_i,w_j), C(κ,w_i,w_j), C(w_i,w_j,w_k)).
  2. (cover) Schubert cells of Gr(4,12) up to S3 × S4 (orbit-min pivot sets). Cells with 1 ∈ I_K get a small certificate each (123 cells).
  3. (components) for each non-empty cell, the minimal primes P of I_K.
  4. (linear elimination) rank r_P of A_K mod P. r = 8: σ by adjugate, so the certificate is 1 ∈ P + R(σ_P). r = 8 and rk[A|b] = 9: the certificate is just the inconsistency (a 9-minor ∉ P). r < 8: kernel parameters, so the certificate is 1 ∈ P + R(σ_0 + ker) in 2(8 − r) extra variables.
  5. Each stage has its own certificate. Current evidence is E (Singular std over ℚ) for stages 3–4 on the 18 zero-dim cells and part of the positive-dim cells. No V-level stage certificates have been extracted yet.
  - 4×5 d7: the analogue needs K = L ∩ R° in Gr(4,16) (dim K = 4 by L157), which is much bigger. Not started.

### Status (status10.json)
- 3×5 d6 (26 cells): V 16, E 2, T 2, M_p 2, O 4. Was V 0 / E 18.
- 4×5 d7 (80 cells): V 8, E 37, T 1, M_p 7, O 27 (unchanged).

### Claims ledger, R10
- NEW (E): the fibre over every point of the 18 zero-dim 𝒦 cells is empty (all 59 minimal primes, std over ℚ).
- NEW (V): 16 of the E18 3×5 cells now have rational certificates verified by sympy.
- NEW (fact, exact): A_K has rank 4 at the row witness. Ranks 5, 6 and 7 occur on zero-dim components (exact). So "generic rank 16 on 𝒦" is FALSE as a global statement.
- NEW (E, partial): whole-cell fibre empty over ℚ for the 11 positive-dim 𝒦 cells listed above (of 69).
- OBSERVATION (not proof): rank drop ⇔ row-degenerate K (5 rational points only).
- SUPERSEDED: R9 "18 zero-dim 𝒦 fibres: 14 M_p + 4 timeout" → now 18 E.
- UNCHANGED: LS(3,5) = 5 open; L_gct_219 open; no counterexample found.

- R10 final snapshot (runs killed 25 Nov 08:2x Manila / 01:2x CET; box clock jumped so 150 s caps were not honoured): whole-cell fibre empty over ℚ (E) for 18 of 69 positive-dim cells: (8, 9, 10, 11), (4, 8, 10, 11), (5, 8, 9, 11), (6, 8, 9, 10), (5, 8, 9, 10), (4, 5, 10, 11), (4, 6, 9, 11), (4, 7, 9, 10), (5, 6, 8, 11), (5, 7, 8, 10), (6, 7, 8, 9), (4, 5, 9, 11), (4, 6, 8, 11), (4, 6, 9, 10), (4, 7, 8, 10), (5, 6, 8, 10), (5, 7, 8, 9), (4, 5, 9, 10). Timed out/killed: (4, 8, 9, 11), (4, 8, 9, 10), (2, 8, 9, 11), (3, 8, 9, 10), (0, 8, 10, 11), (1, 8, 9, 11), (2, 8, 9, 10), (0, 8, 9, 11), (1, 8, 9, 10), (4, 5, 8, 11). akslice: 31 cells sampled, no non-empty sample fibre.

## Round 11 (go 08:55 Manila / 01:55 CET; steering 09:14, 09:53) — elimination tree / constant-pivot substitution prototype (r11/)
RGR. Red: r11/test_tree.py written first (r11/red.txt: ModuleNotFoundError). Green: r11/tree.py (flint nmod_mpoly mod
P = 1073741827; EXACT=1 → fmpq_mpoly + Singular std over ℚ at leaves), r11/subonly.py (substitution only, per user 09:53).
Generators = R7–R10 cell generators (P_k coefficients after P1 + colex minors ≤ 3, no row rank/FK), exported by r11/dump.py.
- Constant pivot = unknown v occurring in some generator g only linearly with nonzero constant coefficient (deg_v g = 1,
  ∂g/∂v ∈ ℚ*); v := −(g − a v)/a. Every substitution comes from a cell generator ⇒ a certificate for the reduced ideal pulls
  back to a cell certificate. Branch (tree.py only): smallest non-constant coefficient h of a variable; cover h ≠ 0
  (homogenised substitution, Rabinowitsch t·∏H − 1 at the leaf) ∪ {f = 0 : f | h irreducible}. That is the user's "single
  low-degree determinant per node" with 1×1 determinants.
- Positive controls (witness cells 3×5 d5 (0,1,2,3,5) 44 unk., 4×5 d6 (0,1,2,3,5,10) 72 unk., row and column witnesses):
  - substitution only: never produces a constant; witness vanishes on every reduced generator (4/4). Pinned variants
    (all but K coordinates fixed to the witness, then substitution): msolve mod 32003 NONUNIT for 355-row pin25 (13 unk.)
    and 456-row pin30 (10 unk.); 355-col pin30 TIMEOUT 150 s; 456-col pin40 and the unpinned reduced cells: msolve segfault
    at 1.5 GB (memory). None closed.
  - tree with branching (DMAX 7, LEAF_U 8): 355 row/col: not closed; witness tracked through every split and its leaf
    vanishes at the witness; but 33–41 leaves, mostly TIMEOUT/OOM (positive-dimensional leaves) → branches DO multiply on
    non-empty cells. 4×5 deep/mid variants abort (flint OOM at 3 GB, expression swell in the h ≠ 0 homogenisation).
- (2,3,5,6,7,10,11) pilot (smoke test only, user runs it over ℚ): tree mod p closes, 3 leaves / 6 nodes, max leaf 31 unk., M_p.
- **(1,2,5,7,10,11,15)** (T cell, lift OOM in R7): substitution 54 → 31 unknowns (23 eliminations), 4197 → 1129 gens.
  msolve mod 32003 on the reduced ideal: UNIT (M_p; cell already T). Tree mod P: 2 leaves (1 split), both UNIT ≤ 0.3 s.
  Std over ℚ of the reduced ideal: see final line below.
- Source-built msolve (0ae16f2) mod 32003 after substitution:
  (1,2,3,6,7,10,15): 61 → 54 unk. (7 elims), 1917 → 1061 gens: UNIT (M_p; was M_p).
  (0,2,5,6,10,11,15): 56 → 37 unk., 4265 → 1201 gens; (0,1,5,6,10,11,15): 57 → 39 unk., 4349 → 1221 gens:
  segfault (memory) at 2.5 GB; rerun at 3.5 GB see below.
- Lean reflection data format: sketch in r11/lean_format.md (not built).
- Ledger R11: no level changes yet unless stated below. Mod-p results stay open (M_p). Branching tree: risk realised on
  non-empty (control) cells; on the two empty cells tried, substitution alone did almost all the work (0–1 splits).
- Update: (0,2,5,6,10,11,15) and (0,1,5,6,10,11,15) msolve on the reduced ideal also segfaults at 3.5 GB. Tree mod p (LEAF_U 30, DMAX 7):
  (0,2,5,6,10,11,15): CLOSED mod P = 1073741827 and mod P = 2147483629, 15 leaves / 39 nodes, max leaf 31 unk., ≤ 2.3 s, ≤ 518 MB
  per leaf → O → **M_p** (not proof). (0,1,5,6,10,11,15): 10 UNIT, 5 leaf OOM (1.5 GB), 1 node cap → stays O.
- T cell std over ℚ of the reduced ideal (31 unk., 1129 gens, 3.5 GB, timeout 3000 s): running at report time
  (r11/red_457_1-2-5-7-10-11-15.std.out). No level change for the T cell yet.
- Status changes R11: 4×5 (0,2,5,6,10,11,15) O → M_p. Counts 4×5: V 8, E 37, T 1, M_p 8, O 26. 3×5 unchanged.

### R11b: linear_combination capacity benchmark (r11/lc_bench/, 26 Nov, Lean v4.36.0 + Mathlib from pequalnp-proofs/lean, read-only)
Generator-form standalone `example (vars : ℂ) (h_i : g_i = 0) : (1:ℂ) = 0 := by linear_combination Σ c_i * h_i`, heartbeats via
IO.getNumHeartbeats around the command (Elab.async false), units = maxHeartbeats units (default limit 200000). Mathlib import
alone ≈ 4–5 s wall, ≈ 6.0 GB RSS (so the 4 GB cap cannot apply to Lean+Mathlib). Results in r11/lc_bench/summary.json:
 3x3 33_21 (9 v, 3 gens, 3 terms) 315 kHB 0.04 s | 33_0 (16 v, 16 gens, 16 t) 3.3k 0.25 s | 33_4 (12 v, 19 g, 64 t) 6.2k 0.5 s |
 33_22 (9 v, 11 g, 117 t, deg 4) 6.9k 0.6 s | 33_6 (13 v, 14 g, 197 t) 10.7k 0.9 s | 33_15 (13 v, 18 g, 477 t, deg 4) 26k 2.7 s
 4x5 (24–27 v, 31 g, 107–142 t, deg ≤ 2) 4–6k, ≤ 0.6 s | 3x5 0-3-4-5-6-7 (30 v, 30 g, 300 t) 16k 1.5 s |
 3x5 1-2-3-6-7-10 (34 v, 49 g, 1219 t, deg 4, 27 KB) 72k 8.4 s | 3x5 0-2-5-6-10-11 (21 v, 26 g, 1436 t, deg 5, 34 KB) 108k 14 s |
 3x5 0-1-3-6-7-10 (28 v, 37 g, 3302 t, deg 7, 96 KB) needs maxRecDepth; 347k HB (> default 200k) 60 s, 8.6 GB RSS |
 3x5 0-1-5-6-10-11 (30 v, 36 g, 16148 t, 396 KB) > 60 s (timeout).
In-file 3x3 μ-form cell lemmas (lean5/Level3x3d4.lean): cell 32 whole file 7 s; cell 15 (lc 1334 terms, 191 KB) 53 s.
Verdict: linear_combination is fine up to ~1.5k cofactor terms (< 15 s, < 110k HB); ~3k terms is the practical ceiling
(needs maxHeartbeats/maxRecDepth raised, ~1 min, +2.5 GB); ≥ ~10k terms → reflection. Cost tracks cofactor terms/degree,
not #generators or #vars.

## Round 12 (2026-11-26, Manila) — vJ219 filter, O-cell sweep under 3.5 GB caps

**Origin check (read-only clone /tmp/pnp-check).** The user's R12 work is on `origin/claude/vigilant-bell-zu78zl`: census of the 35 O/M_p/T 4x5 cells at 32003
(Singular substitution + msolve, 7 GB, 1800 s; commit 340f96b): 10 unit, 19 OOM, 3 timeouts, 3 without a substitution result, no non-unit cell;
OOM retries at 13 GB (6c6dc95) still OOM for (1,2,3,6,7,8,10), (0,2,3,4,5,6,10), (0,1,2,3,6,10,15); then lift/Macaulay work on (1,2,5,7,10,11,15)
(912bf63, 3760dc4, c5fd953: no degree-4 certificate on the 85-generator support) and r13 core-slice/215 map. vJ219 itself is a3e6954 on
`origin/claude/funny-ptolemy-wm1ixh`. Copies: r12/user_census_32003.jsonl, r12/user_retry_oom.jsonl.

**vJ219 filter (r12/vj_filter.py → vj_filter.json).** Exact fact: with RREF rows, rows whose pivot lies outside matrix row i are independent on the
outside-row-i part, so u_i ≤ #pivots in row i; for i = 3 (positions 15..19) u_3 = #pivots in row 3 exactly. Sufficient closure test: ≥ 4 rows with
pivot in row i whose every entry outside row i is identically 0 under the degree-1 colex minors (forced-zero coordinates / forced-zero P1 entries).
Result: **0 of 80 cells closed.** 62 cells have ≤ 3 pivots in every row (vJ219 can never apply). 18 cells have 4–5 pivots in one row — always row 0
(colex-min form), whose rows carry free entries in rows 1–3, so no row is forced into V_0: 8 E, 9 O, 1 M_p (1,2,3,4,6,7,10). Positive test
S=(0,1,5,15,16,17,18) is detected (4 rows in V_3). Within those 18 cells vJ219 only removes the sublocus u_0 ≥ 4 (rank of the rows-1..3 block ≤ 3).

**O cells (3.5 GB, 90 s msolve).** Not repeated: plain 32003 census (user did it at 2x our memory and 20x our time).
- (1,2,3,6,7,10,15) [M_p]: 61→54 u; msolve unit at 32003 AND 1073741789 (3 s each). Singular std over Q: timeout 120 s → stays M_p (2 primes).
- (0,1,5,6,10,11,15): 57→39 u, 1221 gens; OOM at 3.5 GB at both primes. (2,3,4,5,6,10,11): 64→58 u, 944→720 gens; OOM both primes.
  (0,1,3,5,7,10,11): 68→56 u, 1465→731 gens; OOM at 32003, timeout at 1073741789. All stay O (user census: unit mod 32003 at 7 GB).
- Tree fallback: Python under 3 GB → FLINT allocation failure in < 25 s on the first 6 cells tried; (1,2,3,5,6,10,15) at 4 GB reaches the 60-node cap
  at depth 7 with leaves still at 51 unknowns (63 start) and hits the 110 s wall. The remaining 16 tree runs were stopped as futile at this cap.
- No non-unit result anywhere: no counterexample candidate.
**Exact promotion:** no M_p cell has ≤ 24 reduced unknowns (smallest 33), nothing promoted.
**Counts unchanged:** 4x5 V 8, E 37, T 1, M_p 8, O 26 (r12/status12.json).

## Round 13 (2026-11-26, Manila) — structural track: L-gct-215 case tree at dim 7; chosen case MidCase-u3 (lT) → QEX

**Map / zero overlap.** `L_gct_215.lean` (7559 lines; read-only in the main checkout, untouched): `aDe` splits a dim-8 level
L into vJ (`aEn`), MidCase = u∈{2,3} (`aGj` = `uR rG pZ sV`; `sV : lT` is the u=3 branch, `uR` reduces u=2 to it through the
mI machinery around l.1792–2210), mI (`aCb`) + eI (`vV`/`aEw`, needs `aEv`, `aDh`), HighPair (`aFy` = `yG nI4 nI5 nI6`), vK (`aGe`).
User: vJ219 proved (PR #1 open, `claude/funny-ptolemy-wm1ixh`, a3e6954 + review fixes d2d7e85); `vigilant-bell` has only the
215 case map (2346210) and a core-slice probe (4f8679e); nothing claimed for MidCase/mI/eI/HighPair/vK. Picked MidCase-u3.

**Sharpness (all at dim 6; only the first is exact).**
- u=(3,0,0,0): EXACT 6-dim level space `L = {row 0: Σ=0, t(0,2)=0} ⊕ {column 2 with column sum 0}` (r13/wit_u3.py: sympy checks
  perm(J+t)−120 ≡ 0, dim 6, u=(3,0,0,0), pair ranks 01/02/03=5, others 2). So lT is exactly the step 6→7.
- Numerical only (r13/lsearch.py, probe_u*.py; real LM, residual at generic points, fresh-point check): 6-dim level spaces with
  u=(2,0,0,0) (rms ~1e-9), u=(0,1,0,0), u=0 with a pair rank 6 (=dim, HighPair analogue), u=0 with all pair ranks ≤ 6 (vK).
  Controls: full 6-dim found (rms 1e-11); full 7-dim not found (rms 0.67); equal-column (vI) 5-dim found, 6-dim not (20 restarts).
  ⇒ every case of the tree is sharp at 6 (numerically); none has slack that a cheaper bound could use. eI at dim 6 looks true.

**Reduction of lT7 (exact algebra).** u L 0 = 3 ⇒ L ⊓ V_0 = U_η = {w : Σw = 0, η·w = 0} (η non-constant, normalised
η = (0,1,η2,η3,η4) after a column permutation and an affine change). π_{rows1..3} : L → C^{3×5} has kernel U_η, image X of dim 4.
perm is linear in row 0, so for x ∈ X: G3vec(1+x) ∈ span(1,η) — homogeneous parts separately: column sums c(x), Q2vec(x),
G3vec(x) ∈ span(1,η); and the row-0 part r(x) matters only through Σr = −T(x) (forced in degree 1) and ρ(x) = η·r (a free
linear form). So lT7 ⇔ no (η, X ∈ Gr(4,15), ρ ∈ X*) satisfying those identities. r13/lt7_sys.py writes one affine chart.

**Computation (fail fast).** η = e_1 (type (4,1), the witness type), dim 7: two charts, 48→36 unknowns, 167→155 gens after
constant-pivot substitution; msolve TIMEOUT 90 s at 32003 and 1073741789 (3.5 GB) on both. Dim-6 controls (39→30 u) also TIMEOUT
(positive-dimensional, did not close — as required). Full coverage would need ~1365 X-charts × 6 η value-partition types
(5 of them with continuous η). ⇒ **QEX**: brute-force charts are cell-sized (36+ unknowns); no Lean attempted.
What would unblock: a vJ-style linear collapse — use c(X) ⊂ span(1,η) (rank ≤ 2) to split X = X0 ⊕ (≤2), X0 with zero column
sums, move X0 to ω-coordinates as in `vN`, and split on η's value partition; target ≤ 6 unknowns per chart like vJ219.


## Rounds 14–18 (2026-11-27–28, Manila) — Subcase A 838/840 E; B 40/40 M_p; C 103/180 E, 0 NONUNIT

Round 14 built the 4 × C(10,4) = 840-chart atlas of MidCase u=3, Subcase A (dim X_0 = 4) and showed every chart is UNIT at two primes. Round 15 / 15b / 15c closed 838 of them over ℚ (702 by constant-pivot substitution, 127 by `std`, plus later `modStd` / variable-splitting closures) and verified 817 exact ℚ cofactor certificates. Two charts remain open (`ab_m1_p0-1-2-3`, `ab_m2_p0-1-2-3`). Round 15d closed `ab_m1_p0-1-2-3`/`nz_z0_nz` (string-level locator + 31-gen support, modStd UNIT 112 s) and all of `ab_m2_p0-1-2-3`/`nz_nz_nz` except the specialised 25-gen leaf B=0 ∧ C=0. Round 15e split that 25-gen leaf on the shared cofactor F and on (m3_4+1), (m3_5−m3_7), (m0_4+1), (m1_4+1): eight specialised branches UNIT in 0–85 s. Round 15f closed the LC(P2,e3)=0 half of `m35z_bothnz` (UNIT 9 s) and applied further unit-lc elims (e3, e4, m1_6, m2_7); two subleaves remain (`m35z_P2nz`, `e4_bothnz`, both 180 s TO). The other remaining leaf is still `nz_nz` of the G-fixed cell (11 MB; 90 s shrink_leaf first-check not retried in 15d–15f). A post-hoc `lift` on the already-UNIT 158 KB branch `ab_m2_p0-1-2-5_nz` timed out at 90 s. `ab_m2_p0-1-2-5` was fully E-closed in 15c. Symmetry G = S_5 × ℤ/2 does not permute RREF cells and cannot transport a small closed certificate onto the open sink. Lean QED was not started. Full checkpoint, remaining leaves, coverage audit, and the next step: `gct219/r15/notes.md` and `gct219/r15/summary.json`.

Round 16 (2026-11-27 19:35–20:13 Asia/Manila) split into a strictly bounded R15 closeout and Subcase B. Part 1 ran the two pre-written 300 s scripts `m35z_P2nz_elim427` and `e4_elim_e3_16_27` (both TIMEOUT `rc=124`) and the 90 s `shrink_leaf` first-check on the 11 MB `nz_nz` leaf (TIMEOUT 90.2 s, inconclusive). No new subleaf splits; Subcase A counts stay 838/840 E, 817/840 certs. Part 2 set up Subcase B (`dim X_0=3` plus a 4th vector y with nonzero column sum in `span(1,η)`) in vN / cube-root coordinates on the 40 A3 NONUNIT survivors, as the cover B1 ∪ B2. Positive control first: `wit_u3` is MODE W (`dim X_0=2`, dim 6), not a B point; the existing `Wab_m2_p2-7_fix` Groebner basis modulo 32003 has length 20, not `[1]`, so the algebra does not falsely kill the dim-6 witness. All 40 survivors are UNIT at 32003 and 1073741789 in both B1 and B2 (0 NONUNIT / TO / OOM). 24 mode-charts close immediately by constant-pivot substitution over ℚ (`1` already in the reduced ideal); 48 more close by fast Singular `std` over ℚ (typically 0–7 s); 8 mode-leaves remain `std` TIMEOUT at 15 s and 60 s but are already UNIT at both primes. Thus 72/80 mode-charts are E-closed and 35/40 survivors have both modes E-closed over ℚ. The 6 A3 TIMEOUT charts were probed as B: two B1 UNIT at 2 primes, the rest mostly 60 s TIMEOUT, plus one flint `const_pivots` OOM on `B2ab_m2_p0-1-3` (not a geometric counterexample). Subcase C (`dim X_0=2` plus two y's with `s=1` and `s=η`) is 4×C(10,2)=180 charts; MODE W remains the dim-6 control. Full write-up: `gct219/r16/notes.md` and `gct219/r16/summary.json`. `pequalnp-proofs` left clean on `main` (ahead 181; no commits).

Round 17 (2026-11-28 18:21–18:59 Asia/Manila) ran Subcase C (`dim X_0=2` plus two extra vectors with `s(y1)=1` and `s(y2)=η`; 4×C(10,2)=180 charts). Positive control first: `Wab_m2_p2-7_fix` re-run at 32003 is still NONUNIT (basis length 20, 86 ms); a fresh unfixed `Wab_m2_p2-7` is also NONUNIT. C on the same chart differs from W by the extra `s=1` vector (`w1_*`, `r3`) and by specializing the remaining column sum to `η` (no `lam`). `Cab_m2_p2-7` is UNIT at both primes; that is not a false kill of `wit_u3`. All 180 C charts were generated and given a first pass (easy-first, 15 s msolve after an early 60 s TIMEOUT on `Cab_m1_p0-1`): **41 CONST_Q**, **86 UNIT at both primes**, **18 msolve TIMEOUT**, **35 subonly/flint OOM** under the 4 GiB cap, **0 NONUNIT**. Fast `std` over ℚ on 55 of the 86 UNIT_2P leaves gave 49 UNIT (typically 0–2 s) and 6 TIMEOUT at 15 s; 31 UNIT_2P leaves were not yet attempted. E-closed over ℚ: **90/180** (41 subst + 49 `std`). The 8 Subcase B `std`-TO mode-leaves were not retried. MidCase u=3 remains `qed=false` (A 838/840 E with 2 open leaves; B 40/40 M_p and 35/40 both modes E-closed; C 90/180 E, 0 NONUNIT, unsettled TO/OOM). Full write-up: `gct219/r17/notes.md` and `gct219/r17/summary.json`. `pequalnp-proofs` left clean on `main` (ahead 181; no commits).

Round 18 (2026-11-28 19:01–19:39 Asia/Manila) continued Subcase C from the R17 leftovers (artifacts in `gct219/r18/`). The 31 UNIT_2P charts not yet `std`'d: 15 s gave 10 UNIT and 21 TIMEOUT; a 60 s follow-up on 15 of the 27 `std` TOs added 1 UNIT (`Cab_m4_p0-6`, 38 s) and 14 TIMEOUT (12 not reached). The 35 flint `const_pivots` OOMs were all retried on unreduced gens: 16 UNIT at both primes, 19 TIMEOUT at 15 s, 0 NONUNIT, 0 OOM left; unreduced `std` then closed 2 of those 16 over ℚ. Five of the 17 reduced 15 s msolve TOs were retried at 60 s and still TIMED OUT (`Cab_m1_p0-1` already a 60 s TO in R17). No Subcase B retries. Subcase C is now **103/180 E** (41 subst + 60 reduced `std` + 2 unreduced `std`), 102 UNIT at 2 primes, 0 NONUNIT, 37 msolve TIMEOUT, 0 OOM. MidCase u=3 remains `qed=false`. Full write-up: `gct219/r18/notes.md` and `gct219/r18/summary.json`. `pequalnp-proofs` left clean on `main` (ahead 181; no commits).

## R19 (2026-11-29)
C 111/180 E, 36 M_p-only, 33 unresolved (25 ms60 timeouts, 2 msolve segfaults, 6 prior hard), 0 NONUNIT. B 74/80 mode-charts E, 35/40 both modes. qed=false.
- R20 12:41 (Asia/Manila): factor-split driver closes B2ab_m1_p0-3-6, B2ab_m1_p1-3-5, B2ab_m1_p2-3-5 → B 77/80 mode-charts, 38/40 both-modes. C split batch running. No NONUNIT on dim-7.

- R20 final (13:00 Manila, compiled from logs after executor interruption): C 115/180 E (+4 via factor split: m1_p5-9, m3_p0-6, m3_p1-4, m3_p2-4), 32 M_p-only, 33 unresolved, 0 NONUNIT; 19/36 M_p charts split-tried (15 OPEN on budget), 50 charts skipped at deadline. B 77/80 mode-charts, 38/40 both modes; open B1/B2 ab_m1_p1-2-5, B2 ab_m1_p0-2-6. Segfault pair: char-p std 120 s TIMEOUT. qed=false.
- R21 17:25 (Asia/Manila): split batch launched on 50 R20-skipped + 15 retries; W control still NONUNIT/OPEN.
- R21 17:44 (Asia/Manila): fixed split driver closed 6/17 skipped M_p-only C charts (C 121/180 E so far); W control OPEN/NONUNIT.
- R21 (2026-11-30): C 121/180 E, 26 Mp-only, 33 unresolved; B 77/80; A 838/840; U_P cover prototyped (B1ab_m1_p1-2-5 Z piece E); no NONUNIT; qed=false.
- R22 23:49 (Asia/Manila): B1ab_m1_p1-2-5 closed E via U_P 1-swap cover (m1_4=0 | U_{1,4,5}) + factor split; last leaf modStd UNIT/Q 587 s. B 78/80 mode-charts.
- R22 (2026-12-01): B 78/80 (B1ab_m1_p1-2-5 E via U_P cover, r12 UNIT/Q 587s); C 121/180; A 838/840 (nz_nz leaves UNIT mod 2p only); no NONUNIT; qed=false.
- R23 08:40 (Asia/Manila): NOTE modStd UNIT is not an exact Q proof (final test vacuous for G={1}, inhomogeneous); recommend E_modStd vs E_exact audit. Lanes running.
- R23 (2026-12-01): CAVEAT modStd UNIT != proof over Q; prior E counts need exact audit (std/Q or cofactors). No new closures; B2ab_m1_p1-2-5 U_P Z E_modStd, NZ open; nz_nz TO; qed=false.
- R24 10:47 (Asia/Manila): exactness audit started (33 modStd-only charts; 65 leaves). W std/Q NONUNIT size 20. audit_list.json written first.
- R24 (2026-12-02): exactness audit of 33 modStd-only charts. 18 upgraded to exact std/Q (A 832/840, B 75/80, C 115/180 exact E). 15 remain E_modStd. 0 NONUNIT. W stays NONUNIT. qed=false.
- R25 12:10 (Asia/Manila): exact std/Q upgrade attempt on the 15 E_modStd charts started (2 lanes, 1800s caps, DEADLINE 15:09). W std/Q NONUNIT 20.
- R25 (2026-12-02 12:09–15:10 Asia/Manila): longer std/Q on the 15 E_modStd charts. One upgrade: B1ab_m1_p0-2-6 UNIT_Q in 2031 s (unsplit) → B 76/80 exact. A 832/840 and C 115/180 unchanged. 14 charts remain E_modStd (5 finished ERR14; ab_m2_p0-1-2-5 has an ERR14 leaf and a TIMEOUT leaf; 1 deadline-kill; 6 unreached). ERR14 = omalloc OOM under the 3 GiB cap, confirmed. W NONUNIT. qed=false.
- R26 15:17 (Asia/Manila): memory-lean exact std/Q driver (slimgb, notBuckets, sound simplify+interred, no redSB); 3 GiB cap unchanged; DEADLINE 18:17. Validation on W and a known UNIT_Q first, then retry R25 OOM leaves.
- R26 (2026-12-02 15:17–18:05 Asia/Manila): memory-lean slimgb/Q (simplify+interred, notBuckets, no redSB) under the same 3 GiB cap. 9 of 14 remaining E_modStd charts upgraded to exact E → A 837/840, B 77/80, C 118/180. Five remain E_modStd (3 TIMEOUT without OOM, including r12 at 2.01 GiB; 2 still ERR14 OOM: Cab_m4_p2-3, Cab_m1_p3-4). W NONUNIT size 20. qed=false.
- R27 10:54 (Asia/Manila): open A/B leftover leaves first, then longer exact slimgb/Q on the four R26 non-OOM timeouts; same 3 GiB cap; DEADLINE 16:51. W smoke check, then two lanes.
- R27 (2026-12-03 10:55–18:12 Asia/Manila): same memory-lean slimgb/Q under the 3 GiB cap. One chart-level upgrade: B2ab_m1_p0-2-6 unsplit UNIT_Q in 10 s → B 78/80 exact. A 837/840 and C 118/180 unchanged. Open A nz_nz r00/r10 and several B2 p1-2-5 U_P leaves are now exact, but their charts still have TIMEOUT/ERR14 leaves. m36z (R26 TIMEOUT) is UNIT_Q in 7015 s; sibling m36nz_elim timed out at ~2.70 GiB without OOM, so ab_m2_p0-1-2-5 stays E_modStd. B1 NZ r12 SKIPPED_DEADLINE. Cab_m3_p1-4_r11 TIMEOUT without OOM. W NONUNIT size 20. qed=false.
- R28 (2026-12-04 05:38–07:14 Europe/Amsterdam): exact lean slimgb/Q on seven small unreduced C sources (full unsplit charts) plus B1 NZ r12 after r0=r2=0 substitution; same 3 GiB cap. Five chart-level upgrades, all former Mp_only: Cab_m2_p0-8, Cab_m3_p3-5, Cab_m1_p4-5, Cab_m1_p2-6, Cab_m1_p2-4 → C 123/180 exact. Cab_m3_p2-3 and Cab_m2_p2-4 TIMEOUT without OOM (stay Mp_only). B1 NZ r12 subst TIMEOUT 4086 s / 2.73 GiB, no OOM → B 78/80 unchanged. A 837/840 unchanged. C now 123/180 exact, 3 E_modStd, 21 Mp_only, 33 unresolved. W NONUNIT size 20. qed=false. No commit or PR.
- t458u (2026-12-04, Europe/Amsterdam): plan rev 3 saved to gct219/plan-rev3.txt. Step 1 port audit: scratch gct219/port/Port7.lean (imports L_gct_215, chain copied as P7*, h8→h7, finrank W 6→5, aCr m 6→5).
  MidCase7u3 proved modulo k = 6 sorries: s0/s0b in aCr (pN normalization "η 2-valued"; abstract aCr with r(4-set)=5 is false, countermodel r=|S|+1) = new residual (0); sA sV B3 (a); sB aCs a1 (b); sC1 aAk surjectivity, sC2 aAk nonzero kernel (c).
  pN does NOT survive at dim 7. Step 2: the 62 open C charts (R27 count; 57 after R28) carry no B-case/c-class data → no collapse; m35z_P2nz r2 and e4_bothnz r11 are A leaves of ab_m2_p0-1-2-3, no sorry/c-class attached.
  Step 4: exact 6-dim witnesses W1 (r13/wit_u3) and T2b have u=(3,0,0,0), both B4, dim W=4, rank W|_B=3<4, dim E=0, dim f(W)=1, dim(W∩ker f)=3. Details: gct219/port-audit.md.
  Memory: Lean will not start under ulimit -v 4 GiB (thread creation fails); ran without ulimit -v. A total-RSS watchdog at 4 GiB killed Lean while loading (RssFile ≈ 6.4 GB of oleans, anon ≈ 0.2 GB); switched to a watchdog on RssAnon ≥ 4 GiB. Peak RssAnon ≈ 0.70 GB; peak VmRSS ≈ 7.1 GB (mostly file-backed).
  No commit/push/PR. Chart system not pushed.
- t458u step 3 checkpoint (2026-12-04 11:46 Europe/Amsterdam): resumed after interruption at ~11:43. Surviving in port/r0: derive*, cube*, family.py, family2.py, numsearch.py, rankfun*.
  Lost (not on disk): family3–6, sysA, reduceA, fam6 outputs, incl. the msolve-over-Q "[1]" result for the column-supported family (S={2,3,4}); that result was NOT independently verified, so it is not claimed.
  Findings so far: (i) rank-function enumeration (rankfun3/4) incl. all dO support bounds: 3-valued patterns (3,1,1) 158 and (2,2,1) 51 compatible abstract rank functions → combinatorics alone does not exclude 3-valued η.
  (ii) Exact identities: G_j(1+x) − G_k(1+x) = Σ_rows (x_row,k − x_row,j)·Φ_otherrows(B; complement of {j,k}) (cube3.py, all degrees).
  (iii) Scalar conditions in τ: s²: (cs0−cs1)τ + (pr − T² + T cs0)=0; s¹: (Q1−Q0)τ + (r3 − T Q0)=0; s⁰: (Gx1−Gx0)τ − T Gx0 = 0.
  (iv) Numerical probe (evidence only) calibrated: finds the dim-6 W1 witness (fresh rms 7e-11). Dim-7 runs for (3,1,1)/(2,2,1): best fresh rms ≈ 4.6, no point.
- t458u step 3 checkpoint (2026-12-04 ~12:15 Europe/Amsterdam): environment after interruption: port/venv gone -> recreated (sympy 1.14, numpy, scipy, python-flint 0.9).
  msolve binary failed (missing libflint.so.19); fixed with a shim dir port/r0/flshim (symlinks into python_flint.libs). msolve 0.11.0 works again.
  Rebuilt family6 (X supported on columns S={2,3,4}, one Schubert chart piv 2-3-4-7, eta=(0,0,1,e3,e4), row-0 section incl.): 26 unknowns, 130 gens.
  msolve over Q: GB = [1]  (reproduced the lost result). After exact linear elimination (8 vars) and stripping (e3-1),(e4-1) factors: still [1] over Q.
  NOT status V: msolve is a finder only; no cofactor certificate yet. Sparse modular Nullstellensatz search (cert_modp.py): no cert at D=4 (26-var), no cert at D=5 (18-var reduced);
  stripped system D=5 timed out at 700 s. Singular not installed (apt cannot locate).
- t458u step 3 checkpoint (2026-12-04 12:2x Europe/Amsterdam): column-supported family (X in the 3x3 block on columns S={2,3,4}):
  7 Schubert-chart orbit representatives under S3(rows) x S3(cols of S) (126 charts) built with python-flint (family6c.py): all 7 give GB=[1] over Q in msolve
  (peak RssAnon <= 150 MB). => No 7-dim level L whose X is supported on 3 columns, for any eta=(0,0,1,e3,e4). Finder-only (msolve), not V.
  Structural fact (exact sympy): if x is supported on columns {2,3,4}, the cubic parts of G_j(1+x) are (per3(x), per3(x), 0, 0, 0), j=0..4.
  Hence cubic G-vector in span(1,eta) and per3 not == 0 on X  =>  (1,1,0,0,0) in span(1,eta)  =>  eta constant on {0,1} and on {2,3,4}  =>  eta <= 2-valued.
  So a 3-valued eta with X supported on 3 columns forces per3 == 0 on X.
- t458u step 3 checkpoint (2026-12-04 12:3x): numerical dim-7 probes rerun, default chart, 8 restarts: (3,1,1) best fresh rms 4.66; (2,2,1) 4.68. No point (evidence only).
  4-dim subspaces of 3x3 with per == 0 exist (3 of 7 per-vanishing charts have large GB, not unit; the other 4 hit the 4 GiB watchdog and were killed, not rerun).
  General fact (exact sympy, all supports): cubic part C_j(x) = per(x on columns != j) satisfies, for x supported on a column set S,
  D_S - C_j = sum_r x_rj * Phi_{bc}(S \ {j}), D_S = derangement sum over S; if j notin S and |S| = 3: C_j = D_S; if j in S, |S| = 3: C_j = 0.
- t458u step 3 checkpoint (2026-12-04 12:36 Europe/Amsterdam): resumed after 2nd interruption (~12:33). gbmod_br.out: sympy groebner mod 32003 on the reduced branch e3=e4=1 of chart 0-1-2-3 (column-supported family): GB length 1, unit True (independent CAS from msolve; still finder-only, no cofactor certificate).
  An elim_lin.py loop from before the interruption is still running (chart 0-1-2-3); left alone for now.
- t458u step 3 checkpoint (2026-12-04 12:45 Europe/Amsterdam): exact checks added: cubic_indicator.py (sympy, elimination of a,b): 1_{S^c} in span(1,eta)  <=>  eta constant on S and on S^c, for every 3-set S
  (so <= 2 values). Scalar s-expansion under 3-column support (S={2,3,4}, section r0 = (-T-tau) e_0 + tau e_2): s^0 condition = -per3(x) * (tau + T) = 0, so per3 !!= 0 on X  =>  tau = -T.
  Column-supported family, 7 chart orbits: msolve over Q GB=[1] each (rechecked); branch e3=e4=1 of chart 0-1-2-3 also unit by sympy mod 32003. Finder-only.
- t458u step 3 checkpoint (2026-12-04 12:50 Europe/Amsterdam): wrote port-audit.md section "Residual (0)".
  Exact: cubic identity + indicator lemma => X supported on 3 columns and D_S !!= 0 on X => eta two-valued (sympy, cubic_support.py, cubic_indicator.py).
  Finder-only: column-supported family 7/7 chart orbits GB=[1] over Q (msolve); no certificate. (0) classification: undetermined. k = 6.
- t458u step 3 checkpoint (2026-12-04 12:39 Europe/Amsterdam): new dispatch: (1) Lean formalization of cubic-support lemma, (2) per3==0 case via quadratic parts / s2,s1 scalars, (3) cofactor certificate for column-supported unit ideal. Starting item 1.
- t458u step 3 checkpoint (2026-12-04 12:49 Europe/Amsterdam): ITEM 1 DONE (status V, with caveat). port/scratch_g3/CubicSupport.lean (sha256 11367ecd...) builds sorry-free (exit 0), no native_decide; #print axioms cubic_support_identity / indicator_mem_span / cubic_support_lemma = [propext, Classical.choice, Quot.sound]. Theorem cubic_support_lemma: X set of row-triples supported on 3-column S, cubic G-vector in span(1,eta) for all t in X, D_S !!= 0 on X => eta constant on S and on S^c. Caveat: standalone file, aH (line 8) and G3 (line 178) are verbatim copies of L_gct_215 (diffed identical), because building L_gct_215 exceeds the 4 GiB anon-RSS watchdog. Peak RssAnon 312 MB. Next: item 2.
- t458u/t459u checkpoint (2026-12-04 13:16 Europe/Amsterdam): CUBIC-SUPPORT LINE STOPPED at a clean point (redirect t459u).
  Item 1 (Lean cubic-support lemma): DONE, status V with caveat. port/scratch_g3/CubicSupport.lean rebuilt now: exit 0, no sorry, no native_decide; #print axioms cubic_support_identity / indicator_mem_span / cubic_support_lemma = [propext, Classical.choice, Quot.sound]. Caveat: standalone file; aH (L_gct_215 line 8) and G3 (line 178) are verbatim copies (diffed identical), since building L_gct_215 exceeds the 4 GiB anon-RSS watchdog.
  Item 2 (per3==0 within 3-column support): partial, exact sympy (port/r0/it2/).
    * Outside-different eta position eta=(0,1,e2,e3,e4): linear G-vector in span(1,eta) => all column sums cs_j = 0 (j in S). Then quadratic G-vector in span(1,eta) <=> the three block columns are pairwise h-orthogonal, h(p,q) = 2p0q0 + p0q1 + p1q0 + 2p1q1 (nondegenerate; isotropic lines u = omega v, u = omega^2 v).
      The variety V of such triples has dim 3 in the 6-dim cs=0 space (sympy GB leading-term dimension; msolve cross-check: 3 random hyperplanes + normalisation => [1], 2 random => nonempty; finder-only). Linear subspaces are irreducible => no 4-dim X. So the outside-different 3-column-support case is excluded at dim X = 4, WITHOUT using per3. Not V (no Lean).
    * Outside-equal eta=(0,0,1,e3,e4): linear => cs_j = eta_j cs_2; quadratic => (Psi(S\j)-Psi(S)) = eta_j (Psi(S\2)-Psi(S)). rho-eliminant of scalar s^2, s^1 (general row-0, sig = -T): E = b_Q (Psi - T^2) + cs_2 (2 per3 - T Psi), b_Q = Psi(S\2) - Psi(S). Not yet reduced modulo the vector conditions.
  Item 3 (cofactor certificate): not started.
- t459u redirect (13:02): aCr rank argument exhausted (r(S)=|S|+1 satisfies its hypotheses). New order: step 3 rank-function brute force per eta type; then monotone reduction d=4..6 search; (3,1,1) reuse; d* lemma per type.
- t459u step 3 checkpoint (2026-12-04 13:19 Europe/Amsterdam): STEP 3 (rank-function brute force per eta type), dim 7, dim W = 5. Script port/r0/step3/rank_eta.py; survivors in sols_<type>.pkl.
  Constraints imposed: r(empty)=0, monotone, r(S+j)<=r(S)+3, submodular (sU), r([5])=5, r(4-set)=5 (m, via gJ; every column hit by U in all >=3-valued types), fJ (r(4-set)>=4), dO for EVERY exact support of a nonzero w in U_eta, iY+vZ: r(A)+r(A^c) >= 6 for every 2-set A.
  Survivors (with iY+vZ): (3,1,1) 153 [158 without iY+vZ]; (2,2,1) 51; (2,1,1,1) 26; (1,1,1,1,1) 26.
  Minimal survivors (pointwise order): (3,1,1) 10, (2,2,1) 11, (2,1,1,1) 10, (1,1,1,1,1) 10.
  Family r_T, T a 3-set: r_T(S) = min(5, |S| + [S not subset of T]) (0 for empty). All 10 r_T are survivors in every type, and they are exactly the minimal survivors, except (2,2,1) which has one extra minimal: r({4})=0 (column 4 = the singleton eta value), r=2 on other singletons.
  Every survivor dominates (pointwise >=) some r_T, except that one (2,2,1) exceptional survivor.
  The capped countermodel min(5,|S|+1) is a survivor in every type (it is the join of all r_T).
  The example "r{x,y}=3 on every distinct-eta pair" is NOT shared: distinct-eta pairs have r in {2,3,4} for (3,1,1) and (2,2,1) (some pairs), and r in {2,3} for (2,1,1,1), (1,1,1,1,1).
  (3,1,1) reuse (B3): survivors realise (r{3,4}, r(B)) = (2,4) 16x, (3,3) 32x, (3,4) 105x. So r{3,4} = 3 with r(B) = 3 occurs; the 3-element supports {j,3,4} give only dO 2r <= 9, i.e. r <= 4, no improvement on r{3,4} <= 3. Combinatorially the weaker bound does not finish B3.

- Monotone-reduction checkpoint (2026-12-04 15:00 Europe/Amsterdam), t459u/t461u item 1 (d* per eta type). Scripts: port/r0/mono/.
  Setup: row i = 0 distinguished. U_eta = {row-0 vectors w : sum w = 0, eta.w = 0}, dim 3. L_d = U_eta + span(v_1..v_{d-3}), extras taken modulo U_eta; u_0 = 3 iff the bottom (rows 1..3) parts of the extras are independent.
  Column spaces: K_j := {matrices supported on column j, rows 1..3 only, with column sum 0}, dim 2. C_j := {supported on column j, column sum 0 over all 4 rows}, dim 3.
  EXACT (sympy over QQ(lambda), all 4 types, all 5 columns j):
   (a) d=4: L = U_eta + span(v), v in K_j nonzero, is level, dim 4, u_0 = 3.  [exact_d4c.py]  => 3-valued eta exists at d=4. Status E.
   (b) d=5: L = U_eta + K_j is level, dim 5, u_0 = 3.  [exact_col.py]  => 3-valued eta exists at d=5. Status E. (Positive controls for d=4 and d=5, as requested.)
   (c) d=6 column-type: U_eta + C_j is level iff (c0+c1+c2) = 0, i.e. only the bottom-only part; it gives dim 5, not 6, for all 4 types.  [exact_d6f.py]
       Calibration on 2-valued types [calib_w1.py]: for (4,1) (W1's eta = e_2), U + C_2 IS level (this is W1, dim 6); for other columns and for (3,2) it is not. The encoding accepts W1 where applicable.
   (d) d=6, three extras each supported on rows 1..3 of one of three distinct columns: unit ideal in all 8 charts per column triple, all 4 types [exact_d6e.py].
   (e) d=6, three extras with bottoms in K_{j1} + K_{j2} (two columns): unit ideal, all 10 column pairs, (3,1,1) [excl.py].
   (f) d=6 equal-rows ansatz (each bottom = 1_rows tensor w_m): unit ideal, (3,1,1) [ansatz2.py].
   (g) 5->6 extension of the column-type L5 = U_eta + K_{j*}: restrict w to the 8-dim space cut by the linear conditions; one Rabinowitsch y*(sum h_i bot_i)*etad - 1 covers "bottom of w outside K" and eta-genericity.
       Unit ideal for all 5 columns j*: (3,1,1), (2,2,1) [ext6i.py]; (2,1,1,1) columns 0,1,2 done, 3,4 running. So the column-type d=5 does NOT extend to d=6 (exact, QQ). This does NOT exclude d=6 spaces that contain no K_j.
  NUMERICS (evidence only, and partly invalid):
   - numsearch.py (d=4, coefficient extraction by Vandermonde on 5 nodes in c and 4 values of s): candidates for all 4 types, independent fresh-sample max|perm-120| ~ 1e-12. Consistent with exact (a), but the candidates are not column-type (their bottoms use several columns); not lifted to exact points.
   - numgen.py first version (ng5_a.out, ng6_a.out): sampled only ~30 random points, fewer than the number of monomials, so its "residual ~1e-13" is meaningless. Fresh-sample check: max|perm-120| = 6.9 (d=5) and 503.6 (d=6). INVALID, discarded.
   - numgen.py with unisolvent tensor grid, d=6 seeded by column d=5 (ng6_seed.out): best residual 0.56, no d=6 point found. Weak evidence only.
  msolve: the gauged general d=4 system (20 unknowns) and reduced fit systems were killed by memory (6 GB anon RSS) -> no msolve verdict on general d=4/d=6.
  Conclusion item 1 so far: for all 4 types, 3-valued eta exists at d = 3, 4, 5 (E). d=6 is open for all 4 types. Hence d* >= 6 for every type; d* = 6 iff no level L_6 exists.

- Checkpoint (2026-12-04 16:12 Europe/Amsterdam), t461u (a) 5->6 column-type extension, (b) general d=6 mod p, (c) overlap count. Scripts: port/r0/mono/, port/r0/overlap/. 4 GiB anon-RSS watchdog (memwatch.sh) enforced.
  (a) 5->6 extension of column-type L5 = U_eta + K_{j*}:
      (3,1,1), (2,2,1): unit ideal, all 5 columns [ext6i.py] (done earlier).
      (2,1,1,1): unit ideal, columns 3 and 4 [ext6i_2111b.out] -> all 5 columns done. Exact QQ Groebner (sympy), no cofactor certificate: E.
      (1,1,1,1,1): sympy QQ Groebner killed by 4 GiB watchdog at 15:52 (anon RSS 4.29 GB) [ext6i_11111b.mem]. Restricted-condition listing ext6h also slow (stopped to respect 2-job limit). flint rewrite ext6k.py running (j*=2), no output yet. OPEN.
  (b) General d=6, type (3,1,1): d6sys.py builds the gauged system: GL(3) gauge on extras (3x3 pivot minor of bottoms = I), exact linear conditions (sigma = al + be eta; row-0 part a_m on (ja,jb)), eta-genericity Rabinowitsch.
      32 unknowns, 80 generators, maxdeg 5 [d6_311_p1.ms]. S5 is finite and the permanent has no column-scaling symmetry fixing J, so no further continuous gauge was found; ~17 unknowns not reached.
      msolve -g 1 mod 32003: killed by 4 GiB watchdog at 16:04 (anon RSS 4.21 GB), no output. No M_p verdict.
      Structure: the 3 row-0 parameters a_m occur linearly; in the c-degree-2, s-degree-0 conditions their coefficient matrix is
        [[0,0,6be2],[0,6be2,6be1],[0,6be1,0],[6be2,0,6be0],[6be1,6be0,0],[6be0,0,0]].
      Chart be0 != 0 (rows c0^2, c0 c1, c0 c2; minor -216 be0^3): a eliminated -> 28 unknowns, 76 generators, but generators are huge (5 MB pickle). Not run.
      Bottom-cubic numerical point (botnum_(3,1,1).npy): bottoms independent (sv 4.16, 2.67, 1.37), middle bottom row = 0, residual 6.7e-15. Necessary condition only; evidence.
  (c) Overlaps (dim 7, dim W = 5), port/r0/overlap/sfamily.py, overlap.py, inter.py, inter3.py:
      S-family = 3-sets S with A = S^c a 2-set where r(A) <= 3 is forced by [C] equal-eta pair, [dL] (dim-7 m: r(4-set)=5), or [dO] 2-set U-support.
        (3,1,1): A in {01, 02, 12, 34} -> 4 sets;  S = {234, 134, 034, 012}.
        (2,2,1): A in {01, 04, 14, 23, 24, 34} -> 6 sets.
        (2,1,1,1), (1,1,1,1,1): all 10 pairs.
      Sum over family of dim X_S = sum (5 - r(A)), over step-3 survivors: (3,1,1) 8..11; (2,2,1) 12..16; (2,1,1,1) and (1,1,1,1,1) 20..23. All > dim W = 5, so overlaps are forced.
      Pairwise: X_S cap X_S' = W cap ker aK(A u A'). |A u A'| = 4: r = 5 forced -> intersection 0 (1-column S cap S').
        |A u A'| = 3: dim intersection in [1, 2] over survivors (2-column S cap S').
      CAVEAT: v in ker aK(A), |A| = 2 means the CENTRED columns aA on A vanish, i.e. the raw columns of A are equal (both = half row sum), not zero.
        Numerical check [twocol.py, twocol2.py]: raw cubic vector C_j of such v is NOT a multiple of 1_A; only the centred matrix has cubic vector = multiple of 1_A.
        The level condition is on the raw permanent, so "cubic lemma forces D_S = 0 on X_S" does not apply verbatim. Gap, status O.

- Checkpoint (2026-12-04 16:33 Europe/Amsterdam), t462 (1) centred/raw gap, (2) d=6 split. Scripts: port/r0/centred/, port/r0/mono/d6sys2.py.
  (1) x in W cap ker aK(A), A = {p,q}, S = A^c.  Exact (sympy): aA_{r,p} = aA_{r,q} = 0  <=>  raw x_{r,p} = x_{r,q} =: u_r AND sum_{k in S} x_{r,k} = 0 (each row) [centred_cond*.py].
      Corrected cubic identity (exact sympy, polynomial identity) [decomp.py]: write y = x|_S, R_k = per[u|u|y_k], T_k = per[u|y_{S\k}] (3x3 permanents), D_S = per(y_S):
        a in A:  G_a = D_S + sum_{k in S} T_k          (so G_p = G_q always)
        j in S:  G_j = sum_{k in S, k != j} R_k + 2 T_j ;  with S-row-sums 0, sum_k R_k = 0, so G_j = -R_j + 2 T_j.
      u = 0 recovers the old identity (G = D_S 1_A).
      Consequence: eta_p != eta_q and G in span(1,eta) => G constant (b = 0). eta_p = eta_q => G|_S - G_A in span(eta|_S - eta_p).
      Does NOT force D_S = 0 pointwise: ideal {G_j - G_A, j in S} + {z D_S - 1} on {equal A-columns, S-row-sums 0} is NOT unit (sympy QQ GB) [counter_exact.py]; numerical points with G = (-2,...,-2), D_S = 1 [counter.py, counter_exact2.py]. Status E (non-unit QQ GB) for "pointwise transfer fails".
      Subspace version (2-dim X_S, G constant for all x in X_S, D_S not identically 0) NOT decided (numerical job output lost). O.
  (2) d=6 (3,1,1) split: piece be0=be1=be2=0 (bottom column sums constant): 29 unknowns, 80 gens, maxdeg 4 [d6_311_be0.ms]; msolve -g 1 mod 32003 and 65521 running under 4 GiB watchdog.
      piece chart be0 != 0 (zb*be0 - 1): 33 unknowns, 81 gens [d6_311_chart0_p1.ms], not yet run.
      ext6k (1,1,1,1,1) j*=2 ended with empty output, no memwatch log; cause unknown (likely timeout 900 s). (1,1,1,1,1) 5->6 still open.

- Checkpoint (2026-12-04 16:44 Europe/Amsterdam), t462 (1) centred/raw gap: subspace version settled; (2) d=6 split runs.
  (1) EXACT rational counterexamples (sympy, port/r0/centred/counter_exact6.py, span2d_pt3.py), A = {3,4}, S = {0,1,2}:
      Point x1: rows (-2,-2,4,0,0), (-2,0,2,2,2), (-2,2,0,-4,-4).  aA on A = 0, S-row-sums 0, G = (32,32,32,32,32) constant, D_S = -16 != 0.
      Plane span(x1, x2), x2 rows (1,1,-2,0,0), (-1,0,1,1,1), (1,-1,0,2,2), rank 2, both in ker aK(A):
        G_j(s x1 + t x2) = 4 (2s - t)^2 (2s + t) for every j;  D_S(s x1 + t x2) = -2 (2s - t)^2 (2s + t).
      So on a 2-dim subspace of ker aK(A) the cubic G-vector is constant (hence in span(1, eta) for EVERY eta, including 3-valued) while D_S is not identically 0.
      Conclusion: no corrected cubic identity of the form "D_S + term in common column" forces eta two-valued or D = 0 on X_S. The overlap route needs either a lower-degree (quadratic) condition or the row-0 section.
      Corrected identity itself (exact, sympy): a in A: G_a = D_S + sum_{k in S} T_k; j in S: G_j = -R_j + 2 T_j (S-row-sums 0). Lean: statement only recorded in scratch_g3/CubicEqualColumns.lean (comment), not formalised.
  (2) d=6 (3,1,1): piece be0 = be1 = be2 = 0 (29 unknowns, 80 gens, maxdeg 4), msolve -g 1 mod 32003 and mod 65521: both killed by 4 GiB watchdog at 16:39 (anon RSS ~4.21 GB), no output. No M_p.
      piece be = 0 with lambda fixed to 2 (28 unknowns): msolve mod 32003 started ~16:43.

- Checkpoint (2026-12-04 18:50 Europe/Amsterdam), t462s2145: repair overlap route with quadratic parts + row-0 section on X_S. Scripts: port/r0/repair/.
  Jobs: at 18:16 no msolve/python compute job alive (lambda=2 msolve already gone, nothing to kill). d=6 msolve and item 3 paused.
  Setup/notation: A = {p,q}, S = A^c. Bottoms in ker aK(A): raw A-columns equal (= u), S-row-sums 0. Shifted S-columns z_k = y_k - u (k in S), u = -(sum_{k in S} z_k)/3.
  Closed forms (exact sympy, polynomial identities) [qtest.py, eqA_plane.py]:
    G_k^(1) - G_A^(1) = -6 sigma(z_k),   G_k^(2) - G_A^(2) = 4 e2(z_k),   k in S;  G_p = G_q (all degrees).
    Fourier coords z = m*1 + al*l1 + be*l2 (l1 = (1,om,om^2), l2 = (1,om^2,om)): sigma = 3m, e2 = 3(m^2 - al*be) [fourier.py].
    Cone C = {sigma = e2 = 0} = L1 u L2 (two lines).
  Step 1 (counterexample plane span(x1,x2), A = {3,4}): DIES for every non-constant eta [plane4.py]:
    Groebner basis in fully symbolic eta of the linear (d=1) G-vector conditions = [e0-e4, e1-e4, e2-e4, e3-e4] (eta constant); same for d=2.
    Killer: column-sum vectors sigma(x1) = (-6,0,6,-2,-2), sigma(x2) = (1,0,-1,3,3); rank[1, sigma(x1), sigma(x2)] = 3 [colsum.py].
    Linear G-vector = 6(T*1 - sigma), so linear G-vector in span(1,eta) for all x in plane <=> sigma(plane) subset span(1,eta). Rank 3 > 2.
    Candidate lemma (L1): if dim(span(1) + sigma(X)) >= 3 for a subspace X of bottoms, no eta satisfies the linear G-vector condition on X.
  Step 2, case eta_p != eta_q on A (A in S-family: (3,1,1): {3,4}; (2,2,1): {0,4},{1,4},{2,4},{3,4}; (2,1,1,1): 9 pairs; (1,1,1,1,1): all 10):
    Linear+quadratic vector conditions => sigma(z_k) = e2(z_k) = 0 for all x in X, k in S => each z_k(X) lies in ONE cone line => X is a "diagonal cone-line plane"
      z_k(s,t) = lam_k(s,t) l_{eps_k}.
    On diagonal planes [diag_scal.py, diag_types.py] (Rabinowitsch w * D_S-coeffs * eta-genericity - 1, exact GB over Q(om)):
      lin+quad vector only: D_S not==0 NONEMPTY (does not force D_S = 0);
      lin+quad + row-0 scalars (c^2,c^3,c^4, sum v = -T): EMPTY => D_S = 0  [eps (1,1,1) and (1,1,2)];
      all vector incl. cubic (no scalars): EMPTY => D_S = 0.
    => On the eta-differs-on-A part of the S-family, linear + quadratic G-conditions + row-0 section scalars force D_S = 0 on a 2-dim X_S (E, exact sympy GB, diagonal reduction by the cone argument).
  Step 2, case eta_p = eta_q on A (S-family: (3,1,1): {0,1},{0,2},{1,2}; (2,2,1): {0,1},{2,3}; (2,1,1,1): {0,1}; (1,1,1,1,1): none):
    Only the S-column k0 with eta_{k0} = eta_A is forced onto the cone (sigma(z_{k0}) = e2(z_{k0}) = 0). Other S-columns free.
    Diagonal sub-case (all z_k on cone lines), type (3,1,1) A={0,1}: vector(all deg) + scalars + eta 3-valued AND D_S not==0: EMPTY [eqA_scal.py].
    General (Fourier) case, chart lam = s, beta_L = t: numerical finder with Rabinowitsch penalties [eqA_num2.py]:
      lin+quad only: residual 3e-11 with |D_S| ~ 13, |l4(l4-1)| ~ 0.8  => lin+quad alone likely do NOT force D_S = 0 (numerical evidence only).
      lin+quad+cubic: best residual 2.5e-5, inconclusive.
    Exact GB (Rabinowitsch) for the general equal-A case: timed out at 240-400 s (eqA_general3/4, eqA_row4, eqA_four, eqA_four5). OPEN.
  Lean target (equal-columns version, case eta differs on A), not formalised:
    Let A = {p,q}, S = A^c, X a 2-dim space of 3x5 bottoms with x_{r,p} = x_{r,q} = u_r and sum_{k in S} x_{r,k} = 0.
    Assume eta_p != eta_q, and (G_j^(d)(x))_j in span(1, eta) for d = 1, 2 and all x in X, and the row-0 scalar conditions
    (c^2, c^3, c^4) hold for a top-row section v with sum v = -T.  Then D_S = per(x|_S) vanishes identically on X.
    Proof skeleton: differences G_k^(1) - G_A^(1) = -6 sigma(z_k), G_k^(2) - G_A^(2) = 4 e2(z_k); eta_p != eta_q + G_p = G_q => G constant across columns
      => sigma(z_k) = e2(z_k) = 0 => z_k(X) in one cone line => diagonal cone-line normal form; then exact GB (Rabinowitsch) on the diagonal normal form.
  Ledger (t462s2145):
    | row | status |
    | 3-column cubic-support lemma (Lean, scratch_g3/CubicSupport.lean) | V (standalone caveat) [off the critical path, 04:52 CET] |
    | d* per type: 3-valued eta exists at d = 4, 5 (all 4 types) | E |
    | d* per type: d = 6 | O (all types; (1,1,1,1,1) 5->6 also O) |
    | overlap count sum dim X_S > 5 | E |
    | corrected equal-columns cubic identity | E (Lean statement recorded, not formalised) |
    | counterexample plane: cubic G constant, D_S not==0 | E [off the critical path, 04:52 CET] |
    | step 1: plane dies under linear G-vector condition for every non-constant eta | E |
    | eta differs on A: lin+quad+row-0 scalars => D_S = 0 on 2-dim X_S (diagonal cone-line reduction) | E [off the critical path, 04:52 CET] |
    | eta equal on A: diagonal cone-line sub-case => D_S = 0 | E [off the critical path, 04:52 CET] |
    | eta equal on A: general 2-plane | O |
    | item 3 perm-pencil normal forms | paused [off the critical path, 04:52 CET] |

- Checkpoint (2026-12-04 19:42 Europe/Amsterdam), continuation of 18:50 brief (interrupted ~19:40). Scripts: port/r0/repair2/.
  (2) Cone-line reduction, Lean: port/scratch_g3/ConeLine.lean (127 lines, sha256 55eefdbc...; file mtime 19:05:34).
      Rebuilt 19:41 with `lake env lean` (pequalnp-proofs/lean): exit 0, no errors, no sorry (only deprecation warnings).
      #print axioms: submodule_le_of_le_sup_of_not_le, linear_image_subset_union_lines, mem_cone_lines, cone_line_reduction
        all depend on [propext, Classical.choice, Quot.sound].
      Caveat: standalone scratch file; the link "G-vector differences => sigma = e2 = 0" (G_k^(1)-G_A^(1) = -6 sigma(z_k),
        G_k^(2)-G_A^(2) = 4 e2(z_k)) is an exact sympy identity, not formalised.
  (1) eta equal on A, general 2-plane, (3,1,1) A={0,1}, S={2,3,4}, eta=(0,0,0,1,l4). Fourier coords, gauge:
      z_2 on cone line L1 (conj. symmetry), alpha_2 = lam in {s, 0} by GL2; m_3 in {t, kappa*s} (lam=s) or {s, 0} (lam=0).
      4 gauge cases: st = (lam=s, m3=t), scs = (lam=s, m3=kappa*s), 0s = (lam=0, m3=s), 00 = (lam=0, m3=0).
      Rabinowitsch bug found and fixed: earlier ms_qc_*/ms0_qc_* used one w for every D_S coefficient (too strong) -> unreliable.
      Method now: msolve -S saturation  I_qcs : (d_i * l4 (l4-1))^oo  per D_S coefficient d_i (no aux u_i), mod p = 1073741827.
      = [1] means d_i vanishes on the solution set of quad+cubic vector + row-0 scalars (c^2,c^3,c^4, free rho) away from l4 in {0,1}.
      Results mod p (qcs = quad+cubic vector + scalars + rho):
        st : d_0,d_1,d_2,d_3 -> [1] [1] [1] [1]
        scs: d_1,d_2,d_3 -> [1]; d_0: msolve -S segfault twice (no result)
        0s : d_1 -> [1]; d_0 -> NOT unit (587 GB elements); d_2, d_3 not run
        00 : d_0 -> NOT unit (113 GB elements); d_1,d_2,d_3 not run
      Degeneracy check (is the non-unit locus inside "bottom image dim <= 1", i.e. all 2x2 minors of (s-part,t-part) vanish?):
        00, d_0: all 6 minors have square in J (mod p)  => locus degenerate.
        0s, d_0: all products of pairs among {al3_t, be3_t, al4_t, be4_t, rho_t} are in GB => t-part of bottom = 0 => degenerate
                 (red_min2.py minor reduction running).
      QQ (char 0) corrected Rabinowitsch with u_i: msq_qc_s_t = [1] (qc only, no scalars); msq_qc_s_cs killed by 4 GiB watchdog (4.5 GB).
  Update 20:09 Europe/Amsterdam (same continuation):
  Per-coefficient Rabinowitsch  w*d_i*l4(l4-1) - 1  over QQ (char 0), conditions = quad+cubic G-vector + row-0 scalars c^2,c^3,c^4 + free rho:
    chart (lam=s, m3=t)    : d_0,d_1,d_2,d_3 = [1],[1],[1],[1]   (QQ)   -> D_S = 0 on this chart
    chart (lam=s, m3=kap*s): d_1,d_2,d_3 = [1],[1],[1] (QQ); d_0 NOT unit (1631 leading monomials; leading ideal contains al3_t, be3_t, al4_t, be4_t, rho_t)
    chart (lam=0, m3=s)    : d_1,d_2,d_3 = [1],[1],[1] (QQ); d_0 NOT unit (905 leading monomials; contains squares of t-coefficients)
    chart (lam=0, m3=0)    : d_0 NOT unit (135), d_3 NOT unit (137) (QQ)
    d_0 = s^3-coefficient of D_S; d_3 = t^3-coefficient.
  Degeneracy (bottom image dim <= 1  <=>  all 2x2 minors of (s-part, t-part) of Fourier parameters vanish):
    (lam=0,m3=0), QQ, d_0 and d_3: every minor has a power (1 or 2) in the Rabinowitsch GB  [red_min3.py, sympy reduction vs msolve QQ GB]
    (lam=0,m3=0), mod p, all d_i: saturated GBs identical, minor squares in J (mod p)
    (lam=s,m3=kap*s), mod p, d_0: reduced GB contains al3_t, be3_t, al4_t, be4_t, rho_t themselves => t-part = 0 => degenerate (mod p only)
    (lam=0,m3=s), mod p, d_0: all products of pairs of t-coefficients are in the saturated GB => degenerate (mod p)
    QQ versions for scs d_0 and 0s d_0: reduced GB / elimination over QQ failed (timeout 280 s or 4 GiB watchdog); bounded-degree
      Macaulay membership (mac_member.py, flint) found no relation in degree <= 5. OPEN over QQ.
  Saturation caveat: "satS_scs_all" (saturate by product of all d_i) is NOT a valid test for "some d_i != 0"; only per-coefficient branches count.
  Not started: (3,1,1) A={0,2},{1,2}; (2,2,1) {01,23}; (2,1,1,1) {01}.

- Checkpoint (2026-12-04 20:32 Europe/Amsterdam), continuation of 20:10 brief. Scripts: port/r0/repair2/.
  (a) Q degeneracy checks, chart (lam=s, m3=kap*s) d_0 and chart (lam=0, m3=s) d_0  [minor_rab.py]:
      Rabinowitsch w2*M - 1 for ONE 2x2 minor M of the (s-part, t-part) matrix of the Fourier parameters, added to the
      branch system (I_qcs + w*d_0*l4(l4-1) - 1), over QQ, msolve -g 1.
      The 4 minors involving the gauged column (al2 = s for scs; m3 = s for 0s) are exactly al3_t, be3_t, al4_t, be4_t.
      Results QQ: scs d_0: minors 0..3 = [1],[1],[1],[1];  0s d_0: minors 0..3 = [1],[1],[1],[1].
      All other minors (18 for scs, 14 for 0s) lie in the ideal (al3_t, be3_t, al4_t, be4_t) (exact substitution check).
      => both non-unit d_0 loci are contained in the degenerate locus (bottom image dim <= 1).  E (msolve QQ, no certificate).
      Combined with the earlier per-coefficient QQ results: for (3,1,1) A={0,1} every genuine 2-plane satisfying
      quad+cubic vector + row-0 scalars (free rho) has D_S = 0.  E.
  (b) Gauge z_2 -> L1 by conjugation [conj_check.py]: ungauged Fourier system, eta=(0,0,0,1,l4), A={0,1}.
      The involution alpha_k <-> beta_k (l1 <-> l2) maps the generator set of each of: linear vector; lin+quad vector;
      all vector incl. cubic; all vector + scalars; and D_S coefficients, to itself up to scalar (0 exceptions).
      Coefficients of all conditions are rational (no sqrt(3)i).  Exact sympy check (generator-set equality), E.
      Hence WLOG z_2 lies on L1: if z_2 is on L2, apply the involution.
  (c) Symmetry between (3,1,1) equal-A pairs [equivA.py]: column permutation of {0,1,2} (all eta = 0):
      A={0,1} -> A={0,2} (swap cols 1,2) and A={0,1} -> A={1,2} (swap cols 0,2): ungauged condition sets (33 each)
      and D_S coefficient sets (4 each) identical after relabelling S-columns.  Exact sympy, E.
      => results for A={0,1} transfer to {0,2} and {1,2}.
      (2,2,1) A={0,1} vs A={2,3} [equiv221.py]: generator sets NOT equal under (0 2)(1 3) with rho -> -rho and/or l4 -> 1-l4.
      Ideal-level comparison timed out (280 s). Not equivalent by these symmetries; treat separately.  O.
      (2,2,1) and (2,1,1,1): quadratic vector conditions [gaugeA.py] show no S-column forced onto the cone
      (no k in S with eta_k = eta_A), so the cone-line gauge of (3,1,1) does not apply.  O.
  Update 20:34: chart (lam=0, m3=0), QQ per-coefficient branches d_1 (134 LM) and d_2 (136 LM): not unit; reduced GBs computed;
    all 6 minors have a power (1 or 2) in the GB [red_min3.py] => degenerate over QQ, as for d_0, d_3.  E (sympy vs msolve QQ GB).
    => (3,1,1) equal-A general 2-plane: all 4 gauge charts and all 4 D_S coefficients closed over QQ (either [1] or degenerate).

- Ledger update (2026-12-04 20:35 Europe/Amsterdam): table below replaces the 18:50 ledger.
  Ledger (updated 2026-12-04 20:35 Europe/Amsterdam; supersedes the 18:50 table):
    | row | status |
    | 3-column cubic-support lemma (Lean, scratch_g3/CubicSupport.lean) | V (standalone caveat) [off the critical path, 04:52 CET] |
    | cone-line reduction: linear image into L1 ∪ L2 lies in one line; sigma = e2 = 0 => cone line (Lean, scratch_g3/ConeLine.lean) | V (standalone; link G-differences => sigma = e2 = 0 is sympy only) [off the critical path, 04:52 CET] |
    | d* per type: 3-valued eta exists at d = 4, 5 (all 4 types) | E |
    | d* per type: d = 6 | O (all types; (1,1,1,1,1) 5->6 also O) |
    | overlap count sum dim X_S > 5 | E |
    | corrected equal-columns cubic identity | E (Lean statement recorded, not formalised) |
    | counterexample plane: cubic G constant, D_S not==0 | E [off the critical path, 04:52 CET] |
    | step 1: plane dies under linear G-vector condition for every non-constant eta | E |
    | eta differs on A: lin+quad+row-0 scalars => D_S = 0 on 2-dim X_S (diagonal cone-line reduction) | E [off the critical path, 04:52 CET] |
    | eta equal on A: diagonal cone-line sub-case => D_S = 0 | E [off the critical path, 04:52 CET] |
    | gauge z_2 -> L1 via alpha <-> beta (conjugation) swap, (3,1,1) A={0,1} | E (exact sympy, generator sets) |
    | eta equal on A: general 2-plane, (3,1,1) A={0,1}: quad+cubic vector + row-0 scalars + free rho => D_S = 0 | E (msolve QQ per D_S coefficient; leftover loci degenerate over QQ) [off the critical path, 04:52 CET] |
    | eta equal on A: general 2-plane, (3,1,1) {0,2}, {1,2} | E (exact equivalence to A={0,1} by permutation of columns 0,1,2) |
    | eta equal on A: general 2-plane, (2,2,1) {01}, {23} | O |
    | eta equal on A: general 2-plane, (2,1,1,1) {01} | O |
    | item 3 perm-pencil normal forms | paused [off the critical path, 04:52 CET] |

- Checkpoint (2026-12-04 20:47 Europe/Amsterdam), continuation of 20:33 brief: equal-A general plane for (2,2,1) {01}, {23}, (2,1,1,1) {01}.
  Ledger updated 20:35 in notes.md and port-audit.md (new table supersedes 18:50).
  Linear vector (exact, linA.py): delta_k^(1) = -18 m_k for all k in S.  Vector condition (delta_k) ∝ (eta_k - eta_A):
    => m_k = (eta_k - eta_A) * mu,  mu a single linear form on the plane (k0 = first S-column).
    (2,2,1) A={0,1}: m2 = m3 = mu, m4 = l4 mu.   (2,1,1,1) A={0,1}: m2 = mu, m3 = l3 mu, m4 = l4 mu.
  Quadratic vector (exact, qstruct.py): delta_k^(2) = 12 (m_k^2 - al_k be_k) =: 12 Q_k.  Condition (Q_k) ∝ (eta_k - eta_A):
    (2,2,1): Q2 = Q3,  Q4 = l4 Q2.  With m: al2 be2 = al3 be3 (as quadratic forms),  al4 be4 = l4 al2 be2 + l4 (l4 - 1) mu^2.
    (2,1,1,1): Q3 = l3 Q2, Q4 = l4 Q2.
    No S-column is forced onto the cone (no k with eta_k = eta_A).
  Gauge: GL2 on plane: mu in {s, 0}.  (2,2,1): S-columns 2,3 both have eta = 1 (swap allowed); alpha <-> beta swap allowed.
  Systems [branchesA.py]: (2,2,1) A={0,1}, mu = s: 34 generators, 16 vars (quad+cubic vector + scalars + rho + Rabinowitsch per d_i).
    msolve QQ on d_0: running, anon RSS ~3.2 GB (of 4 GiB). A second job (d_1) was stopped because both together exceeded ~6 GB.
    Initial input parse error (float "12.0") fixed by rationalising coefficients.

- Checkpoint (2026-12-04 21:17 Europe/Amsterdam): equal-A pair work STOPPED at redirect t464u; no compute jobs were running (nothing to kill).
  BUG FOUND in equal-A (2,2,1)/(2,1,1,1) inputs: systemA.py line 46 `r = sp.cancel((eta[k]-etaA)/(eta[k0]-etaA))` divided Python ints
    (ETAS entries are Python ints), giving Float('1.0') and 1e-17 phantom terms; the mstr nsimplify(rational=True) then produced
    16-digit bogus rationals. Affected: every (2,2,1) and (2,1,1,1) system built via systemA.raw_conditions (caches cache_221_01_*.pkl,
    c221_*, bA_*, branchesA inputs), and the P1a d_0 "candidate point" puzzle (Rabinowitsch generator inconsistent with D_S).
    => all earlier (2,2,1) {01}/{23} and (2,1,1,1) {01} branch results (incl. Z1/Z2 d_i = [1], Z per-minor [1], P1a not-unit) are INVALID.
    Fixed 21:09 by wrapping in sp.sympify; fresh rebuild gives 0 Float polynomials for all six equal-A pairs. Old caches moved to
    repair2/float_contaminated_cache/. Regenerated exact inputs ex_s_{Z1,Z2}_{0..3}.ms, ex_s_P1a_0.ms (no big integers), not run.
    (3,1,1) inputs (brQ_*, mrQ_*, branches_rab.py, system.py) do not import systemA and have no big integers: unaffected.
  Affine symmetry check (exact sympy): eta -> 1-eta composed with (0 2)(1 3) sends (2,2,1) eta=(0,0,1,1,l4) to (0,0,1,1,1-l4) and A={0,1} to {2,3}.
    (2,1,1,1) eta=(0,0,1,l3,l4): the only affine map of the value line sending the eta tuple to itself (generic l3,l4) is the identity.
  Positive control (t464u step 2), port/r0/posctl/posctl5.py, posctl5b.py, exact sympy:
    d=5 column-type L5 = U_eta + K_{j*}, all 4 types, all 5 columns j*: perm(1+t) - 120 == 0 (level), bottom W = K_{j*} dim 2.
    Every forced X_S = W cap ker aK(A) (A = S^c in the forced family) has dim 0.
    D_S == 0 on W for every 3-set S; cubic G-vector on W == 0.
    Centred shape (aA = x - rowsum/2): all 5 centred columns nonzero (centred = (x_{j*}/2)(2 e_{j*} - 1)).
    So these d=5 controls are consistent with "3-valued eta => D_S == 0 on forced X_S" (they have D_S == 0), but give no test of
    systems that would exclude 3-valued eta outright; perm-pencil normal forms not classified yet (paused).
    Caveat: the user's "(dim W=3 at d=5)" does not match dim(bottom of L5) = 2; reported as bottom dim 2.

- Ledger rewrite (2026-12-04 21:17 Europe/Amsterdam, t464u):
  Ledger (residual (0) overlap route; rewritten 2026-12-04 21:17 Europe/Amsterdam per t464u; supersedes the 20:35 and 18:50 tables):
  Reading: the Rabinowitsch branches assumed D_S not==0 AND eta 3-valued. A unit ideal there proves only the implication
    "3-valued eta => D_S == 0 on the forced X_S" (equal-columns analogue of CubicSupport's contrapositive). These rows are NOT closures of (0).
  Status key: V = Lean-checked; E = exact sympy over Q; T = msolve QQ / multimodular, uncertified; M_p = unit mod p; O = open.
    | row | status |
    | 3-column cubic-support lemma (Lean, scratch_g3/CubicSupport.lean): X supported on a 3-column set S, cubic G-vector in span(1,eta), D_S not==0 => eta constant on S and on S^c | V. Used in (0) for 3-column-supported X (contrapositive: 3-valued eta => D_S == 0 there). Standalone, not linked to L_gct_215 [off the critical path, 04:52 CET] |
    | cone-line reduction (Lean, scratch_g3/ConeLine.lean): linear image into L1 u L2 lies in one line; sigma = e2 = 0 => cone line | V. Used in overlap-route step 2 (eta differs on A; diagonal equal-A sub-case) to reduce to diagonal cone-line planes. Link "G_k^(d) - G_A^(d) => sigma = e2 = 0" is exact sympy only [off the critical path, 04:52 CET] |
    | d* per type: 3-valued eta exists at d = 4, 5 (all 4 types; column-type U_eta + K_j) | E |
    | d* per type: d = 6 | O (all types; (1,1,1,1,1) 5->6 also O) |
    | positive control (d=5 column-type U_eta + K_j, all types, all j*): every forced X_S = 0; D_S == 0 on W for every 3-set S; W = K_j* (column-supported, column sum 0 over rows 1..3) | E (exact sympy, posctl/) [off the critical path, 04:52 CET] |
    | overlaps: a vector in X_S cap X_S' = W cap ker aK(S^c u S'^c) is centred-zero (aA = x - rowsum/2) on the |S^c u S'^c| columns S^c u S'^c. If that is 4: gJ (r(4-set) = 5 = dim W) kills it (intersection 0); fJ (r(4-set) >= 4) allows dim <= 1, does not kill it. If 3: dim intersection 1..2 over step-3 survivors | E (dimension count over step-3 survivors; killing uses gJ) |
    | corrected equal-columns cubic identity | E (Lean statement recorded, not formalised) |
    | counterexample plane: cubic G constant, D_S not==0 | E [off the critical path, 04:52 CET] |
    | step 1: counterexample plane dies under linear G-vector condition for every non-constant eta | E |
    | eta differs on A: lin+quad+row-0 scalars => [3-valued eta => D_S == 0 on 2-dim X_S] (diagonal cone-line reduction). Implication, not a closure | E (exact sympy GB over Q(om)) [off the critical path, 04:52 CET] |
    | eta equal on A: diagonal cone-line sub-case => [3-valued eta => D_S == 0]. Implication, not a closure | E [off the critical path, 04:52 CET] |
    | gauge z_2 -> L1 via alpha <-> beta (conjugation) swap, (3,1,1) A={0,1} | E (exact sympy, generator sets) |
    | eta equal on A: general 2-plane, (3,1,1) A={0,1}: quad+cubic vector + row-0 scalars + free rho => [3-valued eta => D_S == 0]. Implication, not a closure | T (msolve QQ per D_S coefficient; leftover loci degenerate, per-minor Rabinowitsch msolve QQ) [off the critical path, 04:52 CET] |
    | eta equal on A: general 2-plane, (3,1,1) {0,2}, {1,2}: same implication, by exact permutation equivalence to A={0,1} | T (equivalence E; transferred unit results msolve QQ) |
    | eta equal on A: general 2-plane, (2,2,1) {01} @ lambda  ==  {23} @ (1 - lambda) via eta -> 1-eta and (0,1)<->(2,3) | O (stopped at redirect; float-coefficient bug in systemA linear substitution found 21:09 and fixed; earlier (2,2,1) branch results invalid until rerun) |
    | eta equal on A: general 2-plane, (2,1,1,1) {01} | O |
    | 3-valued eta AND D_S == 0 on every forced X_S  =>  False | O [superseded by the DECISIVE row below, 04:52 CET] |
    | step 3(a) d=5 classification, (3,1,1): NOT every L5 is column-type; two exact non-column-type families with bottoms on a 2-column set (family 1: one line of K_p + one line of K_q; family 2: bottom space contains no single-column matrix); family 3 (exact, 22:35): extra1 in K_1, extra0 bottom spread over all 5 columns, a0 = 2, a1 = 0 forced; bottom space contains exactly one column line (K_1) | E for the three families (exact sympy, each checked on all 41 original conditions); classification of the mixed case (extra1 in K_1) incomplete; full classification O |
    | heredity: L6 = U_eta + span(v0,v1,v2) level => every U_eta + (any 2-dim subspace of span(v0,v1,v2)) level, with row-0 slice inside that of L6 | E (trivial: the conditions are coefficients of one polynomial identity in (s,c); restricting c to a linear subspace keeps it identically 0) |
    | step 3(b) 5->6, (3,1,1), families 1, 2, 3 and column-type U_eta + K_j with free row-0 parts a0, a1 (all j): first-order extension space mod L5 has dim 2 (fam 1, 2, column-type) / 1 (fam 3); one direction is the row-0 vector e_0 - e_3 (fam 1, 2, column-type: passes every order, but then the row-0 slice of L6 is the whole sum-zero hyperplane, so eta is not 3-valued); on the other direction x1 the coefficient of e^2 at s = c = 0 is const * x1^2 * (nonzero factor) => x1 = 0 (fam 3: -720 x0^2 (l4+1)^2, l4 != -1). So no 3-valued L6 contains a generic member of these families | E for generic parameters (exact sympy, ext6fam/); rank-drop loci: fam 3 none for l4 != -1 (E), fam 1, 2 no codim-1 locus (gcd of two compressed minors is constant), codim >= 2 points O; column-type a0 = a1 = 0 covered by ext6i (E), other rank-drop loci O |
    | P^2 principle, (3,1,1): a 3-valued L6 has bottom B6 (dim 3) with dim(B6 cap K_j) <= 1 for all j (else it contains a column-type L5, excluded above), so a generic 2-plane of B6 contains no column line; one-column-line (mixed) sub-L5s occur only on the pencils of planes through the <= 5 lines B6 cap K_j, two-column-line (fam 1 type) planes only finitely often. Hence the mixed branches are irrelevant for the generic plane; the generic sub-L5 must be a no-column-line L5 that is not generic family 2, i.e. it must lie in the unclassified part of the no-column-line stratum, in a family of dim >= 2 with bottoms inside one 3-space | E (linear algebra + the extension rows above); the no-column-line classification is O |
    | R0 := aZ L6 0 = U_eta (u = 3), i.e. the INTERSECTION L6 cap {t vanishing outside row 0} is exactly U_eta (not the projection pi_0(L6), which may be 3- or 4-dim via row-0 sections r_0(x)); equivalently L6 = U_eta (+) graph(X), dim X = 3, every nonzero graph element has nonzero x-part. Monotone reduction keeps it (aZ L7 0 <= L6 <= L7 => u = 3, same eta). "row-0 slice" in every row of this ledger means this intersection. Every d=6 row below is conditional on R0 | accepted by the user 01:37. Audit 01:38: every R0-conditional row already used the intersection meaning (ext6fam: e_0 - e_3 puts a row-0-only vector in L6, u = 4, excluded; heredity: intersections shrink under subspaces; Z: bottoms independent <=> intersection = U_eta; a0, a1 are graph sections r_0, allowed). No row changed in substance |
    | (c) column-type U_eta + K_j, a0, a1 free, (3,1,1), all j: rank-drop locus of the first-order matrix | under R0: no codim-1 locus (gcd of two random compressed 13-minors is a nonzero constant for every j) E; codim >= 2 points O; families 1, 2 codim >= 2 points O (not listed) |
    | sharpened P^2 principle, (3,1,1): Z := bottom 2-planes (Gr(2,12)) of level L5 with row-0 slice U_eta, all l4 not in {0,1}. A 3-valued L6 puts Gr(2,B6) = P^2 inside Z, so dim Z <= 1 => no 3-valued L6, and none at d = 7. Known pieces of Z (fam 1, 2, 3 curves, column-type points) have dim <= 1 | under R0: implication E (heredity + linear algebra); dim Z <= 1 O: msolve chart + 2-slice tests (random dense chart; standard charts (0,5), (0,1); U-conditions only, l4 = 7) all killed by the 4 GiB watchdog or timed out, no result (last run, chart (0,5) with coordinate slices x0_3, x1_7: timeout 600 s at 23:39); bounded pass 23:40-23:53 (two rows below) did not settle it |
    | (a) classification of no-column-line L5 families of bottom-dim >= 2 (other than generic family 2) | under R0: O (not reached; replaced by the dim Z test above, which is unfinished) |
    | (b) extension test on new families | under R0: not applicable yet (no new family found) |
    | dim Z <= 1, (3,1,1), bounded pass (1): exact elimination of the jointly-linear variables of the U-conditions. Every variable has degree <= 1 in every U-condition; the maximum jointly-linear sets have size 4 (six of them: {v0_1j, v0_2j, v1_1j, v1_2j}, j = 0..4, and {al0, al1, be0, be1}). Chart al0 = 1, be0 = 0, al1 = 0, be1 = 1, Cramer elimination of the column-2 set over Q(l4): det = 48 * (quadric in v0) * (quadric in v1, l4); reduced system 17 generators in 16 vars + l4, degrees 6-8, up to 82626 terms (larger than the unreduced chart system: 21 generators, 20 vars, degree <= 3, <= 189 terms) | under R0: elimination E (zlin/elim.py); msolve 2-slice test at l4 = 7 (+ y*det - 1) killed by the 4 GiB watchdog at 23:44:21; l4 free not run; dim Z <= 1 stays O. Stopped per brief |
    | dim Z, (3,1,1), bounded pass (2): Zariski tangent spaces at known points, l4 in {7, -3/2, 2}. Z_U (21 U-conditions only, planes): fam 1 (k=3) 8, fam 2 (h=5) 6, fam 3 6, column-type K_j (all j) 11. All 33 conditions, frame + (a0, a1), minus GL2: fam 1 5, fam 2 5, fam 3 3 (4 at l4 = 2), column-type 8. Projection of that tangent space to the frame coordinates, minus 4 (l4 = 7): fam 1, 2, 3: 3; column-type: 6 | under R0: E (exact sympy ranks, zlin/tang.py, tang2.py). NO local bound <= 1 at any known point: the tangent dimensions are >= 3, so this test cannot rule out a component of dim >= 2 through these points. It is not evidence that such a component exists either (the points may be singular) |
    | step 4 perm-pencil normal forms, setup (definition confirmed by the user 01:41): for a forced X_S (A = S^c, raw A-columns equal, S-row-sums 0), D_S depends only on y = x|_S in Y = {3x3, row sums 0} (dim 6). A perm-pencil is a 2-dim subspace of Y with per == 0, i.e. all 4 cubic coefficients in w vanish (4 equations on the 12 entries of (L0, L1, L2), L_r: C^2 -> {sum = 0} in C^3), modulo row permutations, row scalings, GL2 on w, column permutations of S. Caveats (user 01:41): (1) injectivity: the pencil is the image of X_S under v -> y_S; if a nonzero v in X_S has y_S = 0 then v = h (x) 1_A and the image has dim <= 1: separate branch, only image dim 2 is a genuine pencil; (2) the quadratic G/q conditions, the h-part and the row-0 scalars are NOT invariant under row scalings or eta-breaking column permutations: impose them on normal forms only with the group element carried as unknowns, or classify under the subgroup (row permutations, GL2 on w, eta-class-preserving column permutations of S); (3) close D1 with c0 Fourier and the case-G kernel jumps exactly | definition [off the critical path, 04:52 CET] |
    | per on Y is the full polarisation of the binary cubic phi(a,b) = -6ab(a+b): per(y) = -2(a0a1b2 + a0a2b1 + a1a2b0 + a0b1b2 + a1b0b2 + a2b0b1) | E (sympy identity, pencil/per3.py) |
    | perm-pencils, case G (all L_r invertible), normalise L0 = I: the conditions are bilinear in (L1, L2), M(L1) vec(L2) = 0, det M(L1) = -16 det(L1) Q(L1), Q = Lam_om(L1) * Lam_omb(L1) (conjugate linear forms over Q(sqrt(-3)); Q = p0^2 + p1^2 + p2^2 + p3^2 - p0p1 + p0p2 + p0p3 - 2p1p2 + p1p3 - p2p3). So case G <=> Lam_eps(L1) = 0 for eps = om or omb, with L2 spanning ker M(L1) (dim 1 at a generic point of that hyperplane; checked per == 0 on the resulting pencil; jump points: see degenerate row). Moduli: 2 parameters over C; over Q only Lam_om = Lam_omb = 0 (1 parameter) | E (exact sympy over Q(sqrt(-3)), pencil/pencilG.py, pencilG2.py); kernel jumps closed (see next row) [off the critical path, 04:52 CET] |
    | perm-pencils, degenerate cases (some L_r of rank <= 1), L_r = c_r l_r^T for rank 1. Z: some L_r = 0 (zero-row pattern, any other rows). D1: L0 = c0 l0^T, L1, L2 invertible, normalise L1 = I: per = l0(w) B_c0(w, L2 w) with B_c0 = Phi(c0, ., .), det B_c0 = -4(c00^2 + c00 c01 + c01^2); B_c0 nondegenerate (c0 not on a Fourier line (1, om), (1, omb)) => L2 unique up to scale, L2 = det(B) B^-1 J = [[-2(c00+c01), -2c00], [2c01, 2(c00+c01)]] (per == 0 checked). D2: L0, L1 rank 1, L2 invertible => Phi(c0, c1, .) = 0, which forces c1 = 0 unless c0 is on a Fourier line; then c1 is on a unique line (over Q(sqrt(-3))). D3: all rank 1 => l0 l1 l2 Phi(c0, c1, c2) == 0 => Phi(c0, c1, c2) = 0 (contains the zero-column pattern c_r = common root of phi). Over Q (no sqrt(-3)): case G needs Lam_om = Lam_omb = 0; D1 with c0 Fourier and D2 do not occur | E (exact sympy, pencil/pencilD.py, pencilD2.py) for the case split and the generic normal forms; sub-cases closed 01:43: D1 with c0 on a Fourier line has B_c0 of rank 1 and every solution L2 singular (no D1; such pencils are D2/D3); case-G kernel jumps occur on {p2 = p1 + p3} (= Lam_om = Lam_omb = 0) and on a line with det L1 = 0; there ker M has dim 2 but every L2 in it is singular, so no new case-G pencil. Classification Z / G / D1 / D2 / D3 complete (E, pencil/close3.py, close3b.py) [off the critical path, 04:52 CET] |
    | step (ii) reduction by heredity, (3,1,1): Lean W L i = span{1} + L.map(bH i) (L_gct_215.lean:1796). For A = S^c, x -> x - c(x) 1 maps X_S = W cap ker aK(A) injectively into bottom(L) cap (E_A + <1>), E_A = {raw A-columns equal, S-row-sums 0} (1 is not in E_A). So dim X_S >= 2 gives a 2-plane P in bottom(L) cap (E_A + <1>), and U_eta + (lift of P) is a level L5 with aZ . 0 = U_eta. This covers the injectivity branch (h (x) 1_A, h Fourier, is in E_A) and needs no perm-pencil normal form | E (linear algebra + heredity) |
    | caveat 1 (injectivity) at d = 4: L4 = U_eta + span(v), bottom h (x) 1_A, is level iff h is on a Fourier line and sum of the row-0 part = 0, for A = 01, 02, 12, 34 | E (pencil/inj.py, inj2.py) |
    | (3,1,1), A = {3,4} (S = {0,1,2}): no level 3-valued L5 (l4 not in {0,1}) has its bottom plane inside E_34 + <1> (dim 7; Gr(2,7), all 21 standard charts, Rabinowitsch y l4 (l4-1) - 1) | T: msolve over QQ, all 21 charts unit ([-1]) at 02:01; E: exact sympy GB = [1] on all 21 charts (02:44 CET; (0,1)-(0,5) earlier, (0,6) 02:21, last chart (3,5) 02:40; per-chart logs port/r0/xsl5/chart_34_*.log, chartB_34_*.log; no timeouts, so no cofactor certificate needed). (Without the 1, E_34 alone: all 15 charts of Gr(2,6) unit, E.) |
    | (3,1,1), A = {0,1} (equivalently {0,2}, {1,2}): same test, E_01 + <1> dim 8 | not needed for the closure below; msolve charts (0,1)..(0,6) timed out at 120 s each, stopped |
    | (3,1,1) at dim 7 (MidCase7u3 setting, dim W = 5): r({3,4}) <= 3 is forced by [dL] (eta_3 != eta_4, columns 0,1,2 carry a third eta value; uses m: r(4-set) = 5 and q: r(3-set, distinct eta) <= 4 as in the step-3/S-family framework), so dim X_{012} >= 2; with the heredity-reduction row and the A = {3,4} row this is impossible. Hence NO 3-valued eta of type (3,1,1) at dim 7 | E given dependency rows (a)-(g) (21-chart emptiness now exact sympy, 02:44 CET; previously T). Does not use D_S, perm-pencils or R0 beyond u = 3 |
    | dependency row for the dim-7 closures (MidCase7u3: aX L = 7, u L i = 3): (a) dim W = 5: jP, finrank W + u = aX + 1 (L_gct_215.lean:1869) | V (Lean, general L) |
    |   (b) m: r(4-set) = dim W = 5: gJ (L_gct_215.lean:1975, aK of a 4-set is injective on W when some w in U has w_j != 0 at the missing column j) + jP; column hit: U_eta has a vector with w_j != 0 for every j in every >= 3-valued type. Checked 04:50 CET: this is `R : ∀ k, ∃ w ∈ U L i, w k ≠ 0` in pN's `P` block (L_gct_215.lean, pN at 7137, R about 7157-7171), proved under the three-valued hypothesis H (η c ∉ {0,1}, η a = 0, η b = 1) from hL, Z (u = 3, via dn/qX) and E only; h8 is not used. Our use matches: the m-block of P7pN (Port7.lean from line 78) applies R j at the missing column j of the 4-set, then gJ, then jP with h7, giving r = 5. The R block in Port7.lean is text-identical to 215 (diff, 04:50). P7pN elaborates with no sorry of its own (port7c.log: sorry warnings only at lines 52, 232, 341, 459; P7pN's sorryAx comes only through P7aCr). No difference found | V (gJ, jP; column hit R: 215 pN `P` block, and the same text elaborated at dim 7 in the Port7 scratch compile) |
    |   (c) q: r({x,y,z}) <= 4 for pairwise distinct eta values: dO (L_gct_215.lean:1992) applied to w = (eta_y - eta_z) e_x + (eta_z - eta_x) e_y + (eta_x - eta_y) e_z in U_eta, 2 r <= 3*3 | V (dO; the same w as in pN, L_gct_215.lean ~7178) |
    |   (d) sub: r(A u B) + r(A n B) <= r(A) + r(B) (sU) | V (Lean sU, used in aCr) |
    |   (e) [dL]: eta_x != eta_y, z != k outside {x,y} with eta_z, eta_k not in {eta_x, eta_y}: sub on {x,y,z}, {x,y,k} gives r{x,y,z,k} + r{x,y} <= r{x,y,z} + r{x,y,k}, i.e. 5 + r{x,y} <= 4 + 4, so r{x,y} <= 3 | dL3 V (port/scratch_g3/DL3.lean, compiled 04:43 CET, axioms [propext, Classical.choice, Quot.sound]); nothing depends on the sorried dL at Port7.lean:65 |
    |   (f) X_S = W cap ker aK(A) <=> raw A-columns equal and S-row-sums 0, dim X_S = dim W - r(A) >= 2 | E (centred_cond*.py) + rank-nullity |
    |   (g) heredity reduction (row above) and the 21-chart emptiness of E_A + <1> | E / T (per type, rows below) |
    | generic E_A + <1> pipeline (xsl5/gen.py): uses the full 41 d5 conditions, the linear (c-degree 1) conditions solved exactly (no d5par parametrisation assumed), extras = lift(bottom) + a * (row-0-only solutions mod U_eta), Rabinowitsch y * prod(eta differences) - 1. Positive control: bottom plane = K_2 (column-type, known level) gives a positive-dimensional answer ([1, 4, -1, []]) | E (pipeline) / control T |
    | (3,1,1), A = {3,4}, generic pipeline: all 21 charts unit (independent re-derivation, agrees with xsl5.py) | T (msolve QQ, 02:18) |
    | (2,2,1), eta = (0,0,1,1,l4), [dL]-forced A = {0,4}: eta_0 = 0 != eta_4 = l4, outside columns 2, 3 have eta = 1 not in {0, l4} (l4 not in {0,1}), so r({0,4}) <= 3 and dim X_{123} >= 2. {1,4} is the same by swapping columns 0, 1 (equal eta); {2,4}, {3,4} by eta -> 1 - eta with (0 2)(1 3), l4 -> 1 - l4. One A suffices. E_04 + <1>: dim 7, all 21 charts of Gr(2,7) unit. Hence NO 3-valued (2,2,1) at dim 7 | T (msolve QQ, 02:19) [now E, 05:28 CET: all 21 charts, see the E-lift row] |
    | (2,1,1,1), eta = (0,0,1,l3,l4), [dL]-forced A = {0,2} (outside columns 3, 4 have eta = l3, l4 not in {0,1}): all 21 charts unit. Hence NO 3-valued (2,1,1,1) at dim 7 | T (msolve QQ, 02:20) [now E, 05:28 CET: all 21 charts, see the E-lift row] |
    | (1,1,1,1,1), eta = (0,1,l2,l3,l4), [dL]-forced A = {0,1} (outside columns 2, 3, 4 carry three other values): all 21 charts unit. Hence NO (1,1,1,1,1) at dim 7 | T (msolve QQ, 02:21) [now E, 05:28 CET: all 21 charts, see the E-lift row] |
    | (e) precisely: what the closure needs from [dL] | Closure uses only dL' : r{x,y} <= 3 (r = finrank (W.map (aK .)), x,y,z,k as in P7aCr.dL: z != k, eta_x != eta_y, eta_z, eta_k not in {eta_x, eta_y}). Derivation: sub {x,y,z} {x,y,k} gives r{x,y,z,k} + r{x,y} <= r{x,y,z} + r{x,y,k}; m (dim 7: r(4-set) = 5) and q twice (r(3-set) <= 4) give 5 + r{x,y} <= 8. Port7.lean:65 states the dim-8 form r{x,y} <= 2 (copied from L_gct_215 aCr:7121, where m = 6 makes it 6 + r <= 8 and omega closes it: V there). dL' is strictly WEAKER than r{x,y} <= 2, and is provable on its own: same rw line, conclusion <= 3, `omega` in place of `sorry`: V at 03:33 CET, port/scratch_g3/DLPrime.lean `dLprime` compiled with lake env lean (toolchain v4.36.0, pequalnp-proofs Mathlib), axioms [propext, Classical.choice, Quot.sound], peak RssAnon 404 MB. The dim-8 form is NOT provable from aCr's hypotheses at dim 7: r(A) = f(|A|), f = 0,2,3,4,5,5 satisfies sub, m(=5), C, q but has r{x,y} = 3 (checked exhaustively, port/r0/dl/model.py, 02:47 CET, E; also V at 03:33 CET as `dL_dim8_fails` in DLPrime.lean, by `decide`, same three axioms). The same model satisfies every hypothesis of P7aCr, so P7aCr's conclusion False is unprovable from its stated hypotheses: the `j` step (sub {x,y} {z,k}: 5 <= r{x,y} + r{z,k}) gives only 5 <= 6 under dL'. The closure therefore uses dL' plus the geometric step (f)+(g) (dim X_S >= 2, heredity, chart emptiness) in place of `j`; a Lean port would need P7aCr re-stated with dL' and an extra hypothesis encoding (f)+(g) | dL' V (scratch Lean 03:33 CET); renamed dL3 in scratch_g3/DL3.lean, recompiled V at 04:43 CET (same three axioms); dim-8 dL not derivable at dim 7 (V counter-model) |
    | E lift of (2,2,1) A={0,4}, (2,1,1,1) A={0,2}, (1,1,1,1,1) A={0,1}, state 05:38 CET (logs: port/r0/xsl5/gbE_progress.log, sing_batch.log, gbF_sing_*.log) | ALL 21 charts E for all three types. (2,2,1): 19 by exact sympy GB = [1] (17 listed at 04:53, plus (0,5) 04:56 and (0,6) 04:56); (0,2) and (1,2) by E (Singular slimgb QQ): reduced GB = {1}, (0,2) 130.2 s at 05:28, (1,2) 18.0 s at 05:26. (2,1,1,1): 17 by sympy (all i >= 1, plus (0,1) 05:26 and (0,2) 05:27); (0,3)-(0,6) by E (Singular slimgb QQ), 05:27, 0.0-0.2 s each ((0,2) also slimgb UNIT). (1,1,1,1,1): 15 by sympy (all i >= 1); (0,1)-(0,6) by E (Singular slimgb QQ), 05:26-05:27, 0.0-0.2 s each. Cross-check: Singular slimgb independently gives {1} on all 21 charts of each of the three types (05:26-05:56; max 130.2 s for (2,2,1) (0,2), all others under 30 s). Singular `std` (Buchberger) did NOT finish: g_311_34_56 900 s timeout, ms1_34_56 120 s, g_221_04_26 120 s. slimgb is the variant that works. The systems are gen.py MS-mode files (same equations as the sympy GB runs) | E (sympy GB or Singular slimgb over QQ, each chart) |
    | d* used by the closure (04:53 CET) | For every type the chart emptiness is a statement at d = 5: L5 = U_eta + lift(P) with P a 2-plane in bottom(L) cap (E_A + <1>), in Gr(2,7) (dim B_A = 7 for all four types, gen*.log). It is reached by heredity (row (g)) from dim X_S >= 2 at dim 7, which [dL]/dL3 forces for A = {3,4} (3,1,1), {0,4} (2,2,1), {0,2} (2,1,1,1), {0,1} (1,1,1,1,1). It does not bound d*: 3-valued L4 and L5 exist for every type (E; positive controls below). The row 'd* per type: d = 6 | O' STANDS: at dim 6, dim W = 6 + 1 - 3 = 4, so m gives r(4-set) = 4, and [dL] gives only 4 + r{x,y} <= 8, i.e. r{x,y} <= 4 and dim X_S >= 0. No X_S is forced, so the closure says nothing about d = 6 | d = 5 chart emptiness: E (3,1,1), T/E (others); d = 6 O unchanged |
    | positive controls, SAME encoding as gen.py (xsl5/genk.py: d5 conditions, d = 4 uses the c1-degree-0 subset; row-0 sections `keep`; gauge = standard chart pivots on lifts; Rabinowitsch y*prod(eta diffs) - 1), bottom span replacing E_A + <1>; exact sympy GB, 04:44-04:45 CET, all < 1 s | NON-unit in every run: d = 5 K_2 (column type, span = K_2) for (3,1,1), (2,2,1), (2,1,1,1), (1,1,1,1,1) (chart (0,1)); d = 4 K_2 for all four types (charts (0), (1)); d = 4 Fourier h (x) 1_A, sum h = 0, (3,1,1), A = {0,1} and A = {3,4} (charts (0), (1); GB has 2 elements, 4-5 equations, i.e. a genuine nonzero condition set); d = 5 (3,1,1) families: fam1 (k = 1), fam2 (h = 1), fam3 (symbolic l4; 5 equations, GB 3 elements); d = 4 sub-L4s of fam1/fam2/fam3 (charts (0), (1)). Caveat (noted 04:58 CET): the column-type and family 1/2 controls only exercise the gauge/Rabinowitsch layers (every level condition vanishes identically on the chart; only the Rabinowitsch equation is left). Fourier (A = {0,1}, {3,4}) and family 3 are the ones that bite (4-5 nontrivial level equations). No control came out unit. Logs: xsl5/gbF_*ctl*.log | E (controls) |
    | Singular for std over QQ on the T types (04:49 CET) | pip install passagemath-singular failed (source build of the dependency memory_allocator: no Python.h). `pip install --no-deps --only-binary=:all: passagemath-singular` into port/venv-sing (109 MB) works: bundled binary venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular. Smoke test only (ring QQ[x,y], I = (xy - 1, x)): std = [1], lift gives cofactors (-1, y). Macaulay2: no pip package; not tried via conda. No std run on the T charts yet | installed, smoke OK |
    | Certificates (Singular finds cofactors c_i with sum c_i f_i = 1; the identity is expanded EXACTLY in sympy over QQ; a verified chart is V-ready), state 05:43 CET | (3,1,1) chart (5,6), xsl5 encoding ms1_34_56 (14 vars, 34 eqs): Singular liftstd(…,"slimgb") 485.8 s; sympy check True (05:37); 13 of 34 cofactors nonzero, 29 terms in total, max 4 terms per cofactor, max degree 5. Small: one `linear_combination` is realistic. (2,1,1,1) chart (3,5), g_2111_02_35 (15 vars): Singular lift 288.5 s; sympy check True (certcheck 05:29, 39.9 s); 33 of 34 nonzero, 10053 terms, max 1194 per cofactor, max degree 6, coefficients up to 4698 digits. (1,1,1,1,1) chart (4,5), g_11111_01_45 (16 vars): same as (2,1,1,1) (the cofactor files are byte-identical); sympy check True (05:29, 41.8 s). In both the cofactors involve only 10 x-variables (no a, no l, no y): 1 already lies in the ideal of the 33 equations that do not involve η, so these charts are empty for every η, not only for 3-valued η. (2,2,1): no certificate. Chart (2,6): liftstd-slimgb timed out at 600 s (05:39), plain lift timed out at 600 s (05:57), x-only lift timed out at 300 s (05:47). Chart (1,5): liftstd-slimgb stopped by the 3 GB Singular guard after 303 s (05:54). x-only (η-free) lifts: (2,1,1,1) (3,5) and (1,1,1,1,1) (4,5) verified True (05:42, 05:49), but with the same size (33 cofactors, 10053 terms, degree 6), so no gain; (3,1,1) (5,6) x-only timed out at 300 s (the full-system certificate above is already small). Size verdict: (3,1,1) is fine for Lean. For the other types the full Singular lift is too big for one `linear_combination` per chart (10^4 terms, ~4.7k-digit rationals). Suggested remedies: (i) pre-reduce to the x-only (η-free) subsystem and lift there (running); (ii) eliminate the variables that occur linearly with constant coefficient before lifting (a sequence of `subst` steps in Lean, then a smaller certificate); (iii) a finer chart cover (for example the Ech normal form with extra zeros, or splitting on one coordinate) to cut the degree. Cofactor sizes for the remaining charts have not been measured | (3,1,1) (5,6), (2,1,1,1) (3,5), (1,1,1,1,1) (4,5): certificate verified (V-ready); others not yet |
    | Sanity (06:08-06:26 CET): byte-identical cofactor files for (2,1,1,1) (3,5) and (1,1,1,1,1) (4,5) | NOT a mislabel or copy: the two chart inputs differ (g_2111_02_35.ms: 15 vars incl. l3, l4; g_11111_01_45.ms: 16 vars incl. l2, l3, l4; Rabinowitsch equations differ). In both, 33 of 34 equations are η-free (only chart x-variables; no a, l, y), and these 33 are IDENTICAL after renaming variables in order: in these two charts, after the lifts are substituted, every level condition that involves U_η (s-degree >= 1) or the row-0 section coefficient a vanishes identically on E_A + <1>, so the chart system is (η-free bottom conditions on the plane in B_A) + (Rabinowitsch). Those depend only on the column pattern of A (here {0,2} vs {0,1}, the same pattern after relabelling columns) and on the chart, so the identical lift is expected. Why the x-part is unit: a level plane needs every line in it to be level. Candidate explanation, not proved for all lines of B_A: the level lines in B_A are the Fourier lines h (x) 1_A (caveat-1 row), and the plane they span is not level (see control). Consequence (for these two charts; not checked chart by chart for the rest): the d = 5 chart emptiness holds for every η, 3-valued or not, and the Rabinowitsch factor is not needed. CONTROL, same chart encoding with E_A + <1> (xsl5/ctlpt.py, 06:24, exact substitution of the known object, no GB): d = 4 Fourier line h (x) 1_A, h = (1, ω, ω²), lies in B_A and ALL level equations vanish identically (0 nonzero, any a, any η) for all four types and A = {0,1}, {3,4}. So the E_A + <1> encoding admits the known level object for every η (non-unit; the result is η-free, so it holds for 2-valued η too). d = 5 with the Fourier plane span(h, h̄) (x) 1_A: 9-13 nonzero equations with no solution for the row-0 coefficients, i.e. that plane is not level, consistent with the unit d = 5 charts. Earlier GB-based control attempts (sympy, Singular slimgb on the positive-dimensional d = 4 chart) ran out of memory (4 GiB watchdog 06:19; stopped 06:23); replaced by the substitution check | step 0 PASSED: no encoding error found |
    | Certificate size, step 2 (06:11-06:46 CET; xsl5/prered.py, sing_run.py, logs red.log, cert2-5.log) | Pre-reduction: NO variable occurs linearly with a constant coefficient in g_2111_02_35, g_221_04_26 or g_221_04_15, so there are 0 substitutions (no `subst` steps; the .subs files are empty) and the reduced systems equal the originals (13/14/14 vars, 34 eqs, 1455/2250/2122 terms, degree 6/4/4). (2,1,1,1) (3,5), all verified exactly in sympy: plain `lift`: 10053 terms, max 1194 per cofactor, degree 6, integers up to 2353 digits (30 MB); `liftstd`+`slimgb`: 5350 terms, max 782 per cofactor, degree 6, integers up to 361 digits (1.6 MB), 51.8 s, the best so far; finer cover, split on x0_0: piece x0_0 = 0: lift 2716 terms / 208 digits, liftstd-slimgb 2163 terms, max 685, degree 5, 375 digits; piece x0_0 != 0 (via z*x0_0 - 1): lift timed out at 600 s, liftstd-slimgb 8698 terms, max 1151, degree 6, 449 digits. Together the split pieces (2163 + 8698 = 10861 terms) are larger than the unsplit liftstd-slimgb certificate (5350), so the split does not help on this chart. (3,1,1) (5,6) for comparison: 29 terms, 4-digit integers. (2,2,1): still no certificate. (2,6) liftstd-slimgb timed out at 600 s on the whole chart and on both x0_0 pieces (06:35, 06:45); (3,6) liftstd-slimgb hit the 4 GiB watchdog at 06:44; (1,5) was stopped by the 3 GB guard earlier (05:54). The reduced (1,5) system equals the original, so it was not re-run. Verdict: one `linear_combination` per chart with ~5k terms and ~360-digit rationals is probably too heavy for Lean (and there are 21 charts per type); (2,2,1) has no certificate at all. Next options: a modular/rational-reconstruction lift outside Singular's liftstd; a different variable order or elimination order for liftstd; or a structural proof of the η-free x-part (see the sanity row: plane of level lines), which would avoid per-chart certificates | sizes measured; (2,1,1,1) V-ready but large; (2,2,1) none |
    | DECISIVE: 3-valued eta AND D_S == 0 on every forced X_S  =>  False | holds vacuously for all four types at dim 7: no 3-valued eta exists at all, without using D_S. Chain: (a) V, (b) V, (c) V, (d) V, (e) dL3 V, (f) E, (g) heredity E + chart emptiness E for ALL four types, all 21 charts each (05:28 CET): (3,1,1) sympy GB; (2,2,1) 19 sympy + (0,2), (1,2) Singular slimgb QQ; (2,1,1,1) 17 sympy + 4 slimgb; (1,1,1,1,1) 15 sympy + 6 slimgb. Positive controls in the same encoding are non-unit (E). Certificates verified in sympy for one chart each of (3,1,1) (29 terms), (2,1,1,1) and (1,1,1,1,1) (best 5350 terms, 361-digit integers); none for (2,2,1). Step-0 sanity and the E_A + <1> point control passed (06:26). Overall: residual (0) for MidCase7u3 is closed at status E (no msolve-only step left), given (a)-(g); not V: Port7.lean is unchanged (k = 6 sorries), P7aCr needs restating as P7aCr', and geo/P7two is O in Lean |
    | perm-pencil normal forms (only if d=6 does not close) | resumed 01:34 (step 4); see rows above [off the critical path, 04:52 CET] |

- Checkpoint (2026-12-04 22:00 Europe/Amsterdam), t464u step 3(a): classify d=5 three-valued level spaces L5 ⊇ U_eta, type (3,1,1). Scripts: port/r0/d5cls/.
  System: L5 = U_eta + span(v0, v1); 41 conditions from perm(1 + sum s_l u_l + c0 v0 + c1 v1) - 120 [d5sys.py -> d5_(3,1,1).pkl; original-coordinate copy d5orig_(3,1,1).pkl].
  Linear (c-degree 1) conditions (rank 8) <=> each extra parametrised by bottom rows 1,2 (10), sigma_j = al + be eta_j, row-0 part a on (ja, jb)  [d5par.py].
  Conditions with s-degree >= 1 do not involve the row-0 parameters a_m [d5struct.py].
  RESULT (a), partial: NOT every d=5 is column-type. Two exact non-column-type families for (3,1,1), both with bottoms supported on a 2-column set {p,q}
  (checked against the 41 original conditions, 0 nonzero; l4 free so eta can be 3-valued; row-0 parameters a0, a1 free):
   Family 1 ("two column lines"), {p,q} = {0,1}, parameter k:
     extra0 = row0 (a0,0,0,-a0,0); bottom rows 1,2,3 in column 0: 1, -(2k+1)/(k+2), (k-1)/(k+2)   (in K_0)
     extra1 = row0 (a1,0,0,-a1,0); bottom rows 1,2,3 in column 1: k, 1, -k-1                     (in K_1)
     Bottom space = span(one line of K_0, one line of K_1): not contained in a single K_j.
     Same pattern for {0,2}, {0,4}, {1,2} (solve output d5pairs_all, partial).
   Family 2 ("no column line"), {0,1}, parameter h != 0:
     extra0 = row0 (a0,0,0,-a0,0); bottom: row1 (1, 3/h), row2 (-2, 0), row3 (1, -3/h) on columns 0,1
     extra1 = row0 (a1,0,0,-a1,0); bottom: row1 (0, -2), row2 (h, 1), row3 (-h, 1) on columns 0,1
     Bottom space contains NO nonzero matrix supported on a single column [d5fam_lin.py] => distinct from family 1 and from column-type.
   Numerical probe [d5pair_num.py, evidence only]: 3 solutions; one matches family 1 (residual 2e-12); one has l4 = 1 (eta 2-valued, excluded);
     one (trial 4, l4 = 1.11, residual 2e-9): extra1 in K_1, extra0 bottom spread over all 5 columns with sigma != 0. Suggests a further family; exact check
     (extra1 in K_1, extra0 general) sympy Groebner timed out at 280 s. OPEN.
  Full classification of d=5 (all types) NOT finished. (b) extension to d=6 not started.

- Checkpoint (2026-12-04 22:35 Europe/Amsterdam), 22:01 brief item (1): possible third family for (3,1,1): extra1 in K_1, extra0 general. Scripts port/r0/d5cls/d5mixed_*.py.
  Shrinking: extra1 bottom = (0,1,-1) in column 1 (al1 = be1 = 0); gauge v0_21 = 0 (extra0's K_1 component removed). 12 U-conditions (s-deg >= 1, no a's), 8 s=0 conditions.
  Three U-conditions are linear in the entries: pivot (v0_10, v0_14, al0), det 24 (no l4 denominator) [d5mixed_red2.py]. Remaining 9 U-conditions homogeneous (deg 2, 3) in extra0's bottom.
  Coordinates [d5mixed_cc.py]: A = be0 + v0_12 - v0_13 + 2v0_22 - 2v0_23, A1 = be0 + v0_11 - v0_13 + 2v0_20 - 2v0_23, B = v0_20 - v0_22. U-condition (0,1,0,2,1) = -A*B*(l4+1).
  Branches (msolve mod 32003, Rabinowitsch l4(l4-1) and the branch factor): B1 (A=0,B!=0), B2 (B=0,A!=0), B3 (l4=-1,A,B!=0), B4 (A=B=0): ALL positive-dimensional mod p ([1,n,-1,[]]). So no branch dies outright.
  NEW EXACT FAMILY (family 3), checked on all 41 original conditions, 0 nonzero, l4 free (l4 != -1) [d5mixed_f3chk2.py]:
     extra0 = row0 (2,0,0,0,0); bottom row1 (-1, -1, 1, -(l4-2)/(l4+1), (2l4-1)/(l4+1)), row2 = row3 = (0,0,-1,0,0)
     extra1 = row0 0; bottom (0,1,-1) in column 1 (in K_1)
     Bottom space contains exactly one column line (K_1); extra0's bottom is spread over all 5 columns (column sums -1,-1,-1, -(l4-2)/(l4+1), (2l4-1)/(l4+1), i.e. sigma = -1 + 3 eta/(l4+1)).
     Row-0 parameters NOT free here: a0 = 2, a1 = 0 forced (unlike families 1, 2).
     Numerical trial 4 is near (relative distance 3e-2) but not on family 3 modulo extra1; trial 4 is in branch B1 (A~1e-5, A1~3e-9), with (q,r) ~ (1,1), p ~ 0.004 in the coordinates below.
  Branch B1 (A=0, B=1 by scaling), sub-branch A1=0 [d5mixed_B1*.py], coordinates p = v0_22+1, q = v0_23-v0_22, r = v0_24-v0_22; U-conditions linear in (v0_12, v0_13):
     consistency (3x3 minors) => r^2 (r-1)^4 cubic(r,l4) = 0 (lex GB, E). Components found so far:
       (q,r) = (0,0): U gives v0_12 = p+2, v0_13 = (l4 p + 2 l4 + p - 4)/(l4+1); s=0 forces a1 = 0, a0 = ..., then 15p^3-20p^2+10p-2 and 10p^3-10p^2+5p-1 with p*(..): resultant 125 => EMPTY (E).
       (q,r) = (1,1): U gives one linear relation; s=0: if p != 0 and v0_13 != p: unit ideal (E, sympy GB with Rabinowitsch incl. l4-2); v0_13 = p forces p = 0 (gives extra0 bottom in K_2: family-1 type);
                      p = 0: v0_12 = 1 forced (if v0_12 != 2) => FAMILY 3; v0_12 = 2 => K_2 line (family-1 type).
       cubic(r,l4) component, rank-M < 2 loci, A1 != 0 sub-branch: NOT DONE.
     Slice v0_22 = -1 (p = 0) separately: Q = 0 cubic case unit (E, sympy GB incl. s=0); v23 = v24 = -1 gives v0_12 = 2 (K_2 line).
  Branches B2, B3, B4 (A=B=0): B4 split: A1 = 0 component reduces to 2 U-conditions linear in (v0_12, v0_13) (det (l4-1)^2 (v22-v23)(v22-v24)(l4 v22 - l4 v23 + v22 - v24));
     chart v0_22 = 1 generic: a0-consistency nonempty mod p ([1,4,-1]) -> open; not finished. B2, B3: not analysed beyond mod-p dimension.
  STATUS of item (1): third family EXISTS (exact). Classification of the mixed case (extra1 in K_1) NOT complete. (2), (3) not started.
  Caveat on family 3: extra1's direction in K_1 was fixed to (0,1,-1) (rows 1,2,3); rows 1,2,3 are permutable, so the three directions are equivalent, but this symmetry was not formally checked here.
  Next: finish the B1/A1!=0 sub-branch, B2, B4 (A=B=0, A1!=0), and the cubic(r,l4) component; then items (2) and (3) (extension for families 1, 2, 3).

- Checkpoint (2026-12-04 23:03 Europe/Amsterdam), 22:36 brief (1)+(2). Scripts: port/r0/ext6fam/ (ext1.py flint coefficient listing; fo_matrix.py, fo_null.py exact first-order kernel over Q(params) via DomainMatrix; so.py higher-order conditions on the genuine directions; dropl.py rank-drop locus via gcd of two random compressed minors; fams.py; runw.sh = timeout -k 5 + memwatch 4 GiB).
  Heredity: exact (restriction of a polynomial identity). 3-extra listing: 171 coefficient groups, by c2-degree {0:91, 1:50, 2:22, 3:7, 4:1}.
  First-order kernel (mod L5): fam1 2, fam2 2, fam3 1, column-type U_eta + K_j with row-0 parts a0,a1 (all j) 2. Denominators cleared by rescaling extras (fam1 by k+2, fam2 by h, fam3 by l4+1).
  Directions: n0 = row-0 (e_0 - e_3) for fam1, fam2, column-type: all higher conditions vanish identically -> L6' = H0 + bottoms, row-0 slice = whole sum-zero hyperplane (eta not 3-valued). n1: only nonzero higher conditions are the s=c=0 coefficients of e^2, e^3, e^4: const*x1^k*(scale)^k. fam3: -720 x0^2 (l4+1)^2, -960 x0^3 (l4+1)^3, -360 x0^4 (l4+1)^4.
  Rank-drop: fam3 gcd 21233664 (l4+1)^6 -> none for l4 != -1. fam1 gcd constant 1289945088 (no codim-1 locus). fam2 gcd constant 214990848 (no codim-1 locus). Column-type: not run (a0=a1=0 is ext6i).
  P^2: dim(B6 cap K_j) <= 1, generic plane of B6 has no column line; mixed only on pencils through B6 cap K_j lines. Remaining: classification of the no-column-line L5 stratum (beyond family 2).

- Checkpoint (2026-12-04 23:30 Europe/Amsterdam), 23:04 brief. All rows conditional on reading R0: "eta three-valued for L6" = row-0 slice of L6 is exactly U_eta (awaiting user confirmation).
  Reformulation of (a) (sharper P^2 principle): Z := set of bottom 2-planes (Gr(2,12), coords row1, row2, al, be per extra, d5par parametrisation) of level L5 with row-0 slice U_eta, over all l4 not in {0,1}.
    A 3-valued L6 gives Gr(2,B6) = P^2 inside Z (heredity; sub-L5 slices are exactly U_eta). Known bottoms: fam1 (curve in k), fam2 (curve in h), fam3 (curve in l4), column-type (5 points): all dim <= 1.
    So dim Z <= 1  =>  no 3-valued L6 for (3,1,1), hence none at d = 7 (an L7 witness contains an L6 witness).  This bypasses family-by-family classification.
  Test: chart + 2 slices + Rabinowitsch, msolve.  Attempts: random dense chart (24 vars, 36 eqs, up to 15972 terms): memwatch kill 8.1 GB 23:13.  Standard chart (0,5), all conditions, l4 free: timeout 300 s.
    U-conditions only (necessary), l4 = 7, charts (0,5), (0,1), 2 affine slices: memwatch kills 23:23, 23:25.  Now: chart (0,5), coordinate slices x0_0, x1_0 (resp. x0_3, x1_7) = random, 18 effective vars, running (zdim/cs*_0_5.log).
  (c) column-type U_eta + K_j, a0, a1 free, all j: gcd of two compressed 13-minors constant (9674588160, 5804752896, 7739670528, 1934917632, 1934917632) => no codim-1 rank-drop locus (the l4 - 4 factor for K_3 is normalisation only). Codim >= 2 points O.

- Checkpoint (2026-12-04 23:48 Europe/Amsterdam), 23:40 brief (bounded pass on dim Z <= 1, (3,1,1)); all conditional on reading R0.
  (1) Every variable has degree <= 1 in every U-condition (21 U-conditions, degrees 2, 3). Co-occurrence graph (240 edges): maximum jointly-linear sets have size 4, exactly 6 of them: {v0_1j, v0_2j, v1_1j, v1_2j} for j = 0..4 and {al0, al1, be0, be1}. [zlin/cooc.py]
      Chart al0 = 1, be0 = 0, al1 = 0, be1 = 1; eliminate S = column-2 set by Cramer over Q(l4) (rows 2, 6, 9, 13): det = 48 * (quadric in v0) * (quadric in v1 and l4), deg 4, 252 terms; N_s deg 5, ~1840 terms.
      Reduced system: 17 generators in 16 vars + l4, degrees 6-8, 4552 .. 82626 terms (input file 11.5 MB). Larger than the unreduced chart system (21 gens, 20 vars, deg <= 3, <= 189 terms). [zlin/elim.py]
      msolve 2-slice test at l4 = 7 with Rabinowitsch y*det - 1: memwatch kill at 23:44:21 (4.32 GB). l4 free not attempted. Stopped per brief: (1) does not fit in 4 GiB.
  (2) tangent dimensions (exact): see ledger row "bounded pass (2)"; no local bound <= 1 (dims >= 3). 23:53.

- Checkpoint (2026-12-05 01:37 Europe/Amsterdam), step 4 perm-pencil normal forms, started 01:34. R0 accepted 01:33 (user 'Go'). Scripts: port/r0/pencil/.
  No written definition of "perm-pencil normal forms" was found in notes.md / port-audit.md / hindsight.md; reconstructed as: normal forms of 2-dim subspaces of Y = {3x3 row-sum-0} (the S-part of a forced X_S) on which per (= D_S) vanishes identically.
  per|_Y = polarisation of phi = -6ab(a+b) (E). Case G (all row maps invertible): det M(L1) = -16 det(L1) Q(L1), Q splits over Q(sqrt(-3)) into Lam_om * Lam_omb; generic kernel dim 1; 2-parameter family over C (E). Degenerate cases O. Decisive row O.
- Checkpoint (2026-12-05 01:38 Europe/Amsterdam). Parent steer 01:37: R0 pinned as aZ L6 0 = U_eta (intersection, u = 3), accepted by the user 01:37. Audit: all R0-conditional rows already used the intersection meaning; R0 row rewritten; no other row changed in substance.
  Step 4: degenerate perm-pencil cases classified (Z, D1, D2, D3), exact [pencil/pencilD.py, pencilD2.py]; Fourier lines (1, om), (1, omb) = degeneracy locus of B_c0 (same cone lines as the 18:50 cone-line reduction).
  Field check: L_gct_215.lean works over C (aC := Fin 4 x Fin 5 -> C), so the Q(sqrt(-3)) / Fourier branches are genuine and cannot be dropped.
  Decisive row still O: next is (ii) per forced S of the (3,1,1) S-family, put y(X_S) into a perm-pencil normal form and impose the dim-7 level conditions and the overlaps.
- Checkpoint (2026-12-05 01:52 Europe/Amsterdam), 01:41 brief (caveats recorded; reduction + step (ii) for (3,1,1)). Scripts: port/r0/pencil/close3*.py, inj*.py; port/r0/xsl5/.
  Caveat 3 closed: D1 with Fourier c0 empty (all L2 singular); case-G kernel jumps give only singular L2. Perm-pencil classification Z/G/D1/D2/D3 complete (E).
  Caveat 1: injectivity branch is real at d=4: L4 = U_eta + span(v), bottom h (x) 1_A, is level (3,1,1) iff h is on a Fourier line (h2^2 + h2 h3 + h3^2 = 0 etc.) and sum r = 0, for A = 01, 02, 12, 34 (E, inj.py, inj2.py).
  Lean check: W L i = span{1} + L.map(bH i) (L_gct_215.lean:1796) -- W contains the all-ones 3x5 matrix 1. So X_S = W cap ker aK(A) is not inside bottom(L); x -> x - c(x) 1 maps X_S injectively (1 not in E_A: S-row-sum 3) into bottom(L) cap (E_A + <1>).
  New reduction (heredity): a 2-dim X_S gives a level L5 = U_eta + graph(P) with P a 2-plane in bottom(L) cap (E_A + <1>), and R0 holds for it. So: does a level 3-valued L5 exist with bottom plane in E_A + <1>?
    Without the 1 (wrong space, for the record): A = 34, E_A dim 6, all 15 charts of Gr(2,6) unit (exact sympy GB, ~1-2 s each).
    With the 1: A = 34 (dim 7, 21 charts) and A = 01 (dim 8, 28 charts) running.
- Checkpoint (2026-12-05 02:16 Europe/Amsterdam): (3,1,1) closed at dim 7, status T (msolve QQ all 21 charts of Gr(2,7) unit for A = {3,4}, E_34 + <1>); sympy E for 5/21 charts. xsl5 sympy job for A=34 ended by its 1500 s timeout after 5 charts; no jobs running. A=01 msolve stopped.
- Checkpoint (2026-12-05 02:23 Europe/Amsterdam), 02:16 brief: generic pipeline xsl5/gen.py; all four types T-closed at dim 7 via one [dL]-forced A each; positive control K_2 nonempty. Exact sympy lift of (3,1,1) A=34 running (xsl5/loop34.log, one chart at a time, timeout -k 5 900).

- 02:44 CET checkpoint: (3,1,1) A={3,4} lifted to E on all 21 charts of Gr(2,7) (sympy GB = [1], no timeouts). Decisive row updated. Main checkout clean on d9268d7f.

- 03:26 CET checkpoint: (e) row added (dL' r{x,y}<=3 suffices, Lean-provable by omega; dim-8 dL <=2 false at dim 7, counter-model f=0,2,3,4,5,5). E lift of the other three types: (2,2,1) charts (0,1),(0,3),(0,4),(1,3) E, (0,2) timeout, rest running. Workers restarted 03:25 under runwT.sh. Main checkout clean on d9268d7f.

- 03:37 CET checkpoint: dLprime V (scratch_g3/DLPrime.lean, axioms propext/Classical.choice/Quot.sound); dL_dim8_fails V. P7aCr' signature drafted in port-audit.md. (2,2,1) (1,4) E. Queue: worker2 x2 on queue2.txt (f5b (0,2) running).

- 04:19 CET checkpoint: (2,2,1) 13/21 E; (0,2),(1,2) T-only after GB+f5b timeouts, case-split pieces queued. Workers untouched. Main checkout clean on d9268d7f.

- 04:54 CET checkpoint: dL3 V (04:43); (b) V (R block of pN, no h8); d* row added (d=6 O stands); positive controls all non-unit (04:45); off-critical-path tags 04:52; Singular installed (venv-sing, smoke OK 04:49). Queue: 221 (0,5),(0,6) running, 2111 and 11111 (0,x) queued. Main checkout clean on d9268d7f.

- 05:42 CET checkpoint: Singular `std` too slow (timeouts); `slimgb` over QQ gives {1} on (2,2,1) (0,2) 130 s and (1,2) 18 s, and on all remaining 0-first charts of (2,1,1,1) and (1,1,1,1,1) (0.0-0.2 s) -> all 21 charts E for all four types (sympy GB or Singular slimgb). Certificates: ms1_34_56 (3,1,1) liftstd-slimgb cofactors verified exact in sympy (13 nonzero, 29 terms, max deg 5); g_2111_02_35 and g_11111_01_45 Singular lift cofactors verified exact in sympy (certcheck: 33/34 nonzero, 10053 terms, max 1194 per cofactor, max deg 6, 4698-digit coefficients; only x-variables used). g_221_04_26 liftstd-slimgb timed out (600 s). x-only lift runs in progress. P7two sketch + controls note in port-audit.md (04:58). Main checkout clean on d9268d7f.

- 06:07 CET checkpoint: queue empty, both workers finished (05:56, 05:57), Singular guard stopped. Certificate rows final for this pass; (2,2,1) has no certificate yet. Main checkout clean on d9268d7f.

- 06:27 CET checkpoint: step 0 sanity passed (inputs differ; x-parts identical after renaming; d=4 Fourier point control in E_A+<1> encoding: all equations vanish for all types). P7two signature replaced (06:10). prered: no constant-coefficient linear variables in 2111 (3,5), 221 (2,6), 221 (1,5). Split-piece lifts running. Main checkout clean on d9268d7f.

- 06:48 CET checkpoint: step 2 done: no pre-reduction possible; best (2,1,1,1) cert liftstd-slimgb 5350 terms; x0_0 split worse in total; (2,2,1) no certificate (timeouts / 4 GiB). Nothing running. Main checkout clean on d9268d7f.

## 13:41 CET checkpoint: structural route (S1/S1'/S2, controls, Lean lemma)
- S1 'exactly Fourier' FALSIFIED: per forced A, exactly 8 level lines h(x)v, h Fourier, v in {1_A} u {e_j-e_k : j<k in S}. Same for all 4 types (s1/s1_*.log, s1/pts_*.log). All genuine (conditions vanish identically).
- S1' (finite level-line set) holds, E; it settles all 84 Gr(2,7) charts at once. S2 redundant.
- Positive controls (s1c.py, s1/c_*.log): 23 d=5 control planes (K0-K4 x 4 types, fam1-3 for (3,1,1)): radical = 0 ideal (every line level), and in E_A+<1> for none of the 10 A.
- Lean: port/scratch_g3/NoLevelPlane.lean `no_plane_in_finite_lines` compiled, axioms [propext, Classical.choice, Quot.sound].
- Ledger: heredity row (critical path, E), d=5 = target of heredity, certificate rows tagged dropped, P7two E, DECISIVE updated. Backup: port/r0/xsl5/s1/port-audit.bak_1345.
- Next: state S1' as a Lean lemma (d=4 line conditions on B_A => v in 8 lines) per forced A, then heredity in Lean.

## 13:56 CET checkpoint: S1' in Lean
- Natural coordinates b = M + (sig/3)J, M in R0 (x) V (w0..w6 = m11 m12 m13 m21 m22 m23 sig): one homogeneous system, no charts.
- a, eta, y drop out exactly (eta factor divides D; a-coefficient is a multiple of another equation). The four reduced ideals are EQUAL (Singular).
- Chart-variable certificates were huge (40.7 MB for 2111 p0, stopped); natural-coordinate greedy chain: 16 steps, max 225 terms.
- port/scratch_g3/S1prime.lean compiled (67 s, 1.7 GB anon peak): S1prime, lines8, noLevelPlane_311/_221/_2111/_11111, exists_omega; axioms [propext, Classical.choice, Quot.sound]; no sorry. Field: CharZero + ω; ℂ instance via exists_omega.
- Generator: port/r0/xsl5/s1hom.py, s1homsing.py, s1lean_prep.py, s1chain.py, s1lean_gen.py, s1L/S1prime_tail.lean. Ledger backup s1L/port-audit.bak_1356.
- Heredity in Lean NOT started: needs the encoding bridge (E<t> <-> Lean aD level conditions). Next step.

## 14:23 CET checkpoint: encoding bridge (item 4)
- L_gct_215 olean cannot be built under 4 GiB (lake build and lean -j1 both watchdog-killed at 4.0 GiB anon, 14:03/14:14). Workaround: Core215.lean = verbatim copy of L_gct_215 lines 3-38, 118-134, 383-390 (substring-checked; sha256 prefix of the source 78fa40cb21235473).
- BrGen: rowZ, Q1/R1/Y1, pQ/pR/yW_split, polar (from cT). V.
- br_prep.py: every E<t> equation = c * Lean form (Y1 c=1, R1 c=2 per basis vector; yW 1, pR 2, pQ 6). Exact.
- Bridge_<t>.lean (t = 311, 221, 2111, 11111): bridge_t (Lean level => E<t>) and levelPlane_t (level plane => False), all exit 0, axioms standard, no sorry, peak anon <= 2.61 GiB. Converse not attempted.
- Remaining for P7two: eta/row normal form, dL3 => dim X_S >= 2, heredity (X_S -> bottom, cut E_A+<1> to B_A by the linear level conditions, row-0 gauge to V<t> form), assembly; replace the verbatim copy by the import when an olean is available.

## 14:32 CET checkpoint: heredity 3(b)+3(c)
- Core215h.lean = Core215 + verbatim L_gct_215 lines 1792-1794 (bI, iX, bH), 1796-1797 (W, aA), 1936 (cI), 1984-1987 (aK).
- Her_<t>.lean: cutGauge_t (bottom = V_t(w,0) + T_t(tau) rows 1-3, V in L, U_eta in row 0 => tau = 0 and ∃ a, V_t w a ∈ L). det of the cut: 81(l4-1) (311), 81 l4 (221), 81 (2111, 11111). All four compile, exit 0, standard axioms, peak anon <= 2.66 GiB.
- Next: 3(a) (X_S at i = 0 -> plane in natural coordinates) and her_t => False.

## Checkpoint 14:40 CET (heredity 3(a) done)
- her3a_gen.py extends Her_<t>.lean with decomp, kerA, cw/ct_t, coord_t, lin_t, V0/T0, her_t. All 4 types: exit 0 at 14:37-14:38, 3 std axioms, no sorry, peak anon <= 2.73 GiB.
- her_t: aD L, U_eta (normal eta_t) in row 0, finrank (W L 0 ⊓ ker aK A_t) >= 2 => False.
- Ledger rows at 14:40: heredity 3(b)+(c), 3(a), splitting assessment, P7two, DECISIVE. Backup: s1L/port-audit.bak_1440.
- Next: (i) eta/row normal form (P7aCq + affine change, U_eta ⊆ row 0 from qX's E, i -> 0), (ii) dL3 => hX.

## Checkpoint 14:50 CET ((i) normal form + (ii) dL3 => hX done, in scratch)
- her_11111 holds for all l2 l3 l4, so one transport covers every type and row: NF_11111.lean (nf_gen.py + nf/nf_block.lean): transport, norm_her, dL3, P7geo. Exit 0 at 14:48, 3 std axioms, no sorry, peak anon 2.70 GiB.
- P7geo = P7aCr' with exactly P7pN's in-scope hypotheses; wiring draft nf/P7pN_wiring.txt (not compiled: needs the L_gct_215 import).
- Ledger 14:48/14:50 rows; backup s1L/port-audit.bak_1450.
- Remaining: (iv') import instead of the copy, (v) the wiring in P7pN. Other Port7 sorries (246, 382, 385, 482) are outside residual (0).

## Checkpoint 14:56 CET (iv' + v: real import, P7pN sorry-free)
- free -g: 15 total / 12 available. ONE build of L_gct_215 with rsswd8.sh (8 GiB cap, this build only), LEAN_NUM_THREADS=1: 14:50:30-14:53:00, exit 0, peak anon 5.54 GiB. Repo clean at d9268d7f. 4 GiB cap again from here.
- port/wire/Port7w.lean (wire_gen.py): real import, copies removed, P7aCr deleted, P7geo wired. 4 GiB watchdog: exit 0 at 14:54:39, 89 s, peak anon 2.67 GiB. P7geo, her_11111, P7pN: 3 std axioms. 4 sorries left (P7aCs, P7aAk x2, P7sV).
- Ledger rows at 14:56; backup s1L/port-audit.bak_1456.

## Checkpoint 15:22 CET (draft PR NOT opened; P7aCs/P7aAk diagnosis)
- PR stopped before any commit, push or branch: no library location exists for a sorried Port7 (main has only checked modules; CONTRIBUTING: one sorry-free Outside file per PR; Port7 lives only on the scratch branch gct219-port-audit). Needs a user decision on location.
- Statement diff: wired vs unwired Port7: all P7* SAME, P7aCr removed, P7geo new.
- CI: advisory builds only single Outside-file PRs (6.5 GiB cap, 2 cores, plus swap); otherwise nothing is built.
- P7aCs/P7aAk: dim-7 counting drop; not covered by norm_her (only a same-class pair bound is available). Next: a cross-pair bound or a same-class level-plane analogue.

## Checkpoint 15:31 CET (fork commit, upstream check, P7aCs QEX, P7aAk ker-0 diagnosis)
- gct219-p7geo-wire @ 5afafef9 pushed to grootstebozewolf/pequalnp-proofs (no PR). Committed Port7.lean byte-identical to wire/Port7w.lean; recompiled from the worktree (exit 0, 2.66 GiB).
- Standalone P7geo (upstream/P7geoStandalone.lean): V, imports only L_gct_215. No posted gap matches (only L-gct-219, imports Defs only). Maintainer question drafted, not sent.
- P7aCs: QEX (rank model p7acs_model.py: cross pair r = 4 is consistent with all bounds in scope).
- P7aAk ker-0: no dimension count; CAS route via surjectivity + general P7gW. Kernel-1 not started.

## Checkpoint 15:39 CET (P7aAk kernel-0: E)
- ak0/: W0 ≅ ℂ^4 via y; s, a, b linear in y (12 unknowns + w). T reduces to the G3 equalities on columns 0..3. Singular slimgb over ℚ gives GB = 1 for patterns P1/P2/P3; lift certificates checked in sympy (4/4/8 generators, cofactor degree ≤ 1, w-free). Proper subsets of pairs are consistent (control).
- Lean for the kernel-0 branch: moderate (needs the by_cases restructure, a general G-difference lemma, coefficient extraction); not attempted. Kernel-1 not started; P7aCs not revisited.

## Checkpoint 16:02 CET (P7aAk kernel-1: E; P7aAk overall E)
- ak1/: W ∩ ker f = <r>, y of rank 3 with hyperplane image (charts m), r normalised (charts n), 3 patterns: 36 systems, 14 unknowns + w. slimgb gives GB = 1 for all; lift certificates checked in sympy (≤ 19 cofactors, degree ≤ 8). Controls on 4 charts: proper subsets consistent; P1 needs r.
- Extra-vector input not needed (it would only add generators). P7aAk holds at E from its own hypotheses. Lean: kernel-0 small, kernel-1 larger (look for a chart-free form first).

## Checkpoint 16:53 CET (5 Dec 2026): P7aCs, level-extension test (port/r0/xsl5/cs/)
- Goal restated: P7aCs's only sorry is `2 ≤ finrank E`, E = K ⊓ ker(aV·0), K = W ⊓ ker aK{3,4}. Counting gives dim E ≥ dim K − 1, so the only failing configuration is the GAP: dim K = 2 and dim E = 1 (r{3,4} = 3, K ⊄ W0 := W ⊓ ker aV·0).
- At the call site in P7sV (branch B = {0,1,2}), U L' i = U_η with η = (0,0,0,1,1) exactly (u = 3, 1 ∈ eQ U, constancy on B, e3 − e4 ∈ U).
- Layer A (cs.py, cs_run.py): the gap parametrised (W0 = <e, vs, g1, g2>, charts: x(e)_k = 1, pivots (c; a, b) on the cols-3,4 coordinates, 6 orbit reps under S3(rows) × S2(cols 3,4)), plus every U-condition on W (aV, q, G constant on P and on Q) and F. Singular slimgb over Q, 18 systems, 14 unknowns + w, 65 eqs: 9 UNIT and 9 dim 0. So the U-conditions alone do NOT exclude the gap. Rational point (www chart, facstd): e = Fourier (1,1,1); vs: aA = 1 on cols 3,4; g: aA(1,3) = aA(1,4) = 1; f: aA(2,3) = aA(0,4) = 1.
- Layer B (csB.py): the 9 consistent charts plus a level L over them (i = 0): L = rowZ U_η + 4 lifts, bottom v0_k + λ_k·1, row 0 = p_k e0 + q_k e3; cW = pQ = pR = yW = 0 identically on L. 26 unknowns + w, 65 + 134 eqs. Running; the first 4 are UNIT (272–369 s each).
- Bugs found on the way: Singular reads `w^2/3` as the exponent 2/3, so denominators are now cleared before serialising; variables are renamed to v1..vn.

## Checkpoint 17:38 CET (5 Dec 2026): P7aCs pass finished (port/r0/xsl5/cs/)
- Layer B: all 9 layer-A-consistent charts are UNIT (runB0/1.log, 16:34–17:06 CET, peak 0.44 GiB). No level extension exists, so the gap (dim K = 2, dim E = 1) is excluded at E.
- Certificate (csE.py): level forms only, 8 generators, degree ≤ 5, verified = 1 in sympy. Controls: dropping pQ → consistent (dim 0 with layer A, dim 2 without it); layer A alone is consistent.
- SubLevel lemma (csF/csF2/csG): rowZ U_η + lift(e ∈ E \ 0) + lift(k ∈ K, aV k 0 ≠ 0) is never level-null. 3 charts UNIT, 3 certificates verified (8 / 22 / 16 generators).
- P7aCs′ = P7aCs + U_η ⊆ U L i (the call site has it). Lean via the her_t template; moderate, not started.
- Unresolved / not results: pQ-only on the full chart timed out (300 s, killed).
- Ledger: 8 rows inserted before 'perm-pencil' (backup: cs/port-audit.before-cs.md).

## Checkpoint 18:30 CET (5 Dec 2026): SubLevel Lean prep (port/cs7/)
- Scratch dir port/cs7/. Worktree wt-p7geo at 5afafef9: gct219/port/Port7.lean is byte-identical to port/wire/Port7w.lean (real import; L_gct_215 olean present). P7aCs = Port7w line 1029, sorry at 1043; P7sV sorry at 1279 (old 482).
- sub_cas.py: chart-free SubLevel generators. Lift T1 of e (row 0 = (p1,0,0,q1,0), bottom e − d1), lift T2 of k (κ = aV k 0 = 1, bottom k − d2). M = αT1 + βT2 at (α,β) ∈ {(1,0),(0,1),(1,1),(1,−1),(1,2)}; cW, pQ, pR, yW of M; Q1/R1/Y1(u_m, M) for the U_η basis. Level forms are affine in row 0, so polar gives everything. 40 generators, max 2724 terms.
- c0,c1,c2 symbolic: slimgb TIMED OUT at 700 s (not a result). Fixed patterns, ω symbolic (sub_pat.py): www gives x_j^3 ∈ I (1 s); wwW gives x_j ∈ I (6 s). Lean then needs 4 pattern cores: www, wwW, wWw, Www; the other 4 patterns follow with ω' = −1 − ω.
- sub_min.py (greedy generator minimisation): killed after 23 min (trials time out). Not a result.
- sub_lift.py (lift certificates per pattern and j): started 18:19, stdout lost; restarted with a log at 18:30.
- P7sV line 1279 diagnosis (from signatures): the goal is r{0,1,2} + r{3,4} ≤ dim W = 5, with r{0,1,2} ≤ 3 (by_contra) and r{3,4} ≤ 3 (w). At dim 8 this was 3 + 3 ≤ 6; at dim 7 it is the same counting drop. New math, not bookkeeping.
- 18:43 CET: port/cs7/Port7c.lean (mk_port.py + cores_stub.lean) compiles, exit 0, peak anon 2.85 GiB. P7sub (geometric SubLevel: scale k, coordinates, decompI, move to row 0, row-0 gauge, polar/cT → Br.LN on MS), the P7aCs′ fill (dim E < 2 ⇒ P7sub) and the call-site hU (eQ eQ U = U, as in P7pN) are all done. Only the 4 algebraic cores subCore_{www,wwW,wWw,Www} are sorry stubs. P7pN: 3 std axioms.
- sub_lift.py with all 41 un-normalised generators: lifts time out (300 s each). Killed; not a result. New route (sub_chart.py): α/β-coefficient generators (homogeneous in the e-lift variables), lift 1 in the chart x_k = 1, homogenise to x_k^N, and express the coefficients via the 5 evaluation points.
- 18:54 CET checkpoint. Port7c.checkpoint.lean / c3.checkpoint.out saved (exit 0, peak anon 2.85 GiB). The plumbing is complete; the 4 cores are stubs.
- Certificate routes for the cores: chart-free timed out (not a result); k-coordinates too big (804–8855 terms). csF coordinates are small: ≤ 1.3k term-products on www k=0/1/2, wwW k=1/2, Www k=0, and the rest are column-permuted copies.
- Next: re-express Br.MS in csF coordinates (e' with x_k = 1; vs = −3k − (2/3)·1 + s·e'). P7sub gets a chart split on k (x_k ≠ 0). Generate the 12 cores: evaluation-expansion lemmas plus linear_combination with the (permuted) certificates. Not started.
- P7sV line 1279 (old 482): new math, not bookkeeping (see ledger).
- Ledger: 4 rows inserted before 'perm-pencil'.

## Checkpoint 18:57 CET (5 Dec 2026): P7sV line-482 CAS check (port/r0/xsl5/cs/csL*.py)
- Gap restated: branch B = {0,1,2}, U = U_η (η = (0,0,0,1,1)), dim W = 5, 1 ∈ W, r{3,4} ≤ 3, r{0,1,2} ≤ 3 (by_contra). The sorry needs r{0,1,2} + r{3,4} ≤ 5, so the gap is r{0,1,2} = r{3,4} = 3. In scope: G, q (oM) and aV (level + polar) constant on P and on Q. F is NOT in scope (P7qR needs n). iY: indicator of cols 3,4 ∉ W.
- aA coordinates: Ŵ = A ⊕ B ⊕ <J>, A = Ŵ ∩ ker π_Q (dim 2, cols 0..2), B = Ŵ ∩ ker π_P (dim 2, cols 3,4), J_P ∉ A ⟺ iY. All U-conditions reduce to conditions on v0 ∈ A ⊕ B: aV, e2 (q) and S1/Q2/G3 of cQ(v0) constant per class.
- Layer A: charts = echelon pivots of (A1, A2) on the 9 P positions and of (B1, B2) on the 6 Q positions, orbit reps under S3(rows) × S3(P cols) × S2(Q cols).

## 19:01 CET checkpoint — line-482 layer A (running)
- csL.py shards 0/1 running (timeout 3000, rsswd). Results so far (W-only, no non-degeneracy imposed): all consistent, dim 2–4; none UNIT.
- Layer A without iY is not decisive: components may be degenerate (J_P∈A or J_Q∈B, i.e. r{0,1,2}<3 or r{3,4}<3).
- Next: csL2.py = same system saturated by N_A=(J_P−A1−A2 off pivots), N_B=(J_Q−B1−B2 off pivots) (elim.lib sat) → dim / UNIT; then layer B (csB template).

## 19:09 CET checkpoint — line-482
- csL.py (unsaturated) stopped: all consistent dim 2–4, one TIMEOUT (not decisive; degenerate W allowed).
- csL2.py (saturated by iY/rank conditions, shard 0 running): (00,01|03,04) dim 0; (00,01|03,14) dim 0; (00,01|13,23) UNIT; (00,10|03,04) dim 4; (00,10|03,14) dim 4. So layer A + non-degeneracy is CONSISTENT on some charts (as in P7aCs).
- csLB.py written (layer B: L = rowZ U_η + 4 lifts, level cW/pQ/pR/yW coefficients in (m,n,mu), + layer A eqs, saturated by N_A,N_B). 144 level eqs on chart 0. Shard 0/2 running (to 600/chart). Shard 1 starts when csL2 shard 0 ends.

## 19:35 CET checkpoint — line-482 layer B running
- csLB.py restructured: J = sat(layerA, N_A, N_B) first, then + level eqs, slimgb, then sat again. 2 shards (to 600/chart, rsswd).
- Layer B so far: (00,01|03,04) UNIT; (00,01|03,14) UNIT; (00,01|13,23) UNIT (already at layer A sat); (00,10|03,04) UNIT. Hard chart (00,01|03,13) (layer A TIMEOUT earlier) in progress on shard 1.
- csL2 (layer A + non-degeneracy) partial: dim 0, dim 0, UNIT, dim 4, dim 4, dim 4, dim 4 → layer A alone consistent; level supplies the exclusion (same pattern as P7aCs).

## 19:46 CET checkpoint — layer B progress
- UNIT so far: (00,01|03,04) (00,01|03,14) (00,01|13,23) (00,10|03,04) (00,10|03,14) (00,10|03,24) (00,11|03,04) (00,01|13,14) (00,01|13,24) (00,10|03,13). TIMEOUT (T, not a result): (00,01|03,13) — split script csLBs.py ready (Rabinowitsch sub-charts), to run after shards end.
- 19:59 CET: + (00,10|03,23) UNIT, (00,10|23,24) UNIT. 2nd TIMEOUT (T): rep14 (00,11|03,14). Remaining: 13,15,16,17. csLBc.py (certs/controls per Rabinowitsch sub-chart, B-only default) ready.
- 20:17 CET: csLB.py both shards DONE: 15/18 UNIT, 3 TIMEOUT (T): rep1 (00,01|03,13), rep13 (00,11|03,13), rep14 (00,11|03,14).
  rep1 Rabinowitsch split (z1*NA_i=1, z2*NB_j=1, A+B eqs): every NB0/NB1/NB3 sub-chart UNIT (≤1s); NB2 (c_23+d_23≠1) TIMEOUT 180s for NA0..2.
  Now: csLBs.py with disjoint refinement (in NA_i≠0, add NB_l=0 for UNIT l) on rep1 and rep13.
- 20:35 CET: rep1 (00,01|03,13) DECIDED: 21 direct sub-charts UNIT + 7 NB2 sub-charts UNIT under disjoint refinement (28/28). rep13 in progress (all UNIT so far), rep14 started.
- 20:48 CET: rep13 (00,11|03,13) DECIDED: 28 direct sub-charts UNIT + 4 NB2 via disjoint refinement (all UNIT). rep14: NA0..4 done all UNIT (NA4NB2 via disjoint), NA5,6 running.
  Controls rep0 sub-chart (NA0,NB0), level eqs only (layer A dropped): UNIT 0s; −yW T; −pR T; −pQ T (timeouts = T, not results); −cW UNIT; −ND (no non-degeneracy) UNIT 4s (!) → need positive control for encoding: ctl2.py (sub-L with subsets of lifts) queued. Cert (lift, B-only, rep0 (0,0)) running.
- 20:57 CET: rep14 (00,11|03,14) DECIDED (all sub-charts UNIT; NA4/5 NB2 and NA6 NB3 via disjoint). ⇒ LAYER B: 18/18 charts UNIT (15 direct csLB, 3 via csLBs split). Exact over ℚ (slimgb).
  Cert rep0 (0,0) full 146-gen lift: TIMEOUT 300s (T). Positive-control point search (1 lift, ints {0,±1,2}): none found. Running: ctl2 sub-L subsets (size 3,2; noND; 150s) and size-1 (600s).
## 21:20 CET checkpoint — line-482 verdict E (layer B 18/18 UNIT)
- Ledger rows added (6) before perm-pencil; backup port/r0/xsl5/cs/port-audit.before-L482.md.
- Controls: only trivial {cW}+ND non-unit; non-trivial proper subsets all T. Cert liftstd-slimgb rep0 (0,0) running (to 600).
- 21:22 CET: cert liftstd-slimgb T 600s. Watchdog gap found: inner timeout setpgid → Singular children unwatched (peaks seen ≤1.67 GB). Fixed: timeout --foreground in all csL*/ctl2 scripts. Nothing running. Ledger final for this pass.
- 21:25 CET: csM.py (rep0, {pQ,pR,yW}, linear-elimination coordinates, cert+controls) running, rsswd + timeout --foreground.
- 21:48 CET: csM reduced (6 aV-type vars eliminated, denominators cleared): {pQ,pR,yW} noND T 300s; +ND UNIT 1s; liftstd cert running (900s). csMmin.py greedy subset + cert running.
- 22:13 CET: status: csMmin greedy subset = 19 gens (pR 8, yW 11, no pQ), UNIT w/ ND; its liftstd cert WATCHDOG-KILLED (4.26 GB, 21:54) = T. Full 124-gen liftstd cert T 984s (~3.6 GB). Control w/o yW T 240s.
- 22:22 CET: csMmin2 low-degree-first minimal subset: 30 gens (pQ 10, pR 8, yW 12), max deg 3, max 56 terms; UNIT w/ ND. Controls (minus one gen, 120s) + liftstd cert (900s) running.
## 22:49 CET checkpoint — line-482 certificate pass closed: cert T (124 gens 984s/3.6GB; 19-gen watchdog kill 4.26GB; 30-gen deg≤3 T 1009s/1.5GB). Controls non-trivial T. 4 ledger rows added. Nothing running.
## 22:50 CET — line 482 vs P7sub (time-box 45 min)
- Paper: P7sub needs hyp l (Fourier on cols 0..2), produced only by P7qR from n: 4 ≤ r{0,1,2}; line 1279 is inside by_contra G: r{0,1,2} ≤ 3 → l NOT in scope. K = W ⊓ ker aK{3,4} = A (dim 2, since J_Q ∉ B); pair exists iff aV(·,0) ≢ 0 on A.
- csP.py running: P1 = 'no pair' + layer A + rank3 per chart; P2 = rational non-degenerate layer-A point (rational ⇒ l fails).
- 22:56 CET: DONE. No reduction to P7sub (l out of scope at 1279; pair not forced on 11/18 charts; rational witness rep6 verified exactly in csP3.py). 4 ledger rows added. Nothing running.

## 23:01 CET — P7aAk kernel-0 in Lean (scratch port/ak7/)
- Plan: by_cases W⊓ker f = ⊥; ⊥ branch: a4 by counting; preimages z_k of (0,e_k); general G-difference lemma P7gV (P7gW without Y=0/S0=S1); point-form certificate (ak0pt.py) → linear_combination. Kernel-1 branch keeps old code with the a4 sorry (line-1182 sorry replaced by the case hyp).
- 23:07 CET: ak0pt2.py point-form certs verified in sympy (P1 13 pts const cof; P2 12 pts const; P3 27 pts deg≤1, 33 terms). mk_ak.py → port/ak7/Port7a.lean (P7dP/P7dk/P7gV + by_cases K0 restructure). Compile c1 running.
- 23:12 CET: c1 failed (heartbeats in P7aAk; P7gV/P7dk OK). Restructured: pure cores P7akC1-3 (per-instance expansion j_k, set_option maxHeartbeats), P7aAk maxHeartbeats 1e6. c2 compiling.

## 23:21 CET checkpoint (P7aAk kernel-0, Lean)
- c2 (restructured Port7a): WATCHDOG KILL, RssAnon 4.22 GB, no messages.
- Diagnosis: T2 (full file, core bodies sorried) compiles clean, peak anon 2.96 GB, NO errors -> the whole P7aAk glue
  (K0 split, rank-nullity a4, preimages, HP via P7gV x3 per pattern) elaborates. P7gV axioms = 3 standard.
- T1 (cores only): peak anon 4.16 GB, plus Type-mismatch errors: instances with zero expansion were emitted as `(0)=0` (Nat).
- Fix (mk_ak2.py): one small lemma P7akC{n}i{m} per point instance (hyp = HP conjunct at the point, `unfold P7dP at h;linear_combination h`),
  zero instances dropped, cores just `have j:=lemma (HP pt).sel` + final linear_combination. Identity Σcof*ex+cofB*Q=1 re-asserted in sympy at generation.
- Launched 23:21: T1b.lean (cores only) and Port7a.lean (c3), both under rsswd 4 GiB, timeout 770.
- 23:24 T1b clean (3.50 GB). c3 (single file) WATCHDOG KILL 4.25 GB -> cores moved to scratch module ak7/olean/AkCores.{lean,olean} (lake env lean -R ak7/olean -o ...), Port7a4.lean imports it (LEAN_PATH=$LEAN_PATH:ak7/olean).
- 23:28 c4 Port7a4: clean, 3.01 GB. Axioms P7aAk: +sorryAx (kernel-1 a4 only), P7gV: 3 std. Sorries: 3 real (P7aCs, kernel-1 a4, P7sV vZ).
- 23:29 c5 control Port7a5 (P7aAk0 with hyp K ⇒ kernel-1 absurd): P7aAk0 axioms = 3 std -> kernel-0 V. Ledger rows added (4 rows, DECISIVE 23:29).
- Step 2 (cs7 SubLevel cores) NOT started.

## 23:50 CET checkpoint: SubLevel cores in csF coordinates (port/cs7/f/)
- model.py: Lean-faithful model of Br.LN(Br.MSF …): MSF = a0•liftM (p0,0,0,q0,0) (cQm aE) l0 + a1•liftM (p1,0,0,q1,0) (cQm aS) l1,
  aE = Fourier(e) with e_k = 1, aS = Fourier(s) on cols 0..2 with s_k = 0 and aA = 1 on cols 3,4 (vs = −3k₁ − (2/3)·1 + s·e′, s = 3y_k − 1).
  Generators = (a0,a1)-coefficients of the 13 LN components (cW,pQ,pR,yW, Q1/R1/Y1 × uB), reduced mod w²+w+1.
- lift.py (Singular lift, sympy-checked): all 12 (pattern, chart) certificates exact. Products Σ|mult|·|gen|:
  www 542/610/610; wwW 751/2474/1304; Www 1223/781/(5281 direct); wWw (5222)/(23325)/676.
- assemble.py: swap(1,2) renaming (fixes gauge col 0): wWw0←wwW0, wWw1←wwW2, Www2←Www1; all 12 re-verified exactly against the target generators -> certs12.pkl, max 2474 products (wwW1; can use wWw2 676 by swap).

## 00:22 CET checkpoint (RGR, P7aCs via SubLevel cores)
- RED done: merged scratch port/m7/Port7m_red.lean (mk_merge.py red; base ak7/Port7a4 + cs7 plumbing, imports AkCores + SubDefs).
  Restated 4 stubs subCore_{www,wwW,wWw,Www} in csF coordinates: (hk : (e0=1∧s0=0)∨(e1=1∧s1=0)∨(e2=1∧s2=0)) (H : ∀ a0 a1, LN (MSF c e s l0 l1 p0 q0 p1 q1 a0 a1)) : False.
  New P7sub: chart on X_k ≠ 0, e' = X_k⁻¹•e, vs = −3k₁ − (2/3)•1 + (3Y_k−1)•e', lifts, MSF = a0•M0F + a1•M1F. Elaborates, exit 0, 3.06 GB.
  Sorry decls: 4 stubs + P7aAk (kernel-1) + P7sV. P7aCs/P7sub/subCoreAll: sorryAx only via stubs.
- Statements vs CAS: each (pattern, chart) system is UNIT (certs12.pkl exact) -> no QEX.
- Naive Lean point evaluation: T1 (2 lemmas) OOM 4.2 GB at 477 s; generic cW/pQ/pR polarisation file 3.6 GB -> split into module chain
  cs7/f/olean: SubDefs (defs, M0F/M1F_zero/succ) -> SubG1 (cW,pQ,Q1) -> SubG2 (pR) -> SubG3 (yW) -> SubG4 (R1) -> SubG5 (Y1) -> SubC_<tag> (ev lemmas + core) x12 -> SubCores (stubs).
- 00:22 build.sh chain started.
- 00:31–00:44 GREEN Lean: SubDefs + SubG1..5 built (peaks 0.35/0.68/3.47/2.98/1.08/1.39 GB). SubC_www0/wwW1 (all ev lemmas in one module) killed at 4.25–4.31 GB (T):
  memory accumulates across ev lemmas (single ev lemma: Y10_1 1.79 GB, pR_0 0.67 GB peak). grind instead of ring: also 4.26 GB (T).
  Fix: one SubE_<tag>_<n> module per ≤20k-product group of ev lemmas (est3.py), core module imports them. wwW1 cert now from wWw2 by swap(1,2).
- 01:08 CET: SubE modules building in sorted order (Www*, wWw* done, all errors=0, max anon 2.31 GB); www*/wwW* SubE next, then SubC x12, SubCores. Merged green file m7/Port7m_green.lean generated (3 sorry tokens: kernel-1 a4 comment+sorry, P7sV vZ).
## 01:22 CET checkpoint (GREEN modules done)
- All SubE modules built errors=0 (max RssAnon 2.31 GB). SubC×12: 11 ok first pass (RssAnon 0.60–1.46 GB, 10–79 s);
  SubC_wWw2 failed only on duplicated `end Br/end ns` trailer (generator bug: last section carried global FTR).
  Fixed mksub2.py (strip FTR from last coretxt) + file; rebuilt SubC_wWw2 rc=0 16s 0.96 GB.
- SubCores rc=0 7s 0.30 GB: subCore_www/wwW/wWw/Www depend on [propext, Classical.choice, Quot.sound] → V.
- Running: m7/Port7m_green.lean (rsswd 4GiB, 770s) + determinism regen in cs7/fdet.
- 01:26 CET: Port7m_green.lean (1529 lines, 173 kB; imports AkCores + SubCores) exit 0, peak RssAnon 3.07 GB, 0 errors.
  #print axioms: P7aCs, P7sub, Br.subCoreAll, P7gV, P7pN, P7geo = [propext, Classical.choice, Quot.sound] (V).
  P7aAk, P7sV keep sorryAx. Sorry decls = 2 (l.1302 P7aAk kernel-1 a4; l.1469 P7sV `vZ … sorry`, = old 1279).
- REFACTOR: regen in cs7/fdet (venv python mksub2.py '' + mktop.py, fixed generator) → 77 files byte-identical to cs7/f/olean
  (SubDefs, SubG1..5, 57 SubE, 12 SubC, SubCores, mods.json). Main file 3.07 GB < 4 GiB. Ledger rows written 01:3x.

## 02:00 CET checkpoint (RGR rung 2: P7aAk kernel-1 a4 sorry)
- Finding: the old kernel-1 `a4 : (W L i).map f = ⊤` is FALSE in kernel 1 (rank–nullity: dim map = 4 < 5). Branch replaced wholesale
  (m7/Port7m_k1.lean from Port7m_green; Port7m_green untouched): φ ≠ 0 with W.map f = ker φ (exists_le_ker_of_lt_top + finrank),
  φ(1,0)=0 via 1∈W (f 1 = (−3/2,0)), chart m with φ(0,e_m)≠0, preimages z_i of (0, e_{fr m i} − p_{fr m i}/p_m e_m); r-charts nested
  (ar≠0 → ar=1 | ar=0,sr=1 | ar=sr=0,br=1); T applied to la•1 + Σ t_i z_i + mu•r' (la gives the S1/Q2 parts) → HP (K1HP_P1/2/3).
- k1/model.py Lean-faithful (P7dP from AkCores, P7gV centring); coeffs: 25 nonzero (la,t,mu)-cubic coefficients per pair.
- CAS cross-check: all 36 ak1 charts: ℚ(ω)-span of Lean coefficients == span of ak1_eqs generators (rank test) → EQUAL 36/36; GB={1}, no QEX.
- Lifts (Singular, ℚ): plain 36/36 exact; nested r-charts much smaller for P2/P3 (14026 → 298 products). Per core min chosen; max 9809.
- Reduction: m-orbits under column perms (36→15) possible via τ relabelling, not used: cores are cheap after nesting.
- Lean: first design (expanded point lemmas, generic Y) hit maxRecDepth/elaboration cost (1 lemma 293 s, 3.0 GB) → dropped;
  now one module per core: subst chart, unfold HP, ≤24 point instances, k_α by linear_combination, final cert. Probing.
- 02:38 CET: one-module-per-core with point instances inline: K1C_P1_00 OOM 4.21 GB (T, 235 s). Fix: k1dP (P7dP as P7dd∘P7kJ
  factored, 6 products instead of ~60 monomials) + point lemmas K1q_* in separate K1X_<core>_<g> modules (≤1200 literal terms/module),
  core module only does k_α + cert. K1X_P1_00_0..2 ok (2.02/1.98/0.78 GB), K1C_P1_00 ok 94 s 3.38 GB (max cert, 9809 products).
- RED: m7/Port7m_k1red.lean (K1Defs + 36 sorry stubs K1C_<pat>_<m><n>) exit 0, 0 errors, 3.84 GB; P7aAk sorryAx only via stubs;
  37 sorry decls (36 stubs + P7sV). Fixes on the way: name clash h1/h2, φy fst, hy via div_mul_cancel₀, K1kJ (no ring in column proofs).
- 02:40 green.sh running (all K1X, K1C, K1Cores), then Port7m_k1.lean.
- 03:23 CET GREEN done: 87/87 k1 modules errors=0 (max 3.76 GB). Port7m_k1.lean exit 0, 0 errors, 3.87 GB;
  #print axioms P7aAk = [propext, Classical.choice, Quot.sound]. Sorry count 1 (P7sV l.1610). REFACTOR: k1det regen 89/89 + 2 main
  files byte-identical. Ledger rows written (RED, certs, T attempts, build, REFACTOR, DECISIVE). Port7m_green untouched (00:58 mtime).

## Rung 4 — line 482 (P7sV), RGR (from 06:12 CET)
- 06:20 CET Step 0 V: m7/mksplit.py splits Port7m_k1.lean -> m7/olean/P7mS1 (898 l), P7mS2 (402), P7mS3 (259, P7aAk) + thin
  m7/Port7m_s.lean (86 l). build_m7.sh under rsswd/timeout: S1 2.71 GB 159 s, S2 0.68 GB, S3 1.56 GB, main 0.35 GB (was 3.87 GB).
  Axioms clean for P7pN/P7geo/her_11111/P7aCs/P7sub/subCoreAll/P7aAk/P7gV; P7sV sorryAx (l.482 only). mksplit regen byte-identical.
- 06:22 CET RED: l482/mkl482.py -> l482/olean/L482Defs (V482, M482, LA482; LN from SubDefs), L482Stubs (15 chart stubs + 3 hard
  orbits (reps 1,13,14) as 28 Rabinowitsch sub-chart stubs each, chart lemma proved from them by fin_cases), m7/Port7m_r.lean
  (P7gap pinned with all call-site hyps, P7l482 wired into P7sV). All compile (0.26/0.49/0.36 GB). Cross-check crossl482.py running
  (chart 0: layer A span 56=56=56, level 144=144=144 MATCH).
- 06:23 CET GREEN probe pa: rep0, no ND, {cW,pQ,pR,yW}, 10 linear vars eliminated (incl. lam0..3 via cW), liftstd slimgb, 1100 s.
- 06:24–07:13 CET GREEN batch (rep0 only, rsswd 4 GiB, timeout --foreground), all certificates T / none:
  pa: noND {cW,pQ,pR,yW}, 10 linear elims (lam0..3 via cW, a_10,a_02,b_02,b_10,c_13,d_13), 122 gens, liftstd slimgb: T 1223 s, 4.02 GB.
  pb: same + degBound 4 (slimgb reaches {1} at degBound 4 in 12 s): liftstd killed by me at 431 s, 2.6 GB and rising (T).
  staged: degBound-3 slimgb gives linear a_20-a_21+b_20-b_21; its liftstd cert = 11 gens, 134 terms, deg 2 (Singular CHK, 150 s, 1.65 GB);
   after eliminating a_20, no further linear element; {1} only at degBound 4 (no fine-grained chain).
  pc: ND(0,0) + elims, slimgb {1} at degBound 3 in 1 s, but liftstd at degBound 3 returns non-unit (196 s, 1.86 GB).
  [CORRECTION 07:56 CET] pc's non-unit G[1] is an incomplete degBound-3 lift, not evidence of solutions. The noND set {cW,pQ,pR,yW}
  (csLBc_eqs0.pkl, 10 elims + a_20) IS unit, slimgb {1} at degBound 4 in 12–13 s (p5.out, pb): E, and chart 0 needs no rank condition.
  Macaulay (flint, exact): degree 3, original coords + ND, 9135x8319: no certificate (91 s, 1.29 GB); degree 3 in elim coords
   (3521x587): none. Degree 4 Macaulay ~27k rows x ~10k cols dense: not attempted (over budget).
  Stopped GREEN per brief.
- 07:27 CET crossl482 18/18 MATCH (layer A ranks 56 on charts 0,3,6,11,12,17 = Q pivots in one row, 57 on the other 12; same in Lean and CAS;
  layer B 144 everywhere). subcross.py: 84/84 S482 leaves match the CAS sub-charts (NA/NB exact, index map), 0 QEX.
  L482Stubs rebuilt with 3 sorry-free glue lemmas G482_* (axioms clean); 99 sorry leaves (15 C482 + 84 S482), map in l482/stubmap.json.
  Pivot table rep0: a_10 −1, a_02 1, lam0 15, b_02 1, b_10 −1, c_13 −1, lam2 15, d_13 −1, lam1 15, lam3 15, (staged) a_20 1 — all const.
- 07:30 CET STOP GREEN (brief: certificates keep blowing up on the easiest chart). Ledger rows + DECISIVE written. Plain charts not started,
  hard orbits held. Nothing running.
- 07:59–08:15 CET trace replay chart 0 (l482/tr.py; same 144 gens = csLBc_eqs0 cW 4 + pQ 16 + pR 41 + yW 83 [the "146" in the brief = these
  + the 2 ND gens of the ND runs; the noND set is 144], same 10 sympy constant-pivot elims, a_20 via the degBound-3 slimgb element, NO simplify
  so indices are kept, degBound 4):
  lin stage: liftstd(slimgb) degBound 3 → 4050·(a_20−a_21+b_20−b_21) with cofactors written to tr_lin.txt, 185 s, 1.65 GB.
  main stage: liftstd(slimgb) degBound 4 on J11: WATCHDOG KILL at 4.25 GB, ~14 min (T). bs.py (back-substitution to the original
  gens + sympy check) is written but has nothing to run on.
  Trace evidence (option(prot)): plain slimgb on the same J11 does the whole run — counter 10428, NF 1569, product criterion 317629 —
  in 9 s at 155 MB maxmem → {1}. The identical liftstd run (tracking module) reached counter ~8.5k (same degree-4 blocks) in 300 s at
  2.64 GB, then was killed at 4.25 GB in the full run. Ideal membership is cheap; COFACTOR EXTRACTION is the bottleneck (tracking-module
  growth, roughly ×30 time and ×17–27 memory over the same reductions).
- 08:20–08:28 CET representativeness (probe5, noND {cW,pQ,pR,yW}, constant-pivot elims, degBound slimgb):
  chart 13: 10 constant pivots (a_01 1, b_01 1, b_02 1, lam1 15, c_04 1, lam2 15, d_04 1, lam3 15, a_02 1, lam0 15); no {1} at degBound 3
  or 4, degBound 5 T at 300 s (1.44 GB). chart 14: 10 constant pivots (a_01, b_01, b_02, c_04, d_04, a_02 coeff 1; lam0..3 coeff 15);
  no {1} at 3, degBound 4 T at 300 s (1.95 GB). Sub-chart (0,0) with Rabinowitsch z·N−1: {1} at degBound 4 in 1 s for both (0.09 GB).
  So chart 0 is NOT representative: the hard orbits need the rank (ND) hypothesis.
- 08:30 CET leaf audit (E, pending a certificate). Leaf hyps: hp (pivots), hA (layer A), hB (LN level: cW,pQ,pR,yW + Q1/R1/Y1 vs uB = μ-coeffs),
  hNA/hNB (rank 3). Chart 0: {1} from hp + hB alone → hA, hNA, hNB unused for False (chart 0's leaf can be stated without them, E).
  Charts 13/14: hp + hB alone not shown unit (T); with one N_A, N_B Rabinowitsch pair unit → hNA/hNB used there.
  The nonvanishing hyps are not only for the chart decomposition on the hard orbits.
- 08:30 CET rank bridge, written only (which theorem gets certified):
  call site (P7sV, branch B={0,1,2}): hL: aD L', aX L'=7, u L' i=3, J: e3−e4∈U, t: eQ(U) const on {0,1,2}, dim W=5, rA=r{0,1,2}=3, rB=r{3,4}=3.
  (i) U = U_η: eQ(U) ⊆ {z0=z1=z2, z3=z4} (t, J) and dim eQ(U) = 5−u = 2 → equal. Consumes u, J, t. [unwritten; same argument as hU in P7sV]
  (ii) L' = rowZ U_η + 4 lifts (row 0 = p e0 + q e3, bottom cQ(v0)+λ·1): consumes aX=7, (i), hL's definition of the rows. hL also gives LN on
       every element of L' → hB (after interpolation in (m,n,μ)). [unwritten]
  (iii) W = ⟨1⟩ + bH-image: aA coordinates Ŵ = A ⊕ B ⊕ ⟨J⟩, dim A = dim B = 2 (ledger row 384). Consumes dim W=5, rA=3, rB=3.
       rank ≤ 3 (all 4×4 minors vanish) is consumed HERE: it makes the P-projection spanned by A1, A2, J_P, so the parametrization has
       no separate minor hypothesis. rank ≥ 3 (a 3×3 minor ≠ 0) ⟺ J_P ∉ span(A1,A2) ⟺ (chart-normalised, J_P has 1 at both pivots, so the
       only candidate is A1+A2) ∃ non-pivot p: 1 − A1 p − A2 p ≠ 0 = hNA; same for hNB. The bridge lemma "finrank = 3 → hNA" is the
       chart-specific form of the minor; it is not a different minor, but it has to be written. [unwritten]
  (iv) chart choice: a nonzero 2×2 minor of (A1,A2) at pivots (pa,pb) → normalise → hp; S3×S3×S2 to one of 18 orbit reps; needs
       invariance of LN/LA482 under the symmetry. [unwritten]
  (v) hA (layer A: aV, e2, S1/Q2/G3 of cQ(v0) constant on P and Q) from oM/t-type facts; not needed for chart 0, so it is extraneous there.
  → leaf (hp, hA, hB, hNA, hNB ⊢ False) → certificate (chart 0: hp + hB only; hard orbits: hp + hB + one N_A, N_B pair).
  Missing for V: everything in (i)–(iv) plus interpolation, and any cofactor certificate at all.

- 11:12 CET (resumed after interruption; t487u/t488u pass) CHECKPOINT cofactor run, chart 13 sub-chart (0,0), caps 1 GiB / 5 min, gens = csLBc cW4 pQ16 pR41 yW83 + z1*NA[0]-1 + z2*NB[0]-1 = 146, 36 vars, 10 constant-pivot elims (a_01 b_01 b_02 lam1 c_04 lam2 d_04 lam3 a_02 lam0), degBound 4, no simplify:
  plain slimgb (cof13_prot.out): {1}, 0.6 s wall, peak RssAnon 89 MB, Singular maxmem 28 MB, counter 8524, NF 1294.
  liftstd(slimgb) run 1 (cof13_cert.out, peak_cof13_cert.txt): WATCHDOG KILL peak RssAnon 1,125,476 kB at ~58 s.
  run 2 (same cap, Singular option(prot) streamed to cof13_cert2.log, peak_cof13_cert2.txt): KILL at RssAnon 1,136,480 kB, ~40 s from launch (10:14:03-10:14:43).
  Log: tracked slimgb phase completed (counter 25594, NF 1455, product criterion 0), then the lift/cofactor phase (progress counter started at 1136, 167 descending runs logged) was killed with the counter at 2. That counter is NOT a completion estimate: liftstd is nonlinear and its last reductions often spike, so no claim is made about how close it was. Reductions logged: slimgb counter 25594 (NF 1455) plus the lift-phase counters; no cofactors, no max degree/terms; bs13.py never got input.
  Ratios vs plain: time >= 40-58 s / 0.6 s = >= 67-97x; RSS >= 1.136 GB / 89 MB = >= 12.8x; vs Singular maxmem 28 MB: >= 40x. Chart 0 (J11, trace replay): ~30x time, ~17-27x memory.
  Verdict: RED / QEX for plain liftstd cofactor extraction (T at the 1 GiB cap; per owner, no retry under bigger caps). No evidence that finer charts help: two data points only (chart 0 ~30x/17-27x, chart 13 sub-chart >= 67-97x/>= 13x), and the chart 13 numbers are lower bounds (killed runs). No certificate, no sympy check was possible. Macaulay degree-4 sparse Q solve stays QUEUED, not run.
- 11:14–11:35 CET ITEM A, model non-degeneracy (t488u; l482/nd/*, caps 1 GiB / 5 min per run; the Lean model = crossl482.leanmodel, hp substituted, LN∘M482 = cW, pQ, pR, yW + Q1/R1/Y1 vs uB, coefficients in the lift parameters).
  Lifts = the 4 directions (m1,m2,n1,n2) of M482 = rowZ U_η (aX 3) + 4 lifts (aX 7). Dropping lift directions gives the same model for a smaller L (aX = 3 + #lifts).
  chart 0:  4 lifts (aX 7): slimgb {1} (4.8 s, 173 MB; nd482 c0full). 3 lifts (n2 := 0, aX 6): slimgb degBound 4 {1} (335 s, **this exceeded the 300 s cap: the timeout wrapper did not reach Singular, the run finished by itself; no peak recorded**); numeric: 216 Newton starts, best residual 0.97, no point.
            2 lifts (m2,n2 := 0): degBound 4 slimgb, 401 elements, no {1} at degree <= 4 (230 s, same overrun caveat; truncated, not a proof of non-unit). 1 lift (m2,n1,n2 := 0): complex point found, residual 3.3e-14 → mp refine 1e-59 (square Jacobian, quadratic): exact-ish witness, E.
            full slimgb (no degBound) on 1-, 2-, 3-lift sub-systems: killed at 1 GiB (data; no retry).
  charts 1, 3, 13, 17: 1 lift: point found (residual 7e-16..3e-14). charts 1, 13: 3 lifts (n2 := 0): slimgb with degBound 4 = a TRUNCATED basis (561 / 410 elements, deg(G[1]) = 1): NO {1} AT DEGREE <= 4 (6.8 s / 1.8 s, <0.1 GB); this does not show the system is non-unit; 2- and 3-lift numerics: no point from 100–300 random starts (best 0.08–0.9; Gauss-Newton on 32–76 equations in 17–27 unknowns is weak, inconclusive).
  VERDICT A: NOT a QEX, but also NOT a clean control. (1) The model is not unit by construction: every chart has a consistent 1-lift L (aX 4). (2) {1} appears for 3 lifts (aX 6) on chart 0 (a genuine {1}: valid as unit), and does NOT appear at degree <= 4 on charts 1, 13 (truncated basis: no information beyond degree 4). So the {1} of chart 0 comes from chart 0 (both pivot pairs in one row), not from the 4-lift parametrization over-constraining every chart. (3) I have no known-valid L with aX ≠ 7 and 3 lifts: no exact non-unit witness was found for aX 5 or 6 on any chart, so "model is satisfiable on a known non-degenerate L" is demonstrated only at aX 4 (numerically). NOTE (t490u): the charts 1/13 evidence is a degree-<=4 truncated basis, so it only says no {1} appears by degree 4; it is weaker than non-unit. This is E: it does not exclude over-constraint at 4 lifts (aX 7), only shows the unit-ness is chart-dependent. Next control if wanted: an exact point at 2–3 lifts on charts 1/13 (or the aX = 6 extremal L if known) before certifying any leaf.
- 11:35 CET ITEM B, Mathlib "local changes": pin fc4f59e5 (lake-manifest inputRev = HEAD). `git status` showed exactly 7 deleted tracked files, all under scripts/bench/build/ (README.md, fake-root/.gitignore, fake-root/bin/lean, lakeprof_measurements.py, lakeprof_report_template.html, lakeprof_report_upload.py, run; 363 deletions), no .lean file touched, no untracked files. Most likely cause: the box wipes folders named build (workspace rule), not a source edit (not verified). Incidental: no module imports scripts/. Restored with `git checkout -- scripts/bench/build` (to the pin) at ~11:01 and rebuilt L482Defs, L482Stubs, L482Bridge, Port7m_r on the clean pin: 0 errors, no "local changes" line in any .out, axioms identical. NOT yet re-run on the clean pin: P7mS1-3 and the ak7/cs7/k1 chain (built earlier under the warning; their imports contain no changed file, so the result cannot differ, but "V" waits for that rebuild). The restoration lives under .lake (untracked, outside git) and will be wiped again by the next box replacement.
- 11:55 CET leaf signatures (mkl482.py single source; regen of L482Defs/Stubs/Bridge/Port7m_r/stubmap byte-identical, L482Defs md5 05b383e3 = committed): all 15 plain leaves = hp, hA, hB, hNA/hNB (existential non-pivot form); all 84 sub-chart leaves = hp, hA, hB + explicit pair (the 3x3 minor at the sub-chart columns). Rule: full call-site supply so P7gap cannot change signatures; certificates may use subsets (chart 0: hp + hB only; hard sub-charts: hp + hB + pair, no hA). Build: first L482Stubs attempt failed (18 errors: `/-- chart orbit` doc-comments stacked before a doc-commented lemma; fixed by using a `/-!` module-doc for the chart header). Port7m_r elaborates 0.34 GB, 1 sorry (P7gap). G482 axioms clean.
- 11:55 CET rank bridge L482Bridge.lean (imported by Port7m_r): bridgeA, bridgeB, min3_eq: #print axioms = [propext, Classical.choice, Quot.sound] each, sorry-free. First attempt failed (omega could not see finrank_span_finset_le_card's Set.finrank form); fixed by stating hle at the Submodule.finrank form. `push_neg` replaced by `push Not` (deprecation). Chart form only; finrank = 3 itself and the leaf-to-P7gap wiring are still unwritten.
- 11:55 CET items C/D/E/F: paths relative to the file (PORT / BASH_SOURCE, LEANPROJ, SING env) in mkl482, mksplit, build.sh, build_m7.sh, crossl482, subcross, csL; regen byte-identical from wt-p7geo (md5 cd9e6858 Bridge, 05b383e3 Defs, 72b84f8f Stubs, 9c13456c Port7m_r, 8b900df3 stubmap; mksplit outputs identical). csLBc_eqs{0..17}.pkl -> .json (verify_json.py: 3888 polys, 0 mismatches vs pickles; old pickles saved outside git in port/pkl_old; csLBc.load prefers JSON). cof13/bs13/csLBc-cert/crossl482 now write JSON. build.sh/build_m7.sh error count = rc + grep -cE '^.*: error'. Ledger: failed first Port7m_r build row, Routes A/B defined (A = sparse modular deg-4 Macaulay with rational reconstruction, B = finer split along the deg-4 GB), wording row (P7gap wired into P7sV; 99 leaves NOT wired into P7gap; cross-check = Lean statements equal our CAS systems, not that M482/LA482 follow from the call site).
- 11:55 CET clean-pin rebuild of m7 chain after restoring mathlib scripts/bench/build: P7mS1 127 s 2.70 GB, P7mS2 16 s 0.68 GB, P7mS3 75 s 1.55 GB, Port7m_s 7 s 0.33 GB, 0 errors, no "local changes"; axioms unchanged. ak7/cs7/k1 prerequisite chain not rebuilt.
- QUEUED, NOT RUN (route A): degree-4 Macaulay matrix, sparse over Q (modular + rational reconstruction), for chart 13/14 sub-chart (0,0): unknowns = cofactor coefficients of the 146 gens (after the 10 constant-pivot eliminations) times monomials of degree <= 4 - deg g_i in 26 vars; target row = 1. Size is fixed by the degree bound; run only on explicit go, before re-cutting charts (route B). Chart 0: no further compute as a single chart.
- 12:03 CET (t490u) 4 GiB cofactor run, chart 13 sub-chart (0,0): RESULT = HARD WALL. Same input (l482/cof_13_00_cert.sing, md5 fdc650407d50c1c60dadca0c47707055, 428 KB, regenerated byte-identically by `cof13.py 13 0 0 cert 300 dump`), launched 12:00:23, `timeout -k 5 --foreground 1230 rsswd.sh peak_cof13_4g.txt bash -c "exec timeout -k 5 1200 Singular -q < cof_13_00_cert.sing > cof13_cert4g.log 2>&1"`, 1 other job running (crossl482). WATCHDOG KILL at 12:02:44 CET (wall 141 s): pid RssAnon 4,196,952 kB >= 4 GiB (peak VmRSS 4,207,848 kB). ps samples: 724 MB at 39 s CPU, 2.0 GB at 75 s, 3.45 GB at 119 s, kill at 141 s. No cof_13_00.txt written, so no cofactors, no max degree / term count, no back-substitution (bs13.py not run), no sympy check. Log (cof13_cert4g.log, 220 KB): tracked slimgb phase completed as before (counter 25594, NF 1455), lift-phase countdown 1135 -> 2, then the protocol printed `(S:1109)` followed by 723 '-' characters and the process was killed. The earlier 1 GiB logs ended at `[65535:12]` before the `(S:1109)` line, so the 4 GiB run got one phase further. I do not interpret the '-' count as a completion fraction (liftstd is nonlinear; meaning of the tokens not verified). Per owner: not above 4 GiB, no retry. RED / QEX, hard wall at 4 GiB (>= 47x the 89 MB plain peak, >= 235x time 0.6 s).
- 12:05 CET cofactor QEX reproducibility log (t490u 1). Exact Singular script (all runs): `ring R=0,(36 vars: a_01..a_22,b_01..b_22,c_04..d_24,lam0..lam3,p0..p3,q0..q3,z1,z2),dp; option(redSB); ideal J=<146 gens, sympy str, ** -> ^>; J=subst(J,v,expr) for the 10 constant-pivot eliminations in order a_01, b_01, b_02, lam1, c_04, lam2, d_04, lam3, a_02, lam0 (no simplify); int k; int n=ncols(J); degBound=4; int t0=timer; option(prot); matrix T; ideal G=liftstd(J,T,"slimgb"); option(noprot); ...` then, only if G[1] is a constant, write J[k] and T[k,1] to cof_13_00.txt. Singular 4.4.1 (x86_64-Linux, built Nov 30 2026), options at the liftstd call: prot redSB degBound redTail redThrough intStrategy (no timeout inside Singular except the outer `timeout`). Plain baseline = the same script with `ideal G=slimgb(J)` and option(prot) (cof13_prot.out). Input generation: cof13.py (md5 19b92ce6..., csLBc cW4 pQ16 pR41 yW83 from csLBc_eqs13 + z1*NA[0]-1 + z2*NB[0]-1; NA[0] = 1-a_02-b_02, NB[0] = 1-c_04-d_04 before elimination).
  Why 58 s vs 40 s: settings were identical (same script content, same options incl. option(prot) in BOTH; the md5 of the .sing used in run 2 equals what cof13.py regenerates). The 58 s of run 1 is the wall time of the whole python driver under the watchdog: python import + csLBc pickle load (0.6 s) + the sympy constant-pivot elimination loop (~20 s measured now, same machine load) + Singular; so Singular itself was ~38 s there, vs ~40 s in run 2 (run 2 started Singular directly from the dumped .sing; its time is from `date` stamps around the shell command and includes Singular parsing the 428 KB script). Both are within the +-5 s granularity of my stamps; no real discrepancy. Overhead from option(prot): protocol text is ~210-220 KB per run, written to a pipe (run 1, held by python) or a file (run 2/3): negligible next to 1 GB, and it is also on in the plain baseline. Watchdog: samples every 0.5 s, kill threshold 1,048,576 kB (1 GiB) of RssAnon; observed peaks 1,125,476 and 1,136,480 kB, i.e. 7-8% above the threshold = growth of ~80-90 MB between samples plus kill latency, consistent with the large single allocations in the lift phase. The runs died at the same stage (before the `(S:1109)` line), which is what the 4 GiB log shows lies after it. Run 1's Singular stdout was piped into python and lost with the kill; run 2 streamed it to cof13_cert2.log, which is why the reduction counts come from run 2.
- 12:10 CET item 5, Mathlib guard: port/mathlib_guard.sh (sourced by l482/build.sh, m7/build_m7.sh, cs7/f/build.sh, k1/build.sh, rebuild_chain.sh after `cd $LEANPROJ`): if `git -C <LEANPROJ>/.lake/packages/mathlib status --porcelain` shows deleted ` D scripts/bench/build/...` it restores exactly that folder with `git checkout -- scripts/bench/build` (stderr notice); then ANY other porcelain line (modified, deleted elsewhere, untracked) or HEAD != lake-manifest pin => message on stderr and exit 3 (the build does not start). Tested: clean pass, wipe -> auto-restore -> clean, stray Foo.lean -> FAIL. Cause of the wipe is most likely the box's "folders named build are wiped on box replacement" rule; mathlib is outside our repo, so the guard is the fix.
- 12:10 CET item 6, linter note (no change made): current warnings: L482Defs 0, L482Bridge 0, Port7m_r 1 (declaration uses sorry: P7gap), L482Stubs 99 x `declaration uses sorry` + 84 x style.nameCheck (the double underscore in S482_..__..). No unusedVariables warnings today ONLY because every leaf body is `sorry` (the linter skips them). Once a leaf is proved from a subset of (hp, hA, hB, hNA, hNB), each unused hypothesis will warn (chart 0 certificate: hA, hNA, hNB unused; hard sub-charts: hA unused), so per leaf either `_`-prefix the unused binder names (changes nothing for callers: signatures are positional) or add `set_option linter.unusedVariables false in` before the lemma; the nameCheck warnings need `set_option linter.style.nameCheck false` or a rename (not done; Lean build output only).
- PREPARED, NOT CREATED (no commit/push): commit (a) "build: repo-relative paths, Mathlib guard, error counting": l482/build.sh, m7/build_m7.sh, cs7/f/build.sh, k1/build.sh, mathlib_guard.sh, rebuild_chain.sh, mksplit.py, mkl482.py (paths only), csL.py (paths), rsswd scripts untouched. Commit (b) "review fixes (t488u/t490u)": L482Stubs.lean (doc-comments), L482Bridge.lean, Port7m_r.lean (import), mkl482.py (leaf signatures/bridge), csLBc_eqs*.json + csLBc.py loader + deletion of 18 csLBc_eqs*.pkl and cross_all.pkl (working-tree deletion only; history untouched), crossl482/subcross/cof13/bs13/verify_json, nd/*.py (+ .sh, .out; not the nd/LN_*.pkl scratch), updated .out/build.log files from the clean-pin rebuilds, notes.md, port-audit.md. Nothing staged.
- 12:12 CET item 8: crossl482 rerun on the JSON eqs finished: 18/18 MATCH, cross3.out byte-identical to cross.out (07:27); subcross.py 84/84 MATCH, 0 mismatches (subcross3.out; note subcross reads the Lean stub text and csL2.nondeg, not the eqs files). verify_json.py: 3888 polynomials, 0 mismatches against the old pickles.
- 12:12 CET chain rebuild started: port/rebuild_chain.sh (ak7 + cs7/f + k1, 165 modules, import-order levels, pairs, rsswd 4 GiB, 770 s each, log port/chain_rebuild.log with rc/errors/localchanges per module).
- 13:25 CET (t490u 4/8, t493u, t494u) done: prerequisite chain (165 modules) rebuilt clean on the restored pin, all rc=0, 0 errors, 0 local-changes lines, axiom lines identical to committed outputs; m7 + l482 chains re-run on top, unchanged. DegenCase.lean compiles (3 standard axioms), certificate exact (degen/check_degen.py). L482Part3.lean compiles (rc=0, 91 s, 3.86 GB; Elab.async false needed), 11 items sorry-free with 3 standard axioms, 7 sorries (aO_rowSwap, bH_rowSwap, P7gap_of_zero, U_eq, rowZ_mem, L_param, M482_reparamA), LN_of_aD filled from Br.polar, cofactors exact vs the real defs (no corrections).
- Rank bridge status (t490u 7): V only for the chart form (finrank = 3 -> hNA/hNB, min3_eq). The call-site derivation of finrank = 3 (L_param, U_eq, ... of Part 3) and the wiring of the 99 leaves into P7gap are NOT written; the bridge is not closed.
- 19:00-19:06 CET (t496u pass; committed as 4faff5d0 on gct219-p7geo-wire, not pushed from that pass; later push status is independent)
  Part 3 (l482/olean/L482Part3.lean): Q-side glue (toCI2, toCI3L/toCI2L, finrank_span_toCI3/2, hNA_of_L_param/hNB_of_L_param), L_param strengthened with the Q-side span identity (same witnesses), hB_of_param -> hA_of_param, Elab.async false scoped to LAc_*, Q1/R1/Y1/G3x expanded once per pair via cofactor identities (peak 3.86 -> 2.67 GB, 91 -> 60 s, statements unchanged), hU_of_rowZ_mem (sorry via rowZ_mem). rc=0, 0 errors. Sorries: 7 (aO_rowSwap, bH_rowSwap, P7gap_of_zero, U_eq, rowZ_mem, L_param, M482_reparamA). Full numbers and axioms in port-audit.md.
  Provenance of L482Part3.user.lean (DELETED this pass, tracked copy shows as deleted in wt-p7geo): it was the user's original attachment of the Part-3 draft; per the user it differed from the attachment only by a trailing newline (I did not have the attachment itself to re-diff). L482Part3.lean = that text + my changes: namespace opens `open Aa Finset Ac Ac.Av Ac.Af`, duplicate `rowZ` dropped (reuse Br.rowZ from P7mS1), LN_of_aD filled from Br.polar + Ac.Ad.cT, the Elab.async scoping, the §2 once-per-pair restructure, the Q-side/toCI glue, hU_of_rowZ_mem, hA_of_param rename.
  Coefficient extraction PLAN, corrected (t500u 8; the t496u plan undercounted and mis-classified the uB part). All items below are open / RED-next unless marked V.
    hB, per chart, needs 144 equations = 69 m-monomials of (cW, pQ, pR, yW) (cW 4 / pQ 10 / pR 20 / yW 35) + 75 μ-linear uB equations (Q1 / R1 / Y1 of the three uB rows, filed in the csLBc buckets as pQ 6 / pR 21 / yW 48). The span of those 144 equals the csLBc span (rank 144) on all 18 charts. The t496u plan's "69 equations, uB needs no extraction" is wrong: LA482_of_LN_M482 consumes the uB identities unexpanded for the leaves' hA, but the leaves' hB is the full LN, and the certificates are the 144-dimensional csLBc span, so the 75 uB coefficients have to be extracted too. Cofactors of the existing certificates must be re-expressed over this 144-basis with sympy-checked rational weights (not merely "the spans match by echelon").
    hA needs 72 LA coefficient equations, whose span equals the CAS A-span (rank 56 or 57 according to the chart).
    Chart dispatch is missing (open / RED-next):
      (1) `L_param` produces arbitrary A1, A2, B1, B2, while every leaf is stated at hp-normalised pivots.
      (2) `M482_reparamA` is a membership statement and lacks invertibility of the 2×2 change of basis, span carry, a B side, and hp-substitution. The underlying funext/ring identity
            M482 (a•A1+b•A2) (c•A1+d•A2) B1 B2 (tr l) (tr p) (tr q) m1 m2 n1 n2
              = M482 A1 A2 B1 B2 l p q (m1*a+m2*c) (m1*b+m2*d) n1 n2
          is proved in l482/scratch/M482_reparam_eq.lean (reviewer's scratch proof, copied into the tree in t500u; not imported by Part 3).
      (3) Per-leaf closing is `simp only [hp …]` at the chart pivots, unwritten.
    Expansion + interpolation (still the intended Lean route, status mixed):
      (a) Expansion lemma per component C in {cW (deg 1), pQ (deg 2), pR (deg 3), yW (deg 4)}: C (M482 …) = Σ_α m^α * C_α(A1,…,q), C_α exported by l482/extract/mkextract.py (deterministic). Proof: unfold + `ring`. Recipe for pQ: `extract/run_exps.sh pQ` (`mkextract.py expand pQ`). Chunking the sum by injective index tuples can cut `ring`'s recursion depth; it does not cut the total algebraic work.
      (b) Interpolation (plan, not implemented except for cW): keep C_α opaque; for deg ≤ 4 in 4 variables the 70 lattice points with |s| ≤ 4 are unisolvent; rational inverse-Vandermonde weights. `cW_extract` uses only the four unit vectors (cW is linear); it is not a grid interpolation and its docstring no longer claims an iff/converse.
    Feasibility measured: cW expand+extract V (unit vectors; 5–8 s, ~0.30 GB). pQ expansion (702 terms): 18 s, 1.25 GB, rc=0 (t496u /tmp; recipe now in-tree, re-run under t500u). pR (5960 terms): RED, `maximum recursion depth has been reached` (0.65 GB at failure; maxRecDepth 1e5 / 1e6 did not take effect). yW (20160 terms) not attempted (T). The 2.60 GB / 67 s once-per-pair LAc restructure experiment: recipe l482/extract/exp_lac_restructure.lean, `extract/run_exps.sh lac`.

  Dependencies recorded: the sympy venv for the generators is /workspace/pequalnp/gct219/sympyvenv (python3 -m venv + pip install sympy 1.14.0; sympy was missing from the system python on this box); not tracked.
  Duplicates of Br.rowZ / Br.polar: see the ledger row "duplicate Br.rowZ / Br.polar" (19:05 CET).
  Counting remark (plan item (a)): the csLBc generator lists have cW 4 / pQ 16 / pR 41 / yW 83 entries, the chart-free expansion has 4 / 10 / 20 / 35 m-monomials. crossl482.py compares the two sides by echelon form (Ech) of the hp-substituted equations (18/18 MATCH), i.e. as spans, not entry by entry, so the larger csLBc counts are not a contradiction, but I did not check entry-by-entry that every csLBc generator is a linear combination of the 4/10/20/35 coefficients with the exact rational weights Lean would need: the extraction plan delivers the 69 coefficient equations; matching them to the leaf hB format (chart substitution of hp, then linear combination) is the remaining wiring.
- 02:09 CET (t500u refactor pass; no commit/push). In-tree recipes replace /tmp citations (extract/exp_lac_restructure.lean via `run_exps.sh lac`; `mkextract.py expand pQ` via `run_exps.sh pQ`; scratch/M482_reparam_eq.lean). mkextract.py now emits the whole L482Extract.lean (header "GENERATED by mkextract.py — do not edit"; two successive `lean` runs byte-identical); linter.unusedVariables is scoped per cWc_* def; cW_extract docstring drops the iff/converse claim (unit vectors only). L482Part3 header points at notes.md for the deleted user draft; hNB_of_L_param binders are explicit `Fin 3` / `Fin 2` (meaning unchanged). DegenCase docstring: compiles, core V, wiring open. Extraction plan corrected (144 = 69 + 75; hA 72; chart dispatch open/RED-next).
- 02:48 CET (t501u RGR on line 482, on top of the uncommitted t500u refactor; no commit/push). Caps: <=2 jobs, timeout -k 5 --foreground, rsswd 4 GiB, mathlib_guard, clean pin; one attempt per item, no bigger caps.
  RED R2/R3 (E, sympy, independent of crossl482.py): extract/span_check.py -> extract/span_check.out. Generic extracted coefficients (mkcoef.py model) after the chart's hp substitution vs csLBc_eqs<k>.json, exact QQ echelon, all 18 charts: hB 144 polys, rank(extracted) = rank(CAS cW+pQ+pR+yW) = rank(union) = 144 on every chart; hA 72 polys, rank = CAS A rank = union = 56 (charts 0,3,6,11,12,17) / 57 (other 12). MATCH 18/18. Chart reps recomputed with the csL orbit rule (combinatorial only).
  GREEN G2 (generator extract/mkcoef.py; weights = exact inverse homogeneous-grid Vandermonde, checked M*W = W*M = I for d = 1..4):
    L482ExtractA.lean (hA part 1: cs5/e5/S1x/Q2x of the 3 pairs, 30 eqs, LAcoef_of): V, rc=0, 20 s, RssAnon 0.83 GB, 25 decls 3 std axioms.
    L482ExtractB.lean (hB part 1: cW + pQ + Q1/R1 of uB 0..2, 41 eqs, LNcoef_of): V, rc=0, 82 s, RssAnon 2.90 GB, 15 decls 3 std axioms.
    L482ExtractA_G3x.lean (G3x, 42 eqs): T (rc=137 at 56 s, RssAnon 4.00 GB; Elab.async false). The monolithic hA file was also killed twice (async on/off) before the split.
    L482ExtractB_Y1.lean (Y1 of uB, 48 eqs): T (rc=1, 118 s, RssAnon 3.80 GB; 3 deterministic heartbeat timeouts in `ring` of the 3 Y1u expand lemmas). Not retried with more heartbeats.
    pR per-tuple chunks (extract/L482Expand_pRchunk.lean, gitignored, `mkcoef.py prchunk`): T (rc=137 at 348 s, RssAnon 4.01 GB). pR_chunks itself raised no error; per-tuple expands hit maxRecDepth in the plain `simp` (the coefficient defs are unfolded on the RHS, which is the design flaw to fix next). yW: T (not attempted, since chunked pR did not fit).
    So far extracted in Lean (V): hB 41/144 (cW 4, pQ 10, Q1u 6, R1u 21); hA 30/72. Open (T): hB pR 20, yW 35, Y1u 48; hA G3x 42.
  GREEN G1 (extract/mkdispatch.py -> olean/L482Dispatch.lean, imports L482Part3): V: reparam_eqB, M482_reparamB, toCI3_lin, toCI2_lin, span_carry, span_carryA/B, hp_normA/B (explicit a,b,c,d from a nonzero 2x2 minor, det = 1/Δ), normaliseA/B (membership + span identity carried to hp form at the given pivots). RED (pinned, sorry): exists_minorA/B (rank-3 span -> nonzero 2x2 minor). M482_reparamA in L482Part3 is now filled (reviewer's identity inline, statement unchanged): Part3 sorries 7 -> 6. rc=0 74 s RssAnon 2.62 GB; Dispatch rc=0 12 s 0.38 GB.
    NOT pinned (RED-unpinned, open): chart selection to the 18 orbit reps (needs a row/P-col/Q-swap symmetry action on L and transport of aD, M482, LN, LA), the 28 hard sub-charts, and wiring normaliseA/B into L_param's use site.
  G3: no leaf is fully supplied (hB 41/144, hA 30/72), so no certificate was attempted. Leaves certified 0/99.
  REFACTOR: mkcoef.py (ha, ha3, hb, hb3, prchunk) and mkdispatch.py emit whole files; each regenerated twice, byte-identical, and equal to the built files. Final clean rebuild of L482Part3 + L482Dispatch: rc=0. No QEX this pass.
  Sorry list (l482): L482Part3: aO_rowSwap, bH_rowSwap, P7gap_of_zero, U_eq, rowZ_mem, L_param (6; hU_of_rowZ_mem depends on rowZ_mem). L482Dispatch: exists_minorA, exists_minorB (2, RED). Generated T files (ExtractA_G3x, ExtractB_Y1) have no sorry; they do not compile under the caps.
- 04:25 CET (t502u RGR, on top of the uncommitted t500u+t501u state; no commit/push). Same caps; builds sequential or 2 in parallel.
  E1 (design fix, extract/mkchunk.py): chunk expansions are generic in the column tuple, with the four unit evaluations (M482e1..4 / cQe1..4) as opaque atoms. Per-chunk `ring` has at most 256 terms. Assembly is structural (`rw [F_sum]` (rfl), chunk lemma, sum3/sum4_add, sum3/sum4_mul, unfold C), with no ring over a whole component and no coefficient def unfolded on a RHS. Design iterations on the way: assembly by `ring` over 1200 atoms gave a heartbeat timeout (pR, 26 s); `simp` with the rfl-lemma F_sum and one-shot Finset.sum_add_distrib hit maximum steps for yW (35 monomials). Both were replaced as described; no cap was raised.
    L482Lin (lin4/linZ, M482_lin, cQmV_lin, dl3/dl4, sum3/4 helpers): V, rc=0 15 s 0.37 GB.
    L482ChunkPR (pR, 20 coeffs): V, rc=0 11 s 0.40 GB.  L482ChunkYW (yW, 35): V, rc=0 33 s 0.77 GB.
    L482ChunkY1 (Y1 of x, generic; instantiated at uB i): V, rc=0 12 s 0.35 GB (60 equations, 48 not identically zero).
    L482ChunkG3 (G3x(j) = G3x(k) for the 3 pairs): V, rc=0 25 s 0.60 GB (60 equations, 42 not identically zero).
    sympy (extract/mkchunk_check.out): every chunk coefficient sum C_alpha(units) equals mkcoef's coefficient of m^alpha (pR 20/20, yW 35/35, Y1u 16+16+16 nonzero of 60, G3x 16/16/10 nonzero of 60): ALL MATCH. With the t501u span check, these are the CAS equations.
  E2: L482ExtractAll: hB_all (LN on all M482 points -> LNcoef ∧ pR ∧ yW ∧ ∀ i, Y1(uB i)) and hA_all (LA482 on all V482 points -> LAcoef ∧ G3 pairs): V, rc=0 9 s 0.27 GB. Totals: hB 144/144, hA 72/72 (not-identically-zero equations; the extracted conjunctions also contain 12 + 18 identically-zero ones).
  D1: exists_minorA/B proved (finrank_span_toCI3/2 -> LinearIndependent ![X1, X2, 1] -> explicit dependency if all 2x2 minors vanish): V.
  D4: L_param_hp (L482Dispatch): L_param's hypotheses -> hp-normalised data on both sides + both span identities + membership + hNA/hNB (via exists_minor, normaliseA/B, hNA/hNB_of_L_param). sorryAx only through L_param.
  D2 (extract/mkcharts.py -> olean/L482Charts.lean): chart_cover (every ordered pair of distinct P pivots and Q pivots is moved by (row perm, P-col perm, Q swap) onto one of the 18 reps as unordered pairs): V, rc=0 28 s 2.08 GB (81 per-P-pair lemmas, witnesses generated, `decide`). The first attempt (one lemma, vector-table perms) hit a heartbeat timeout at 490 s; the second failed on a non-exhaustive match and was fixed. Python cross-check (extract/mkcharts_check.out): reps == csL.reps (same order), the 18 orbits partition all 540 unordered pivot keys (sizes sum 540), no ordered tuple lacks a witness. permC (action on aC) defined; aD_perm pinned, sorry, RED (aO is a sum over injections of row products, so invariant; spot-checked numerically, not proved). The rest of the L-level transport (aX, u, U, J (Q swap sends J to -J), t, W/aK span identities, rA, rB; row 0 of M482 changes shape under P-col perms moving col 0 / Q swap and is only equivalent modulo rowZ(span uB)) is RED-unpinned.
  D3: subchart_1/13/14 (hNA ∧ hNB at the rep's pivots -> disjunction of the 28 explicit pairs, csL2.nondeg order; positions cross-checked against csL2.nondeg): V.
  G3: chart 0 certificate, hp + hB only (csLBc.py 0 0 0 cert 690 A,ND: liftstd(J,T,"slimgb") over the 144 CAS generators): T, Singular timeout at 690 s (rc=124; RSS about 0.73 GB at 7 min; the outer 720 s timeout also killed the watchdog, so no peak file). Leaves certified 0/99.
  No QEX. Regenerated twice: mkchunk (lin, pr, yw, y1, g3, all), mkcharts, mkdispatch, mkcoef (ha, hb) all byte-identical and equal to the built files.
  Sorry list (l482): L482Part3 6 (aO_rowSwap, bH_rowSwap, P7gap_of_zero, U_eq, rowZ_mem, L_param); L482Dispatch 0 (L_param_hp inherits sorryAx from L_param); L482Charts 1 (aD_perm). The t501u T-record files L482ExtractA_G3x / L482ExtractB_Y1 / L482Expand_pRchunk are superseded by the chunk modules.
  Clean rebuilds (rsswd 4 GiB, mathlib_guard): L482Part3 rc=0 51 s peak RssAnon 2,618,072 kB (2.50 GB), axioms identical to 4faff5d0; L482Extract rc=0 6 s 287,500 kB (0.27 GB); DegenCase rc=0 6 s 310,396 kB (0.30 GB). In-tree experiments: exp_lac_restructure rc=0 46 s 2,615,888 kB (2.50 GB; was 2.60 GB / 67 s); pQ expansion rc=0 19 s 1,244,024 kB (1.19 GB; was 1.25 GB / 18 s); M482_reparam_eq rc=0 11 s 315,600 kB, 3 standard axioms. The 3.09 GB no-async figure stays E. Lemma headers unchanged vs 4faff5d0 except the explicit Fin binders on hNB_of_L_param.
- 09:25 CET (t509u RGR, on top of the uncommitted t500u+t501u+t502u state; no commit/push; route A / route B not run). Same caps (≤2 jobs, rsswd 4 GiB, default heartbeats in all new code, mathlib_guard, clean pin d9268d7f).
  RED (a) aD_perm: statement unchanged; proof found (aO_perm: reindex the embedding sum by Equiv.embeddingCongr σ τ). (b) transport, pinned precisely: for σ fixing row 0 (rows 1..3 by π) and τ preserving the column blocks ({0,1,2} by ρ, {3,4} by κ),
    permC σ τ (M482 A B l p q m) = M482 (A∘(π,ρ)) (B∘(π,κ)) l p q m + rowZ(lc4 m p·(e_{τ⁻¹0} − e0) + lc4 m q·(e_{τ⁻¹3} − e3)); the correction lies in {x0+x1+x2 = 0, x3+x4 = 0} = span uB.
    Exact-QQ cross-check extract/transport_check.py: 216 instances over all 72 actions OK; the correction is necessary in 180 (exactly the actions with τ moving column 0 or 3). (c) DegenCase wiring pinned: the Q-indicator (0,0,0,1,1 per row) is not in W L 0 under aD (equivalently the P-indicator, as 1 ∈ W): this is the "1 ∉ A ⊕ B" step of L_param on both sides. The t that DegenCase's hypothesis describes is t ∈ L with bottom rows (a, a, a, a+1, a+1) and free row 0 (XP = t00+t01+t02, XQ = t03+t04); the closed form is oD at s•t.
  RED (new finding, L_param): `aK S` reads columns through `S.equivFin` = `Fintype.equivFin` = `Trunc.out` (Classical.choice), so its column order inside {0,1,2} / {3,4} is unspecified. L_param (and L_param_hp) assert the span identities in aK order AND M482 membership in natural column order; with the natural lift A (the only A making M482 ∈ L, up to the 2×2 reparametrisation) the aK-span identity holds iff span{A1, A2, 1} is invariant under the unknown column permutation. Not falsified (no QEX), not provable as stated. The natural-coordinate version is proved (L_param_nat below).
  GREEN:
    L482Part3: aO_perm (new), aO_rowSwap, bH_rowSwap, P7gap_of_zero (transport along rowSwap i: aZ/u/U/W/aX/aD), U_eq (dim 3 + eK/mM: eQ U = span{(1,1,1,0,0),(0,0,0,1,1)}, U = span{e0−e1, e0−e2, e3−e4}), rowZ_mem: V, 3 std axioms. L_param: sorry (RED above). rc=0 62 s, RssAnon 2,754,116 kB (2.63 GB).
    L482Charts (mkcharts.py): aD_perm V; new V482_perm, cQm_perm, M482_succ, M482_perm, M482_mem_perm (L-level: M482 family of the transported parameters lies in L.map permC, using rowZ_mem for the uB-span correction) V. rc=0 17 s, 2,233,288 kB (2.13 GB). 0 sorries.
    L482Param (new, hand-written; imports L482Part3 + DegenCase): aO_degen_shape (aO(1+s•t) closed form = DegenCase's hypothesis, via oD), onesQ_not_mem_W (DegenCase wired), resP/resQ (natural column order), finrank_map_aKP/Q (ranks agree with aK), lift_mem (W-vector -> level element cQm(aA w) + λ, row 0 = p e0 + q e3 via rowZ_mem), M482_decomp, pair_of_ker, span_resP/Q, L_param_nat (= L_param with resP/resQ in the span identities; h7 not needed): all V, 3 std axioms (range_three: propext, Quot.sound only). rc=0 15 s, 553,976 kB (0.53 GB).
    DegenCase: unchanged proof; build.sh degen() now also writes olean/DegenCase.olean (needed for `import DegenCase`). rc=0 5 s, 304,644 kB. check_degen.py: EXACT.
    L482Dispatch rebuilt: rc=0 12 s, 397,360 kB; 0 sorries in file, L_param_hp still inherits sorryAx from L_param.
  REFACTOR: mkcharts.py emits the whole L482Charts.lean (regenerated twice, byte-identical, = built file); lint-clean (0 warnings in L482Charts / L482Param). mkcharts.py check unchanged (reps = csL.reps, 540 keys, 0 missing witnesses).
  Sorry list (l482): L482Part3 6 -> 1 (L_param); L482Charts 1 -> 0; L482Dispatch 0 -> 0 (L_param_hp via L_param); L482Param 0 (new). Leaves certified 0/99 (unchanged; route A not approved).
  Next (needs a decision, statement change): restate L_param / L_param_hp / hNA_of_L_param / hNB_of_L_param with resP/resQ in place of aK (the consumers only use the rank; finrank_map_aKP/Q carries rA/rB). Then L_param = L_param_nat and the line-482 dispatch has no sorry above the 99 leaves.
- 10:05 CET (t526u RGR: restatement of L_param / L_param_hp / hNA_of_L_param / hNB_of_L_param with natural-order resP/resQ; no commit/push; no route A/B). Same caps; builds sequential or 2 in parallel; default heartbeats.
  Statement diff: (1) hNA_of_L_param: hS `(W L 0).map (aK {0,1,2}) = span …` -> `(W L 0).map resP = span …`, rA `finrank ((W L 0).map (aK {0,1,2})) = 3` -> `… map resP … = 3`; hNB_of_L_param same with aK {3,4} -> resQ. Proofs unchanged (bridgeA/B). (2) L_param: conclusions `(W L 0).map (aK {0,1,2}) = span{toCI3 A1,toCI3 A2,1}` -> `… map resP = …`, `(W L 0).map (aK {3,4}) = …` -> `… map resQ = …`; hypotheses UNCHANGED (rA, rB still stated with aK: the P7gap call-site form); proof = L_param_nat. (3) L_param_hp: same two conclusions with resP/resQ, hypotheses unchanged; internally rA' := (finrank_map_aKP _).symm.trans rA, rB' likewise, fed to exists_minorA/B and hNA/hNB_of_L_param. Nothing weakened: the aK-order identity is not recoverable from the natural-order one (it would need the choice-dependent column permutation of Finset.equivFin), and no consumer needs it (see below).
  Consumers: L_param has one consumer (L_param_hp); L_param_hp has none yet in the tree (the 99 leaves C482_* in L482Stubs take hNA/hNB/hB/hA data, not aK). P7gap / P7l482 / P7sV (m7/Port7m_r.lean) and P7gap_of_zero (Part3) keep their aK statements untouched: top-level statements identical. No consumer needed the aK-ordered form: no RED.
  Moves: resP/resQ/finrank_map_aKP/aKQ moved L482Param -> L482Part3 (hNA/hNB need them); `L_param` moved L482Part3 -> L482Param (proof needs DegenCase + lift machinery); L482Dispatch now imports L482Param (mkdispatch.py HEAD). Import chain: Part3 -> Param (+DegenCase) -> Dispatch; Charts imports Part3.
  Rebuilds (rsswd 4 GiB, mathlib_guard, clean pin d9268d7f): L482Part3 rc=0 108 s 2,785,468 kB (2.66 GB); L482Param rc=0 17 s 540,724 kB; L482Charts rc=0 20 s 2,231,368 kB; L482Dispatch rc=0 11 s 400,076 kB; Port7m_r rc=0 6 s 329,704 kB. 0 errors; 0 warnings in Param (h7 lint scoped).
  Axioms: all of Part3 (incl. hNA/hNB_of_L_param, finrank_map_aKP/Q), Param (incl. L_param, L_param_nat, onesQ_not_mem_W; range_three propext+Quot.sound only), Charts, and every L482Dispatch theorem incl. L_param_hp = [propext, Classical.choice, Quot.sound]. P7sV / P7l482 / P7gap = + sorryAx: the only sorry in Port7m_r is `P7gap` (m7/Port7m_r.lean, statement as before), which is NOT yet wired to L_param_hp + the leaves; P7pN is sorry-free.
  Sorries (l482): L482Part3 1 -> 0, L482Param 0 -> 0, L482Charts 0 -> 0, L482Dispatch 0 (sorryAx-free now) -> 0. Open obligations: the 99 leaves (L482Stubs C482_*, 0/99 certified) + the wiring of P7gap (needs the chart-orbit transport from the 18 reps back to the 99 leaves; M482_mem_perm and chart_cover are the pieces) . Regen byte-identical (mkdispatch twice = built; mkcharts = built).
- 10:55 CET (t527u RGR: wiring of P7gap to the line-482 dispatch; no commit/push; no route A/B). Same caps (timeout -k 5 --foreground, rsswd 4 GiB, mathlib_guard, clean pin d9268d7f); max 2 parallel; default heartbeats everywhere.
  New generated module olean/L482Wire.lean (extract/mkwire.py; imports L482Dispatch + L482Charts; leaf names/rep order from csL.reps, same source as L482Stubs; Lean itself checks rep<->leaf pivots by `exact C482_*`): inv3 + perm3_inv/perm3_inv'/perm2_inv (decide); liftR/colT (+ colT_castLE/natAdd/inv); sig/tau (Equiv.Perm built from the chart perms); rowZ_mem_perm (U-rows survive permC); LeafOK + `leaves : ∀ k : Fin 18, LeafOK k` (fin_cases, the 18 C482_*); at_rep (hA_of_param, LN_of_aD); orientB/orientA (pivot swap via M482_reparamB/A at (0,1,1,0)); chart_transport (aD_perm, M482_mem_perm, rowZ_mem_perm, pivot/hNA/hNB transport); gap0 (L_param_hp -> chart_cover -> chart_transport). subchart_1/13/14 not needed here (hard reps already glued inside C482_* via G482_*); DegenCase / exists_minorA/B enter through L_param_hp.
  Port7m_r (mkl482.py): `import L482Wire`; P7gap body `sorry` -> `exact Br.P7gap_of_zero Br.gap0 hL h7 Z J t e rA rB`. No statement changed (P7gap, P7l482, P7sV, P7gap_of_zero, all l482 lemmas).
  Regen: mkl482.py -> L482Defs/Stubs/Bridge/stubmap.json byte-identical to pre-t527u; Port7m_r differs only by the import line + P7gap body; mkwire.py -> L482Wire byte-identical to the tested /tmp copy.
  Clean rebuild (oleans removed; RssAnon = watchdog measure; box load avg ~22-29 at the time): L482Defs 42 s 0.27 GB; L482Stubs 44 s 0.46 GB; L482Bridge 57 s 0.27 GB; L482Part3 161 s 2.77 GB; DegenCase 47 s 0.32 GB; L482Charts 75 s 2.23 GB || L482Param 70 s 0.55 GB; L482Dispatch 48 s 0.40 GB; L482Wire 112 s 0.30 GB (49 s on the test build); Port7m_r 343 s 0.37 GB (7 s on the module re-run right after; load). All rc=0, 0 errors, 0 warnings in Wire.
  Axioms: rowZ_mem_perm = [propext, Classical.choice, Quot.sound]; chart_transport, gap0, P7gap, P7l482, P7sV = + sorryAx; P7pN clean.
  Sorry dependencies (extract/SorryDeps.lean, collectAxioms-style closure over getUsedConstantsAsSet; out in extract/SorryDeps.out): P7sV closure 62950 constants, sorry-carrying exactly 99 = the 15 plain C482_* + 84 S482_* (28 each for reps 00_01_03_13, 00_11_03_13, 00_11_03_14). No other sorry anywhere in the closure.
  Sorries: Port7m_r 1 -> 0 (P7gap), L482Wire new 0, Part3/Param/Charts/Dispatch 0, L482Stubs 99 leaves (unchanged; grep 102 = 99 + 3 doc comments). Open obligations: the 99 leaves only (0/99 certified).
- 12:40 CET (t528u route A, owner YES to route A only: sparse modular degree-4 Macaulay solve for the 99 leaves; route B not run; no commit/push). Caps: <=2 jobs, timeout -k 5 --foreground, rsswd 4 GiB. Run interrupted once (11:5x) and resumed: the interrupted mac4confirm job had produced nothing and was rerun; the hA batch had kept running and completed; no stale processes.
  Pipeline (all in port/l482/extract, deterministic): mac4gen.py (per leaf: the 144 hB coefficient equations in Lean form = span_check/mkcoef generic model cW,pQ,pR,yW,Q1u,R1u,Y1u, hp-substituted from the leaf header parsed out of L482Stubs.lean; S482 leaves + z1*NA-1, z2*NB-1 from their hNA/hNB; iterated linear elimination, 10 elims per leaf; MAC4_HA=1 adds the 72 hA equations) -> mac4nd.py (plain C482 leaves: the 7x4 Rabinowitsch variants of the existential hNA/hNB) -> macsolve.cpp (C++, mod p sparse Gaussian elimination of the degree-D Macaulay matrix with cofactor tracking, early stop at a constant row; validated on toys and against python-flint nmod_mat rank at D=3 on S482_00_01_03_13__02_04: rank 629 / aug 630 both) -> mac4run.py (multi-prime CRT + rational reconstruction + exact QQ check; never reached) / mac4confirm.py (second prime). Systems: 24 vars (plain) / 26 vars (S482), 122-124 gens (hB) or 182-184 (hB+hA), degrees 2..4.
  Result at D=4: 1038 systems (hB: 84 S482 + 15 plain noND + 420 plain ND variants = 519; the same 519 with hA), ALL NONE mod p=2147483647 (no certificate exists in the degree-4 Macaulay space mod p); the 519 hB systems re-run with p=2147483629: ALL NONE. Matrices 20475 x 7910..19610 (plain) and 27405 x 9809..23363 (S482); solver <= 2.0 s per system, 487 s total, peak RssAnon < 0.07 GB.
  Since every QQ certificate of degree <= 4 would reduce to one mod p (except p | denominators), and two primes agree, there is no degree-4 Nullstellensatz certificate for any of the 99 leaves (with hp + hB [+hA] [+ any ND pair]). Status: 0 V, 99 E (negative modular result: no degree-4 certificate), 0 T, 0 QEX. No Lean change; P7sV sorry deps unchanged (99, SorryDeps rerun: closure 62950, sorry-carrying 99).
  Next move (needs a new go, not run): degree 5. Sizes (mac4confirm): plain 118755 x 78550 (hB) / 94150 (hB+hA); S482 169911 x 103383 (hB) / 123039 (hB+hA). The degree-4 system JSONs (198 base files, 498 MB) are in l482/mac4 (regenerable; the 840 ND-variant JSONs were deleted after the runs, regenerable by mac4nd.py).
- 15:20 CET (t528u degree 5, owner YES to D=5; route B not run; no commit/push). Same pipeline, D=5. Solver change: macsolve.cpp `notrack` mode (membership only; cofactors only needed on FOUND); new extract/mac5probe.py (writes the mod-p input, runs macsolve with an inner time limit 1150 s so no orphan survives the outer `timeout -k 5 --foreground 1200`) and extract/mac5batch.sh (PR[0]; NONE -> confirm at PR[1]; FOUND -> tracking/lift pass). rsswd 4 GiB; at most 2 jobs (msolve builds shared the box from ~13:20).
  Probes: S482_00_11_03_13__02_04 tracked: NONE, 62 s, RssAnon 0.95 GB (169911 x 103383). C482_00_01_03_04 tracked: T (outer 770 s timeout, 3.3 GB and rising; the outer timeout only killed rsswd, the orphaned macsolve was killed by hand -> inner limit added); the same untracked: NONE, ~1000 s, 2.03 GB. Hence notrack first.
  Batch (logs mac4/batch_D5{a..e}.log, all_D5.log; resume notes mac4/STATE_t528u_D5.txt): 103 systems, 206 runs, ALL NONE at p=2147483647 and p=2147483629 (same pivot counts at both primes), no WATCHDOG kill, no T. 84 S482 hB: 53-95 s/run, 0.77-0.84 GB; 15 plain C482 hB (noND): 21-1026 s, 0.55-2.03 GB (chart 0 the outlier); hA probes (S482_00_01_03_13__02_04, S482_00_11_03_13__02_04, S482_00_11_03_14__01_04, C482_00_10_23_24 with hA): 64-228 s, 0.65-0.83 GB, NONE. Total 15140 s CPU-wall over the runs. Matrices: plain 118755 x 78550 (94150 chart 0), S482 169911 x 103383, hA 123039 (S482).
  Status: 0 V, 99 E (no degree-5 certificate, two primes), 0 T, 0 QEX. Cut scope (not run at D=5): the 7x4 Rabinowitsch variants of the 15 plain leaves (420 systems, est. 2 x 30-200 s each) and hA for the remaining 95 leaves (4 hA probes all NONE). No Lean change: P7sV deps = 99 leaves (SorryDeps unchanged since the 12:xx re-check).
  Next option (honest): degree 6 is out of reach for this solver under 4 GiB (rows C(32,6) = 906192 for 26 vars, D=5 already 2 GB on chart 0). Degree escalation does not look productive (D=3,4,5 all NONE with ranks rising smoothly). The remaining options are structural: (i) extra hypotheses (hA everywhere, the full rank/minor facts, uB μ-structure) or extra-vector lemmas per plan-rev3 step 3.i; (ii) a split polynomial (plan 3.iii) / finer charts = route B (not approved); (iii) re-check that the leaves are true (numeric search for points of hp+hB+ND per leaf; a point would be a QEX).
- 20:05 CET (t529u route B, owner YES to route B; no commit/push). Caps: <=2 jobs, timeout -k 5 --foreground, rsswd 4 GiB; msolve builds shared the box. Resume notes: l482/mac4/STATE_routeB.txt, routeB_progress.txt.
  Split polynomials: single-variable splits g = x (x=0 / w*x-1) on S482_00_11_03_13__02_04 at D=4 for all 24 non-z variables: every piece NONE (mac4/split1.out) -> splitting does not lower the Macaulay degree; dropped.
  Used instead ("finer GB split", staged Macaulay): extract/mac6stage.py: stage s = degree-4 Macaulay mod p on gens + facts; new facts = degree<=3 elements of the degree-4 span not in the generators' own degree-3 span (sparse pivot rows, sparsest first); FOUND = 1 reached. macsolve.cpp `facts K` mode added. Batch extract/mac6batch.sh (MAC6_TOTAL 1100 s, outer 1150 s), cut at 18:30 by extract/exact6.sh.
  Tried 27 leaves (14 plain noND, 13 S482 of rep 13): FOUND 4 (S482_00_11_03_13__02_04 stage 7 / 367 s / 1.25 GB; S482_00_11_03_13__12_24 stage 7 / 34 s / 0.62 GB; C482_00_01_03_04 stage 5 / 961 s / 1.43 GB; C482_00_01_03_14 stage 9 / 1069 s / 1.08 GB), STUCK 7, MAXSTAGE(12) 2, T 12, cut in flight 2 (C482_00_11_03_24, S482_00_11_03_13__22_14). Not run: 72 (C482_00_11_23_24; S482 rep 1 x28, rep 14 x28, rep 13 x15). Max RssAnon 1.50 GB, no watchdog kill.
  Second prime: 12_24, 02_04, C482_00_01_03_14 FOUND again with identical chain structure; C482_00_01_03_04 T at both reruns (1100 s limit; its batch FOUND was at 961 s).
  Exact lift, S482_00_11_03_13__12_24 (cheapest): chain facts (581 new facts in 6 stages: 3, 3, 12, 68, 130, 363) = 411,430 rational coefficients; rational reconstruction stable at 10 primes (0..9), all reconstructed, max 132 bits. This is the FACT side only: a sympy-over-QQ check additionally needs a degree-4 cofactor certificate for each of the 581 facts and for the final 1 (not computed; tracking per fact is a further solver mode), and the Lean side additionally needs the 144 hB equations as explicit polynomials (never built: pR/yW generic expansions were RED/T earlier). Size: the facts alone would be ~411k coefficients of up to 132 bits (tens of MB of Lean source) before any cofactors. Verdict: Lean check infeasible under the default heartbeats / 4 GiB in this pass -> E.
  Status: V 0; E 99 (4 with a mod-p staged chain at 2 primes, 1 of them with a stable QQ lift of the facts; the rest NONE at D=4/5, STUCK/MAXSTAGE, or not run in route B); T in route B 12 (+ C482_00_01_03_04 reruns) — these leaves stay E from the D=4/5 passes; QEX 0. No Lean change: #print axioms P7sV = [propext, sorryAx, Classical.choice, Quot.sound] (final gate NOT met); SorryDeps 99 (unchanged).

### t532u Lean engineering route for GB-4 (22:19-23:55 CET; uncommitted)
  Built (l482/rpoly): RPoly.lean (dense ℚ checker, AST E with bind/substitution, checkEq_sound), RPolyZ.lean (ℤ variant), RPK.lean (kernel-oriented: packed base-256 monomial keys with O(1) Nat.land carry guard, ℤ coefficients, balanced merge tree, Nat-packed literals `RK.decL`, theorems checkComb_sound / checkComb_false). All build with default heartbeats, 0 sorry; checks run by `decide +kernel`, no native_decide.
  Step 3: macsolve.cpp mode `factstrack K` (per-fact cofactors); rpoly/cofsize.py (replay chain + dependency cone of the final certificate); rpoly/cofexact.py (10 primes, CRT + ratrec, stability vs 9 primes, exact check with python-flint over QQ).
    12_24: cone 131 of 579 facts, 61,511 cofactor terms, 2,478,499 products; lift max 73 bits, stable; EXACT: 131/131 facts and final Σ = 1 hold over QQ (cert_S482_00_11_03_13__12_24.json).
    02_04 cone (p0 only): 292 facts, 23.3 M products. C482_00_01_03_14 cone (p0 only): 289 facts, 106.8 M products. C482_00_01_03_04: no complete chain (T), not measured. Exact lifts for these three: cut (no V payoff, see below).
  Kernel timings (rsswd 4 GiB): synthetic 1k products 2.4 s; 4k 89.5 s / 1.08 GB; 10k 464-606 s / 2.2-3.0 GB. Real 12_24 facts via gen/mkfact.py: fact 142 (391 products) 5.6 s, fact 219 (2,055) 40.2 s, both `#print axioms` = [propext, Classical.choice, Quot.sound]; fact 128 (5,733) T at 770 s. Cost is superlinear in declaration size (~14 ms/product at 400, >130 ms at 6k).
  Extrapolation for 12_24 alone: ~6,000 declarations of <=400 products, >= ~10 h kernel time, ~10^6 partial-sum literal terms, before the hB bridge. 02_04 and C482_00_01_03_14 are 10x and 40x larger. Stopped there (credit rule: no days-long runs).
  Step 1 (hB bridge) NOT built. Design kept: mirror the generated def bodies (pRC*/yW*/LNcoef*) as E-ASTs over the 80 M482e_k entries, bind the entries to leaf variables (hp + the 10 linear elims), then normalise and compare to the mac4 generators; this feeds the same checker, so it inherits the same kernel cost.
  Infra: rsswd.sh now traps TERM/INT/HUP and kills its setsid group (outer timeout used to orphan lean; RKT4 and RF128 orphaned this pass and were cleaned up).
  Status: V 0/99; E 99; P7sV axioms unchanged [propext, sorryAx, Classical.choice, Quot.sound]; final gate NOT met.

### t549u Kronecker go/no-go (02:11-02:42 CET; uncommitted)
  Kronecker substitution: no-go on size before any Lean. 26 variables; x_j -> B^(D^j) needs exponents ~5^25. The smallest injective ring hom for total degree <= 4 needs B_4 weights (gen/b4greedy.py: greedy w_max = 1,162,748), so each Kronecker integer is ~4.65M*b bits = ~20 MB even with the small scaled coefficient bound (M = 33-39 bits). Timing probe gen/mkkron.py (no proof) on fact 142: watchdog kill at 4 GiB after 50 s. Soundness proof not written (pointless at that size).
  Diagnosis of the RPK superlinearity: allOk 1.2 s and Decidable overhead are negligible; coefficient arithmetic is ~2/3 of fact 219 but a keys-only merge of fact 128 still takes 605 s -> cause = deep lazily-built merge trees in the kernel.
  Fix: gen/mkchain.py, a chained checker with Python-supplied literal partial sums (each step = RK.checkComb_sound; RPK.lean 224 lines, unchanged). Fact 142 ~5.3 s, 219 37 s, 128 303 s (was T); all three `#print axioms` = [propext, Classical.choice, Quot.sound]. Linear now, but ~15-20 ms/product.
  Verdict: NO-GO (gate fact 128 < 10 s). Full 12_24 estimate ~12.5 h CPU (~6-7 h wall at 2 jobs) + hB bridge; not started. V 0/99; P7sV unchanged.

## t550u (2026-12-08, 02:52–03:30 CET) — fast RPK ops + hB bridge for fact 142
- Committed (owner-approved) branch gct219-rpoly-chain = 27910174 (chained checker, RC128/142/219, gen scripts).
- Microbenchmarks: in-kernel literal decoding (RK.decL: Monoid.npow/Nat.cast/DecidableEq) ~5 ms/term was the hotspot; brecOn matches ~2x slower than recursors.
- Fix: rpoly/RPF.lean (raw Int literals, Nat.rec/List.rec/casesOn ops, each proved = RPK op). Facts 142/219/128: 0.6/3.95/4.0 s kernel (was 5.3/37/303 s); ~0.7–2 ms per multiplication (target 0.2 ms not met; 5 ms stop rule not hit).
- Step 4: rpoly/RB.lean (reflective ℚ-expression -> integer poly normaliser, sound), RC142c.lean (cone of 142, NV=44), RBr142.lean:
  `RBr142.fact142_of_leaf` derives fact 142 from the leaf's own hp/hB/hNB (hB via L482ExtractAll.hB_all), axioms clean, 16 s.
- Not done: pR / yW generator mirrors (not in the cone of 142), full 131-fact run, final contradiction. V 0/99.

## t551u (2026-12-08, 03:30–04:08 CET) — commit 2, pR/yW bridge, final contradiction; full run ABORTED (4 GiB)
- Commit 2 on gct219-rpoly-chain = cb7eb947 (RPF, RB, RC142c, RBr142, generators, STATE with timing tables + reproduce commands).
- leafmatch.py: all 124 generators of 12_24 matched uniquely to Lean equations. The certificate uses 70: Y1u 34, pR 15, pQ 10, R1u 9, NA, NB (no yW).
- pR family: T133L.fact133_of_leaf (fact 133 via pRC0003/0012) from the leaf hypotheses, axioms clean. yW family: smallest generator (34, yWC0040) OK; largest (50, yWC1111, 1506 terms) bridge module hit 4 GiB (not needed for 12_24).
- (b) RLX.final: the final combination (sum = D) with all fact/generator hypotheses closes, axioms clean, 5 s.
- (c) ABORT: RLF0 (fact 430, 184706 products) hit 4 GiB after 50 s (7.2 MB of partial-sum literals). V 0/99, no further commit.

## t552u (2026-12-08, 05:46–05:53 CET) — diagnosis; rerun NOT started
- Literal-only module for fact 430 (6.81 MB): killed at 4.22 GB after elaborating 6.70 MB (~0.6 GB/MB + base): literal-memory diagnosis holds.
- Estimates: checkpoint sums do not cancel early (per-generator sub-sums 15.5 MB, greedy running sum >= 9.7k terms), so any split layout for 430 is >> 7.2 MB.
- Kernel probes: 10k-product step = 17.1 s, 2.31 GB (~1.7 ms, ~150 KB per product); a 20k step alone hits 4 GiB; chained merge with a 4k-term S_prev hits the kernel's deep-recursion limit.
- Fact 430 would need ~5 min kernel (> 60 s guard) in any layout; the MetaM fallback does not address this. Stopped and reported; V 0/99; no commit.
- t553u (05:59-06:58 CET): graded decomposition. S = 11 vars (fact 430: largest component 6473 products / 255 terms). RG.lean (graded interval checks,
  axioms clean). Fact 430 end to end: 26 declarations, 5.1-11.1 s kernel, <= 1.53 GB; commit cdafa12e on gct219-rpoly-chain (local).
  Full run aborted at the hB bridge: GLB1 (pR generators) 4 GiB; pRC1101 alone > 4 GiB in RB.chk. V 0/99.
- t557u (14:34 CET): leaf S482_00_11_03_13__12_24 closed by GLL.leaf (chunked RB bridge + 131 graded facts); SorryDeps 99->98 sorry-carrying.
