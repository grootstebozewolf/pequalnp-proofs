import K1Defs
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_2zzzpm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w + 4*Y20*ax2*br*w^2/3 + 4*Y20*ax2*br*w/3 + 4*Y20*ax2*br/3 - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 - 2*Y20*ax2*w^2/3 - 2*Y20*ax2*w/3 - 2*Y20*ax2/3 - 2*Y20*br^2*w^2/3 - 2*Y20*br^2*w/3 - 2*Y20*br^2/3 + 4*Y20*br*bx2*w^2/3 + 4*Y20*br*bx2*w/3 + 4*Y20*br*bx2/3 + 4*Y20*br*sx2*w^2/3 + 4*Y20*br*sx2*w/3 - 2*Y20*br*sx2/3 - 2*Y20*br*w^2 - 2*Y20*br*w - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 + 2*Y20*bx2*w^2 + 2*Y20*bx2*w + 2*Y20*sx2*w^2/3 + 2*Y20*sx2*w/3 - Y20*sx2/3 - 4*Y20*w^2/3 - 4*Y20*w/3 - Y20/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (0) (1) (-1)).2.1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_2zzzpp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w - 4*Y20*ax2*br*w^2/3 - 4*Y20*ax2*br*w/3 - 4*Y20*ax2*br/3 - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 + 2*Y20*ax2*w^2 + 2*Y20*ax2*w + 2*Y20*ax2 - 2*Y20*br^2*w^2/3 - 2*Y20*br^2*w/3 - 2*Y20*br^2/3 - 4*Y20*br*bx2*w^2/3 - 4*Y20*br*bx2*w/3 - 4*Y20*br*bx2/3 - 4*Y20*br*sx2*w^2/3 - 4*Y20*br*sx2*w/3 + 2*Y20*br*sx2/3 - 2*Y20*br*w^2/3 - 2*Y20*br*w/3 + 4*Y20*br/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 - 2*Y20*bx2*w^2/3 - 2*Y20*bx2*w/3 + 4*Y20*bx2/3 + 2*Y20*sx2*w^2/3 + 2*Y20*sx2*w/3 - Y20*sx2/3 - Y20:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (0) (1) (1)).2.1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_2zzzpz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 + 2*Y20*ax2*w^2/3 + 2*Y20*ax2*w/3 + 2*Y20*ax2/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 + 2*Y20*bx2*w^2/3 + 2*Y20*bx2*w/3 + 2*Y20*bx2/3 + 2*Y20*sx2*w^2/3 + 2*Y20*sx2*w/3 - Y20*sx2/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (0) (1) (0)).2.1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_3zpzzm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y00^3*w^2 - 2*Y00^3*w + 2*Y00*ax0^2*w^2 + 2*Y00*ax0^2*w + 4*Y00*ax0*br*w^2/3 + 4*Y00*ax0*br*w/3 + 4*Y00*ax0*br/3 - 4*Y00*ax0*bx0*w^2/3 - 4*Y00*ax0*bx0*w/3 - 4*Y00*ax0*bx0/3 + 4*Y00*ax0*sx0*w^2/3 + 4*Y00*ax0*sx0*w/3 + 4*Y00*ax0*sx0/3 - 10*Y00*ax0*w^2/3 - 10*Y00*ax0*w/3 - 4*Y00*ax0/3 - 2*Y00*br^2*w^2/3 - 2*Y00*br^2*w/3 - 2*Y00*br^2/3 + 4*Y00*br*bx0*w^2/3 + 4*Y00*br*bx0*w/3 + 4*Y00*br*bx0/3 + 4*Y00*br*sx0*w^2/3 + 4*Y00*br*sx0*w/3 - 2*Y00*br*sx0/3 - 2*Y00*br*w^2 - 2*Y00*br*w - 2*Y00*bx0^2*w^2/3 - 2*Y00*bx0^2*w/3 - 2*Y00*bx0^2/3 - 4*Y00*bx0*sx0*w^2/3 - 4*Y00*bx0*sx0*w/3 + 2*Y00*bx0*sx0/3 + 2*Y00*bx0*w^2 + 2*Y00*bx0*w - 2*Y00*sx0*w^2/3 - 2*Y00*sx0*w/3 - 2*Y00*sx0/3 + 8*Y00*w^2/3 + 8*Y00*w/3 + 2*Y00/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (0) (0) (-1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_3zpzzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y00^3*w^2 - 2*Y00^3*w + 2*Y00*ax0^2*w^2 + 2*Y00*ax0^2*w - 4*Y00*ax0*br*w^2/3 - 4*Y00*ax0*br*w/3 - 4*Y00*ax0*br/3 - 4*Y00*ax0*bx0*w^2/3 - 4*Y00*ax0*bx0*w/3 - 4*Y00*ax0*bx0/3 + 4*Y00*ax0*sx0*w^2/3 + 4*Y00*ax0*sx0*w/3 + 4*Y00*ax0*sx0/3 - 2*Y00*ax0*w^2/3 - 2*Y00*ax0*w/3 + 4*Y00*ax0/3 - 2*Y00*br^2*w^2/3 - 2*Y00*br^2*w/3 - 2*Y00*br^2/3 - 4*Y00*br*bx0*w^2/3 - 4*Y00*br*bx0*w/3 - 4*Y00*br*bx0/3 - 4*Y00*br*sx0*w^2/3 - 4*Y00*br*sx0*w/3 + 2*Y00*br*sx0/3 - 2*Y00*br*w^2/3 - 2*Y00*br*w/3 + 4*Y00*br/3 - 2*Y00*bx0^2*w^2/3 - 2*Y00*bx0^2*w/3 - 2*Y00*bx0^2/3 - 4*Y00*bx0*sx0*w^2/3 - 4*Y00*bx0*sx0*w/3 + 2*Y00*bx0*sx0/3 - 2*Y00*bx0*w^2/3 - 2*Y00*bx0*w/3 + 4*Y00*bx0/3 - 2*Y00*sx0*w^2/3 - 2*Y00*sx0*w/3 - 2*Y00*sx0/3 + 4*Y00*w^2/3 + 4*Y00*w/3 - 2*Y00/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (0) (0) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_3zpzzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y00^3*w^2 - 2*Y00^3*w + 2*Y00*ax0^2*w^2 + 2*Y00*ax0^2*w - 4*Y00*ax0*bx0*w^2/3 - 4*Y00*ax0*bx0*w/3 - 4*Y00*ax0*bx0/3 + 4*Y00*ax0*sx0*w^2/3 + 4*Y00*ax0*sx0*w/3 + 4*Y00*ax0*sx0/3 - 2*Y00*ax0*w^2 - 2*Y00*ax0*w - 2*Y00*bx0^2*w^2/3 - 2*Y00*bx0^2*w/3 - 2*Y00*bx0^2/3 - 4*Y00*bx0*sx0*w^2/3 - 4*Y00*bx0*sx0*w/3 + 2*Y00*bx0*sx0/3 + 2*Y00*bx0*w^2/3 + 2*Y00*bx0*w/3 + 2*Y00*bx0/3 - 2*Y00*sx0*w^2/3 - 2*Y00*sx0*w/3 - 2*Y00*sx0/3 + 2*Y00*w^2 + 2*Y00*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (0) (0) (0)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_3zzzpm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20^2*w^2/3 + 2*Y20^2*w/3 + 2*Y20^2/3 + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w + 4*Y20*ax2*br*w^2/3 + 4*Y20*ax2*br*w/3 + 4*Y20*ax2*br/3 - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 - 4*Y20*ax2*w^2/3 - 4*Y20*ax2*w/3 - 4*Y20*ax2/3 - 2*Y20*br^2*w^2/3 - 2*Y20*br^2*w/3 - 2*Y20*br^2/3 + 4*Y20*br*bx2*w^2/3 + 4*Y20*br*bx2*w/3 + 4*Y20*br*bx2/3 + 4*Y20*br*sx2*w^2/3 + 4*Y20*br*sx2*w/3 - 2*Y20*br*sx2/3 - 4*Y20*br*w^2/3 - 4*Y20*br*w/3 + 2*Y20*br/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 + 4*Y20*bx2*w^2/3 + 4*Y20*bx2*w/3 - 2*Y20*bx2/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 - 4*ax2*br*w^2/3 - 4*ax2*br*w/3 - 4*ax2*br/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 4*ax2*w^2/3 - 4*ax2*w/3 + 2*ax2/3 - 2*br^2*w^2 - 2*br^2*w + 4*br*bx2*w^2 + 4*br*bx2*w + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 + 4*br*sx2/3 - 4*br*w^2/3 - 4*br*w/3 - 4*br/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (0) (1) (-1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_3zzzpp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20^2*w^2/3 + 2*Y20^2*w/3 + 2*Y20^2/3 + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w - 4*Y20*ax2*br*w^2/3 - 4*Y20*ax2*br*w/3 - 4*Y20*ax2*br/3 - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 + 4*Y20*ax2*w^2/3 + 4*Y20*ax2*w/3 + 4*Y20*ax2/3 - 2*Y20*br^2*w^2/3 - 2*Y20*br^2*w/3 - 2*Y20*br^2/3 - 4*Y20*br*bx2*w^2/3 - 4*Y20*br*bx2*w/3 - 4*Y20*br*bx2/3 - 4*Y20*br*sx2*w^2/3 - 4*Y20*br*sx2*w/3 + 2*Y20*br*sx2/3 - 4*Y20*br*w^2/3 - 4*Y20*br*w/3 + 2*Y20*br/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 - 4*Y20*bx2*w^2/3 - 4*Y20*bx2*w/3 + 2*Y20*bx2/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 + 4*ax2*w^2/3 + 4*ax2*w/3 - 2*ax2/3 - 2*br^2*w^2 - 2*br^2*w - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 - 4*br*w^2/3 - 4*br*w/3 - 4*br/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 - 4*bx2*w^2/3 - 4*bx2*w/3 - 4*bx2/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (0) (1) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_00_3zzzpz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20^2*w^2/3 + 2*Y20^2*w/3 + 2*Y20^2/3 + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (0) (1) (0)).2.2
 simp only [k1dP] at p
 linear_combination p

end Ac.Af
end PEqualNP.Outside.L_gct_215
