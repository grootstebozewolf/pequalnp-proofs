import K1Defs
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_21_1zzpzm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=1):(2*Y12^2*w^2/3 + 2*Y12^2*w/3 + 2*Y12^2/3 - 2*Y12*ax1*w^2/3 - 2*Y12*ax1*w/3 - 2*Y12*ax1/3 + 2*Y12*br*w^2/3 + 2*Y12*br*w/3 + 2*Y12*br/3 - 2*Y12*bx1*w^2/3 - 2*Y12*bx1*w/3 - 2*Y12*bx1/3 + 2*Y12*sr*w^2/3 + 2*Y12*sr*w/3 - Y12*sr/3 - 2*Y12*sx1*w^2/3 - 2*Y12*sx1*w/3 + Y12*sx1/3 + 2*Y12*w^2/3 + 2*Y12*w/3 + 2*Y12/3 - 2*ax1^2*w^2 - 2*ax1^2*w - 4*ax1*br*w^2/3 - 4*ax1*br*w/3 - 4*ax1*br/3 + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 + 4*ax1*sr*w^2/3 + 4*ax1*sr*w/3 + 4*ax1*sr/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 + 4*ax1*w^2 + 4*ax1*w + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 - 4*br*bx1*w^2/3 - 4*br*bx1*w/3 - 4*br*bx1/3 + 4*br*sr*w^2/3 + 4*br*sr*w/3 - 2*br*sr/3 - 4*br*sx1*w^2/3 - 4*br*sx1*w/3 + 2*br*sx1/3 + 4*br*w^2/3 + 4*br*w/3 + 4*br/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 - 4*bx1*sr*w^2/3 - 4*bx1*sr*w/3 + 2*bx1*sr/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 - 4*bx1*w^2/3 - 4*bx1*w/3 - 4*bx1/3 - 4*sr*w^2/3 - 4*sr*w/3 - 4*sr/3 + 4*sx1*w^2/3 + 4*sx1*w/3 + 4*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (1) (0) (-1)).1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_21_1zzpzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=1):(2*Y12^2*w^2/3 + 2*Y12^2*w/3 + 2*Y12^2/3 - 2*Y12*ax1*w^2/3 - 2*Y12*ax1*w/3 - 2*Y12*ax1/3 - 2*Y12*br*w^2/3 - 2*Y12*br*w/3 - 2*Y12*br/3 - 2*Y12*bx1*w^2/3 - 2*Y12*bx1*w/3 - 2*Y12*bx1/3 - 2*Y12*sr*w^2/3 - 2*Y12*sr*w/3 + Y12*sr/3 - 2*Y12*sx1*w^2/3 - 2*Y12*sx1*w/3 + Y12*sx1/3 - 2*Y12*w^2/3 - 2*Y12*w/3 - 2*Y12/3 - 2*ax1^2*w^2 - 2*ax1^2*w + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 - 4*ax1*sr*w^2/3 - 4*ax1*sr*w/3 - 4*ax1*sr/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 - 4*ax1*w^2 - 4*ax1*w + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*sr*w^2/3 + 4*br*sr*w/3 - 2*br*sr/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 + 4*br*w^2/3 + 4*br*w/3 + 4*br/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 + 4*bx1*sr*w^2/3 + 4*bx1*sr*w/3 - 2*bx1*sr/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 + 4*bx1*w^2/3 + 4*bx1*w/3 + 4*bx1/3 - 4*sr*w^2/3 - 4*sr*w/3 - 4*sr/3 - 4*sx1*w^2/3 - 4*sx1*w/3 - 4*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P3 at HP
 have p:=(HP (0) (0) (1) (0) (1)).1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_21_3zppzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=1):(-2*Y02^2*w^2/3 - 2*Y02^2*w/3 - 2*Y02^2/3 - 4*Y02*Y12*w^2/3 - 4*Y02*Y12*w/3 - 4*Y02*Y12/3 + 2*Y02*ax0*w^2/3 + 2*Y02*ax0*w/3 + 2*Y02*ax0/3 + 2*Y02*ax1*w^2/3 + 2*Y02*ax1*w/3 + 2*Y02*ax1/3 + 2*Y02*br*w^2/3 + 2*Y02*br*w/3 + 2*Y02*br/3 + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 + 2*Y02*bx1*w^2/3 + 2*Y02*bx1*w/3 + 2*Y02*bx1/3 + 2*Y02*sr*w^2/3 + 2*Y02*sr*w/3 - Y02*sr/3 + 2*Y02*sx0*w^2/3 + 2*Y02*sx0*w/3 - Y02*sx0/3 + 2*Y02*sx1*w^2/3 + 2*Y02*sx1*w/3 - Y02*sx1/3 + 4*Y02*w^2/3 + 4*Y02*w/3 + 4*Y02/3 - 2*Y12^2*w^2/3 - 2*Y12^2*w/3 - 2*Y12^2/3 + 2*Y12*ax0*w^2/3 + 2*Y12*ax0*w/3 + 2*Y12*ax0/3 + 2*Y12*ax1*w^2/3 + 2*Y12*ax1*w/3 + 2*Y12*ax1/3 + 2*Y12*br*w^2/3 + 2*Y12*br*w/3 + 2*Y12*br/3 + 2*Y12*bx0*w^2/3 + 2*Y12*bx0*w/3 + 2*Y12*bx0/3 + 2*Y12*bx1*w^2/3 + 2*Y12*bx1*w/3 + 2*Y12*bx1/3 + 2*Y12*sr*w^2/3 + 2*Y12*sr*w/3 - Y12*sr/3 + 2*Y12*sx0*w^2/3 + 2*Y12*sx0*w/3 - Y12*sx0/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 - Y12*sx1/3 + 4*Y12*w^2/3 + 4*Y12*w/3 + 4*Y12/3 + 2*ax0^2*w^2 + 2*ax0^2*w + 4*ax0*ax1*w^2 + 4*ax0*ax1*w - 4*ax0*br*w^2/3 - 4*ax0*br*w/3 - 4*ax0*br/3 - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 - 4*ax0*bx1*w^2/3 - 4*ax0*bx1*w/3 - 4*ax0*bx1/3 + 4*ax0*sr*w^2/3 + 4*ax0*sr*w/3 + 4*ax0*sr/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*sx1*w^2/3 + 4*ax0*sx1*w/3 + 4*ax0*sx1/3 + 2*ax0*w^2 + 2*ax0*w + 2*ax1^2*w^2 + 2*ax1^2*w - 4*ax1*br*w^2/3 - 4*ax1*br*w/3 - 4*ax1*br/3 - 4*ax1*bx0*w^2/3 - 4*ax1*bx0*w/3 - 4*ax1*bx0/3 - 4*ax1*bx1*w^2/3 - 4*ax1*bx1*w/3 - 4*ax1*bx1/3 + 4*ax1*sr*w^2/3 + 4*ax1*sr*w/3 + 4*ax1*sr/3 + 4*ax1*sx0*w^2/3 + 4*ax1*sx0*w/3 + 4*ax1*sx0/3 + 4*ax1*sx1*w^2/3 + 4*ax1*sx1*w/3 + 4*ax1*sx1/3 + 2*ax1*w^2 + 2*ax1*w - 2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*bx0*w^2/3 - 4*br*bx0*w/3 - 4*br*bx0/3 - 4*br*bx1*w^2/3 - 4*br*bx1*w/3 - 4*br*bx1/3 - 4*br*sr*w^2/3 - 4*br*sr*w/3 + 2*br*sr/3 - 4*br*sx0*w^2/3 - 4*br*sx0*w/3 + 2*br*sx0/3 - 4*br*sx1*w^2/3 - 4*br*sx1*w/3 + 2*br*sx1/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*bx1*w^2/3 - 4*bx0*bx1*w/3 - 4*bx0*bx1/3 - 4*bx0*sr*w^2/3 - 4*bx0*sr*w/3 + 2*bx0*sr/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*sx1*w^2/3 - 4*bx0*sx1*w/3 + 2*bx0*sx1/3 - 2*bx0*w^2/3 - 2*bx0*w/3 - 2*bx0/3 - 2*bx1^2*w^2/3 - 2*bx1^2*w/3 - 2*bx1^2/3 - 4*bx1*sr*w^2/3 - 4*bx1*sr*w/3 + 2*bx1*sr/3 - 4*bx1*sx0*w^2/3 - 4*bx1*sx0*w/3 + 2*bx1*sx0/3 - 4*bx1*sx1*w^2/3 - 4*bx1*sx1*w/3 + 2*bx1*sx1/3 - 2*bx1*w^2/3 - 2*bx1*w/3 - 2*bx1/3 + 2*sr*w^2/3 + 2*sr*w/3 + 2*sr/3 + 2*sx0*w^2/3 + 2*sx0*w/3 + 2*sx0/3 + 2*sx1*w^2/3 + 2*sx1*w/3 + 2*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (1) (0) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_21_3zppzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=1):(-2*Y02^2*w^2/3 - 2*Y02^2*w/3 - 2*Y02^2/3 - 4*Y02*Y12*w^2/3 - 4*Y02*Y12*w/3 - 4*Y02*Y12/3 + 2*Y02*ax0*w^2/3 + 2*Y02*ax0*w/3 + 2*Y02*ax0/3 + 2*Y02*ax1*w^2/3 + 2*Y02*ax1*w/3 + 2*Y02*ax1/3 + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 + 2*Y02*bx1*w^2/3 + 2*Y02*bx1*w/3 + 2*Y02*bx1/3 + 2*Y02*sx0*w^2/3 + 2*Y02*sx0*w/3 - Y02*sx0/3 + 2*Y02*sx1*w^2/3 + 2*Y02*sx1*w/3 - Y02*sx1/3 + 2*Y02*w^2/3 + 2*Y02*w/3 + 2*Y02/3 - 2*Y12^2*w^2/3 - 2*Y12^2*w/3 - 2*Y12^2/3 + 2*Y12*ax0*w^2/3 + 2*Y12*ax0*w/3 + 2*Y12*ax0/3 + 2*Y12*ax1*w^2/3 + 2*Y12*ax1*w/3 + 2*Y12*ax1/3 + 2*Y12*bx0*w^2/3 + 2*Y12*bx0*w/3 + 2*Y12*bx0/3 + 2*Y12*bx1*w^2/3 + 2*Y12*bx1*w/3 + 2*Y12*bx1/3 + 2*Y12*sx0*w^2/3 + 2*Y12*sx0*w/3 - Y12*sx0/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 - Y12*sx1/3 + 2*Y12*w^2/3 + 2*Y12*w/3 + 2*Y12/3 + 2*ax0^2*w^2 + 2*ax0^2*w + 4*ax0*ax1*w^2 + 4*ax0*ax1*w - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 - 4*ax0*bx1*w^2/3 - 4*ax0*bx1*w/3 - 4*ax0*bx1/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*sx1*w^2/3 + 4*ax0*sx1*w/3 + 4*ax0*sx1/3 - 2*ax0*w^2 - 2*ax0*w + 2*ax1^2*w^2 + 2*ax1^2*w - 4*ax1*bx0*w^2/3 - 4*ax1*bx0*w/3 - 4*ax1*bx0/3 - 4*ax1*bx1*w^2/3 - 4*ax1*bx1*w/3 - 4*ax1*bx1/3 + 4*ax1*sx0*w^2/3 + 4*ax1*sx0*w/3 + 4*ax1*sx0/3 + 4*ax1*sx1*w^2/3 + 4*ax1*sx1*w/3 + 4*ax1*sx1/3 - 2*ax1*w^2 - 2*ax1*w - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*bx1*w^2/3 - 4*bx0*bx1*w/3 - 4*bx0*bx1/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*sx1*w^2/3 - 4*bx0*sx1*w/3 + 2*bx0*sx1/3 + 2*bx0*w^2/3 + 2*bx0*w/3 + 2*bx0/3 - 2*bx1^2*w^2/3 - 2*bx1^2*w/3 - 2*bx1^2/3 - 4*bx1*sx0*w^2/3 - 4*bx1*sx0*w/3 + 2*bx1*sx0/3 - 4*bx1*sx1*w^2/3 - 4*bx1*sx1*w/3 + 2*bx1*sx1/3 + 2*bx1*w^2/3 + 2*bx1*w/3 + 2*bx1/3 - 2*sx0*w^2/3 - 2*sx0*w/3 - 2*sx0/3 - 2*sx1*w^2/3 - 2*sx1*w/3 - 2*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (1) (0) (0)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_21_3zpzzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=1):(-2*Y02^2*w^2/3 - 2*Y02^2*w/3 - 2*Y02^2/3 + 2*Y02*ax0*w^2/3 + 2*Y02*ax0*w/3 + 2*Y02*ax0/3 + 2*Y02*br*w^2/3 + 2*Y02*br*w/3 + 2*Y02*br/3 + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 + 2*Y02*sr*w^2/3 + 2*Y02*sr*w/3 - Y02*sr/3 + 2*Y02*sx0*w^2/3 + 2*Y02*sx0*w/3 - Y02*sx0/3 + 2*Y02*w^2/3 + 2*Y02*w/3 + 2*Y02/3 + 2*ax0^2*w^2 + 2*ax0^2*w - 4*ax0*br*w^2/3 - 4*ax0*br*w/3 - 4*ax0*br/3 - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sr*w^2/3 + 4*ax0*sr*w/3 + 4*ax0*sr/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*w^2 + 4*ax0*w - 2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*bx0*w^2/3 - 4*br*bx0*w/3 - 4*br*bx0/3 - 4*br*sr*w^2/3 - 4*br*sr*w/3 + 2*br*sr/3 - 4*br*sx0*w^2/3 - 4*br*sx0*w/3 + 2*br*sx0/3 - 4*br*w^2/3 - 4*br*w/3 - 4*br/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sr*w^2/3 - 4*bx0*sr*w/3 + 2*bx0*sr/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*w^2/3 - 4*bx0*w/3 - 4*bx0/3 + 4*sr*w^2/3 + 4*sr*w/3 + 4*sr/3 + 4*sx0*w^2/3 + 4*sx0*w/3 + 4*sx0/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (0) (0) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P3_21_3zpzzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=1):(-2*Y02^2*w^2/3 - 2*Y02^2*w/3 - 2*Y02^2/3 + 2*Y02*ax0*w^2/3 + 2*Y02*ax0*w/3 + 2*Y02*ax0/3 + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 + 2*Y02*sx0*w^2/3 + 2*Y02*sx0*w/3 - Y02*sx0/3 + 2*ax0^2*w^2 + 2*ax0^2*w - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 2*w^2 - 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P3 at HP
 have p:=(HP (0) (1) (0) (0) (0)).2.2
 simp only [k1dP] at p
 linear_combination p

end Ac.Af
end PEqualNP.Outside.L_gct_215
