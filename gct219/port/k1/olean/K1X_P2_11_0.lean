import K1Defs
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_11_2zzpzm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):(-2*Y11^2*w^2 - 2*Y11^2*w + 2*Y11*ax1*w^2 + 2*Y11*ax1*w + 2*Y11*br*w^2/3 + 2*Y11*br*w/3 + 2*Y11*br/3 - 2*Y11*bx1*w^2/3 - 2*Y11*bx1*w/3 - 2*Y11*bx1/3 - 2*Y11*sr*w^2/3 - 2*Y11*sr*w/3 - 2*Y11*sr/3 + 2*Y11*sx1*w^2/3 + 2*Y11*sx1*w/3 + 2*Y11*sx1/3 - 2*Y11*w^2 - 2*Y11*w - 2*ax1^2*w^2 - 2*ax1^2*w - 4*ax1*br*w^2/3 - 4*ax1*br*w/3 - 4*ax1*br/3 + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 + 4*ax1*sr*w^2/3 + 4*ax1*sr*w/3 + 4*ax1*sr/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 + 4*ax1*w^2 + 4*ax1*w + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 - 4*br*bx1*w^2/3 - 4*br*bx1*w/3 - 4*br*bx1/3 + 4*br*sr*w^2/3 + 4*br*sr*w/3 - 2*br*sr/3 - 4*br*sx1*w^2/3 - 4*br*sx1*w/3 + 2*br*sx1/3 + 4*br*w^2/3 + 4*br*w/3 + 4*br/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 - 4*bx1*sr*w^2/3 - 4*bx1*sr*w/3 + 2*bx1*sr/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 - 4*bx1*w^2/3 - 4*bx1*w/3 - 4*bx1/3 - 4*sr*w^2/3 - 4*sr*w/3 - 4*sr/3 + 4*sx1*w^2/3 + 4*sx1*w/3 + 4*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (1) (0) (-1)).2.1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_11_2zzpzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):(-2*Y11^2*w^2 - 2*Y11^2*w + 2*Y11*ax1*w^2 + 2*Y11*ax1*w - 2*Y11*br*w^2/3 - 2*Y11*br*w/3 - 2*Y11*br/3 - 2*Y11*bx1*w^2/3 - 2*Y11*bx1*w/3 - 2*Y11*bx1/3 + 2*Y11*sr*w^2/3 + 2*Y11*sr*w/3 + 2*Y11*sr/3 + 2*Y11*sx1*w^2/3 + 2*Y11*sx1*w/3 + 2*Y11*sx1/3 + 2*Y11*w^2 + 2*Y11*w - 2*ax1^2*w^2 - 2*ax1^2*w + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 - 4*ax1*sr*w^2/3 - 4*ax1*sr*w/3 - 4*ax1*sr/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 - 4*ax1*w^2 - 4*ax1*w + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*sr*w^2/3 + 4*br*sr*w/3 - 2*br*sr/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 + 4*br*w^2/3 + 4*br*w/3 + 4*br/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 + 4*bx1*sr*w^2/3 + 4*bx1*sr*w/3 - 2*bx1*sr/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 + 4*bx1*w^2/3 + 4*bx1*w/3 + 4*bx1/3 - 4*sr*w^2/3 - 4*sr*w/3 - 4*sr/3 - 4*sx1*w^2/3 - 4*sx1*w/3 - 4*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (1) (0) (1)).2.1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_11_3zppzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):(2*Y01^2*w^2 + 2*Y01^2*w + 4*Y01*Y11*w^2 + 4*Y01*Y11*w - 2*Y01*ax0*w^2 - 2*Y01*ax0*w - 2*Y01*ax1*w^2 - 2*Y01*ax1*w + 2*Y01*br*w^2/3 + 2*Y01*br*w/3 + 2*Y01*br/3 + 2*Y01*bx0*w^2/3 + 2*Y01*bx0*w/3 + 2*Y01*bx0/3 + 2*Y01*bx1*w^2/3 + 2*Y01*bx1*w/3 + 2*Y01*bx1/3 - 2*Y01*sr*w^2/3 - 2*Y01*sr*w/3 - 2*Y01*sr/3 - 2*Y01*sx0*w^2/3 - 2*Y01*sx0*w/3 - 2*Y01*sx0/3 - 2*Y01*sx1*w^2/3 - 2*Y01*sx1*w/3 - 2*Y01*sx1/3 - 4*Y01*w^2 - 4*Y01*w + 2*Y11^2*w^2 + 2*Y11^2*w - 2*Y11*ax0*w^2 - 2*Y11*ax0*w - 2*Y11*ax1*w^2 - 2*Y11*ax1*w + 2*Y11*br*w^2/3 + 2*Y11*br*w/3 + 2*Y11*br/3 + 2*Y11*bx0*w^2/3 + 2*Y11*bx0*w/3 + 2*Y11*bx0/3 + 2*Y11*bx1*w^2/3 + 2*Y11*bx1*w/3 + 2*Y11*bx1/3 - 2*Y11*sr*w^2/3 - 2*Y11*sr*w/3 - 2*Y11*sr/3 - 2*Y11*sx0*w^2/3 - 2*Y11*sx0*w/3 - 2*Y11*sx0/3 - 2*Y11*sx1*w^2/3 - 2*Y11*sx1*w/3 - 2*Y11*sx1/3 - 4*Y11*w^2 - 4*Y11*w + 2*ax0^2*w^2 + 2*ax0^2*w + 4*ax0*ax1*w^2 + 4*ax0*ax1*w - 4*ax0*br*w^2/3 - 4*ax0*br*w/3 - 4*ax0*br/3 - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 - 4*ax0*bx1*w^2/3 - 4*ax0*bx1*w/3 - 4*ax0*bx1/3 + 4*ax0*sr*w^2/3 + 4*ax0*sr*w/3 + 4*ax0*sr/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*sx1*w^2/3 + 4*ax0*sx1*w/3 + 4*ax0*sx1/3 + 2*ax0*w^2 + 2*ax0*w + 2*ax1^2*w^2 + 2*ax1^2*w - 4*ax1*br*w^2/3 - 4*ax1*br*w/3 - 4*ax1*br/3 - 4*ax1*bx0*w^2/3 - 4*ax1*bx0*w/3 - 4*ax1*bx0/3 - 4*ax1*bx1*w^2/3 - 4*ax1*bx1*w/3 - 4*ax1*bx1/3 + 4*ax1*sr*w^2/3 + 4*ax1*sr*w/3 + 4*ax1*sr/3 + 4*ax1*sx0*w^2/3 + 4*ax1*sx0*w/3 + 4*ax1*sx0/3 + 4*ax1*sx1*w^2/3 + 4*ax1*sx1*w/3 + 4*ax1*sx1/3 + 2*ax1*w^2 + 2*ax1*w - 2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*bx0*w^2/3 - 4*br*bx0*w/3 - 4*br*bx0/3 - 4*br*bx1*w^2/3 - 4*br*bx1*w/3 - 4*br*bx1/3 - 4*br*sr*w^2/3 - 4*br*sr*w/3 + 2*br*sr/3 - 4*br*sx0*w^2/3 - 4*br*sx0*w/3 + 2*br*sx0/3 - 4*br*sx1*w^2/3 - 4*br*sx1*w/3 + 2*br*sx1/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*bx1*w^2/3 - 4*bx0*bx1*w/3 - 4*bx0*bx1/3 - 4*bx0*sr*w^2/3 - 4*bx0*sr*w/3 + 2*bx0*sr/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*sx1*w^2/3 - 4*bx0*sx1*w/3 + 2*bx0*sx1/3 - 2*bx0*w^2/3 - 2*bx0*w/3 - 2*bx0/3 - 2*bx1^2*w^2/3 - 2*bx1^2*w/3 - 2*bx1^2/3 - 4*bx1*sr*w^2/3 - 4*bx1*sr*w/3 + 2*bx1*sr/3 - 4*bx1*sx0*w^2/3 - 4*bx1*sx0*w/3 + 2*bx1*sx0/3 - 4*bx1*sx1*w^2/3 - 4*bx1*sx1*w/3 + 2*bx1*sx1/3 - 2*bx1*w^2/3 - 2*bx1*w/3 - 2*bx1/3 + 2*sr*w^2/3 + 2*sr*w/3 + 2*sr/3 + 2*sx0*w^2/3 + 2*sx0*w/3 + 2*sx0/3 + 2*sx1*w^2/3 + 2*sx1*w/3 + 2*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (1) (0) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_11_3zppzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):(2*Y01^2*w^2 + 2*Y01^2*w + 4*Y01*Y11*w^2 + 4*Y01*Y11*w - 2*Y01*ax0*w^2 - 2*Y01*ax0*w - 2*Y01*ax1*w^2 - 2*Y01*ax1*w + 2*Y01*bx0*w^2/3 + 2*Y01*bx0*w/3 + 2*Y01*bx0/3 + 2*Y01*bx1*w^2/3 + 2*Y01*bx1*w/3 + 2*Y01*bx1/3 - 2*Y01*sx0*w^2/3 - 2*Y01*sx0*w/3 - 2*Y01*sx0/3 - 2*Y01*sx1*w^2/3 - 2*Y01*sx1*w/3 - 2*Y01*sx1/3 - 2*Y01*w^2 - 2*Y01*w + 2*Y11^2*w^2 + 2*Y11^2*w - 2*Y11*ax0*w^2 - 2*Y11*ax0*w - 2*Y11*ax1*w^2 - 2*Y11*ax1*w + 2*Y11*bx0*w^2/3 + 2*Y11*bx0*w/3 + 2*Y11*bx0/3 + 2*Y11*bx1*w^2/3 + 2*Y11*bx1*w/3 + 2*Y11*bx1/3 - 2*Y11*sx0*w^2/3 - 2*Y11*sx0*w/3 - 2*Y11*sx0/3 - 2*Y11*sx1*w^2/3 - 2*Y11*sx1*w/3 - 2*Y11*sx1/3 - 2*Y11*w^2 - 2*Y11*w + 2*ax0^2*w^2 + 2*ax0^2*w + 4*ax0*ax1*w^2 + 4*ax0*ax1*w - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 - 4*ax0*bx1*w^2/3 - 4*ax0*bx1*w/3 - 4*ax0*bx1/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*sx1*w^2/3 + 4*ax0*sx1*w/3 + 4*ax0*sx1/3 - 2*ax0*w^2 - 2*ax0*w + 2*ax1^2*w^2 + 2*ax1^2*w - 4*ax1*bx0*w^2/3 - 4*ax1*bx0*w/3 - 4*ax1*bx0/3 - 4*ax1*bx1*w^2/3 - 4*ax1*bx1*w/3 - 4*ax1*bx1/3 + 4*ax1*sx0*w^2/3 + 4*ax1*sx0*w/3 + 4*ax1*sx0/3 + 4*ax1*sx1*w^2/3 + 4*ax1*sx1*w/3 + 4*ax1*sx1/3 - 2*ax1*w^2 - 2*ax1*w - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*bx1*w^2/3 - 4*bx0*bx1*w/3 - 4*bx0*bx1/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*sx1*w^2/3 - 4*bx0*sx1*w/3 + 2*bx0*sx1/3 + 2*bx0*w^2/3 + 2*bx0*w/3 + 2*bx0/3 - 2*bx1^2*w^2/3 - 2*bx1^2*w/3 - 2*bx1^2/3 - 4*bx1*sx0*w^2/3 - 4*bx1*sx0*w/3 + 2*bx1*sx0/3 - 4*bx1*sx1*w^2/3 - 4*bx1*sx1*w/3 + 2*bx1*sx1/3 + 2*bx1*w^2/3 + 2*bx1*w/3 + 2*bx1/3 - 2*sx0*w^2/3 - 2*sx0*w/3 - 2*sx0/3 - 2*sx1*w^2/3 - 2*sx1*w/3 - 2*sx1/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (1) (0) (0)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_11_3zpzzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):(2*Y01^2*w^2 + 2*Y01^2*w - 2*Y01*ax0*w^2 - 2*Y01*ax0*w + 2*Y01*br*w^2/3 + 2*Y01*br*w/3 + 2*Y01*br/3 + 2*Y01*bx0*w^2/3 + 2*Y01*bx0*w/3 + 2*Y01*bx0/3 - 2*Y01*sr*w^2/3 - 2*Y01*sr*w/3 - 2*Y01*sr/3 - 2*Y01*sx0*w^2/3 - 2*Y01*sx0*w/3 - 2*Y01*sx0/3 - 2*Y01*w^2 - 2*Y01*w + 2*ax0^2*w^2 + 2*ax0^2*w - 4*ax0*br*w^2/3 - 4*ax0*br*w/3 - 4*ax0*br/3 - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sr*w^2/3 + 4*ax0*sr*w/3 + 4*ax0*sr/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*w^2 + 4*ax0*w - 2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*bx0*w^2/3 - 4*br*bx0*w/3 - 4*br*bx0/3 - 4*br*sr*w^2/3 - 4*br*sr*w/3 + 2*br*sr/3 - 4*br*sx0*w^2/3 - 4*br*sx0*w/3 + 2*br*sx0/3 - 4*br*w^2/3 - 4*br*w/3 - 4*br/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sr*w^2/3 - 4*bx0*sr*w/3 + 2*bx0*sr/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*w^2/3 - 4*bx0*w/3 - 4*bx0/3 + 4*sr*w^2/3 + 4*sr*w/3 + 4*sr/3 + 4*sx0*w^2/3 + 4*sx0*w/3 + 4*sx0/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (0) (0) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_11_3zpzzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):(2*Y01^2*w^2 + 2*Y01^2*w - 2*Y01*ax0*w^2 - 2*Y01*ax0*w + 2*Y01*bx0*w^2/3 + 2*Y01*bx0*w/3 + 2*Y01*bx0/3 - 2*Y01*sx0*w^2/3 - 2*Y01*sx0*w/3 - 2*Y01*sx0/3 + 2*ax0^2*w^2 + 2*ax0^2*w - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 2*w^2 - 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (0) (0) (0)).2.2
 simp only [k1dP] at p
 linear_combination p

end Ac.Af
end PEqualNP.Outside.L_gct_215
