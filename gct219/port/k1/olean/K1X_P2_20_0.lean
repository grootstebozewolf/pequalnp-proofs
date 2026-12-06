import K1Defs
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_1zzppp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y12^2*w^2 - 2*Y12^2*w - 4*Y12*Y22*w^2 - 4*Y12*Y22*w + 2*Y12*ax1*w^2 + 2*Y12*ax1*w + 2*Y12*ax2*w^2 + 2*Y12*ax2*w - 2*Y12*br*w^2/3 - 2*Y12*br*w/3 - 2*Y12*br/3 - 2*Y12*bx1*w^2/3 - 2*Y12*bx1*w/3 - 2*Y12*bx1/3 - 2*Y12*bx2*w^2/3 - 2*Y12*bx2*w/3 - 2*Y12*bx2/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 + 2*Y12*sx1/3 + 2*Y12*sx2*w^2/3 + 2*Y12*sx2*w/3 + 2*Y12*sx2/3 - 2*Y22^2*w^2 - 2*Y22^2*w + 2*Y22*ax1*w^2 + 2*Y22*ax1*w + 2*Y22*ax2*w^2 + 2*Y22*ax2*w - 2*Y22*br*w^2/3 - 2*Y22*br*w/3 - 2*Y22*br/3 - 2*Y22*bx1*w^2/3 - 2*Y22*bx1*w/3 - 2*Y22*bx1/3 - 2*Y22*bx2*w^2/3 - 2*Y22*bx2*w/3 - 2*Y22*bx2/3 + 2*Y22*sx1*w^2/3 + 2*Y22*sx1*w/3 + 2*Y22*sx1/3 + 2*Y22*sx2*w^2/3 + 2*Y22*sx2*w/3 + 2*Y22*sx2/3 - 2*ax1^2*w^2 - 2*ax1^2*w - 4*ax1*ax2*w^2 - 4*ax1*ax2*w + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 + 4*ax1*bx2*w^2/3 + 4*ax1*bx2*w/3 + 4*ax1*bx2/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 - 4*ax1*sx2*w^2/3 - 4*ax1*sx2*w/3 - 4*ax1*sx2/3 - 2*ax1*w^2 - 2*ax1*w - 2*ax1 - 2*ax2^2*w^2 - 2*ax2^2*w + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*bx1*w^2/3 + 4*ax2*bx1*w/3 + 4*ax2*bx1/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 - 4*ax2*sx1*w^2/3 - 4*ax2*sx1*w/3 - 4*ax2*sx1/3 - 4*ax2*sx2*w^2/3 - 4*ax2*sx2*w/3 - 4*ax2*sx2/3 - 2*ax2*w^2 - 2*ax2*w - 2*ax2 + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*bx2*w^2/3 + 4*br*bx2*w/3 + 4*br*bx2/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 - 2*br*sx2/3 + 2*br*w^2/3 + 2*br*w/3 - 4*br/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 + 4*bx1*bx2*w^2/3 + 4*bx1*bx2*w/3 + 4*bx1*bx2/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 + 4*bx1*sx2*w^2/3 + 4*bx1*sx2*w/3 - 2*bx1*sx2/3 + 2*bx1*w^2/3 + 2*bx1*w/3 - 4*bx1/3 + 2*bx2^2*w^2/3 + 2*bx2^2*w/3 + 2*bx2^2/3 + 4*bx2*sx1*w^2/3 + 4*bx2*sx1*w/3 - 2*bx2*sx1/3 + 4*bx2*sx2*w^2/3 + 4*bx2*sx2*w/3 - 2*bx2*sx2/3 + 2*bx2*w^2/3 + 2*bx2*w/3 - 4*bx2/3 - 2*sx1*w^2/3 - 2*sx1*w/3 + sx1/3 - 2*sx2*w^2/3 - 2*sx2*w/3 + sx2/3 + 2*w^2 + 2*w + 1:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (1) (1) (1)).1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_1zzppz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y12^2*w^2 - 2*Y12^2*w - 4*Y12*Y22*w^2 - 4*Y12*Y22*w + 2*Y12*ax1*w^2 + 2*Y12*ax1*w + 2*Y12*ax2*w^2 + 2*Y12*ax2*w - 2*Y12*bx1*w^2/3 - 2*Y12*bx1*w/3 - 2*Y12*bx1/3 - 2*Y12*bx2*w^2/3 - 2*Y12*bx2*w/3 - 2*Y12*bx2/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 + 2*Y12*sx1/3 + 2*Y12*sx2*w^2/3 + 2*Y12*sx2*w/3 + 2*Y12*sx2/3 - 2*Y12*w^2/3 - 2*Y12*w/3 - 2*Y12/3 - 2*Y22^2*w^2 - 2*Y22^2*w + 2*Y22*ax1*w^2 + 2*Y22*ax1*w + 2*Y22*ax2*w^2 + 2*Y22*ax2*w - 2*Y22*bx1*w^2/3 - 2*Y22*bx1*w/3 - 2*Y22*bx1/3 - 2*Y22*bx2*w^2/3 - 2*Y22*bx2*w/3 - 2*Y22*bx2/3 + 2*Y22*sx1*w^2/3 + 2*Y22*sx1*w/3 + 2*Y22*sx1/3 + 2*Y22*sx2*w^2/3 + 2*Y22*sx2*w/3 + 2*Y22*sx2/3 - 2*Y22*w^2/3 - 2*Y22*w/3 - 2*Y22/3 - 2*ax1^2*w^2 - 2*ax1^2*w - 4*ax1*ax2*w^2 - 4*ax1*ax2*w + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 + 4*ax1*bx2*w^2/3 + 4*ax1*bx2*w/3 + 4*ax1*bx2/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 - 4*ax1*sx2*w^2/3 - 4*ax1*sx2*w/3 - 4*ax1*sx2/3 - 2*ax1*w^2/3 - 2*ax1*w/3 - 2*ax1/3 - 2*ax2^2*w^2 - 2*ax2^2*w + 4*ax2*bx1*w^2/3 + 4*ax2*bx1*w/3 + 4*ax2*bx1/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 - 4*ax2*sx1*w^2/3 - 4*ax2*sx1*w/3 - 4*ax2*sx1/3 - 4*ax2*sx2*w^2/3 - 4*ax2*sx2*w/3 - 4*ax2*sx2/3 - 2*ax2*w^2/3 - 2*ax2*w/3 - 2*ax2/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 + 4*bx1*bx2*w^2/3 + 4*bx1*bx2*w/3 + 4*bx1*bx2/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 + 4*bx1*sx2*w^2/3 + 4*bx1*sx2*w/3 - 2*bx1*sx2/3 - 2*bx1*w^2/3 - 2*bx1*w/3 - 2*bx1/3 + 2*bx2^2*w^2/3 + 2*bx2^2*w/3 + 2*bx2^2/3 + 4*bx2*sx1*w^2/3 + 4*bx2*sx1*w/3 - 2*bx2*sx1/3 + 4*bx2*sx2*w^2/3 + 4*bx2*sx2*w/3 - 2*bx2*sx2/3 - 2*bx2*w^2/3 - 2*bx2*w/3 - 2*bx2/3 - 2*sx1*w^2/3 - 2*sx1*w/3 + sx1/3 - 2*sx2*w^2/3 - 2*sx2*w/3 + sx2/3 + 8*w^2/3 + 8*w/3 + 2/3:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (1) (1) (0)).1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_1zzpzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y12^2*w^2 - 2*Y12^2*w + 2*Y12*ax1*w^2 + 2*Y12*ax1*w - 2*Y12*br*w^2/3 - 2*Y12*br*w/3 - 2*Y12*br/3 - 2*Y12*bx1*w^2/3 - 2*Y12*bx1*w/3 - 2*Y12*bx1/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 + 2*Y12*sx1/3 + 2*Y12*w^2/3 + 2*Y12*w/3 + 2*Y12/3 - 2*ax1^2*w^2 - 2*ax1^2*w + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 - 4*ax1*w^2/3 - 4*ax1*w/3 - 4*ax1/3 + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 + 4*br*w^2/3 + 4*br*w/3 - 2*br/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 + 4*bx1*w^2/3 + 4*bx1*w/3 - 2*bx1/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (1) (0) (1)).1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_1zzpzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(-2*Y12^2*w^2 - 2*Y12^2*w + 2*Y12*ax1*w^2 + 2*Y12*ax1*w - 2*Y12*bx1*w^2/3 - 2*Y12*bx1*w/3 - 2*Y12*bx1/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 + 2*Y12*sx1/3 - 2*ax1^2*w^2 - 2*ax1^2*w + 4*ax1*bx1*w^2/3 + 4*ax1*bx1*w/3 + 4*ax1*bx1/3 - 4*ax1*sx1*w^2/3 - 4*ax1*sx1*w/3 - 4*ax1*sx1/3 + 2*bx1^2*w^2/3 + 2*bx1^2*w/3 + 2*bx1^2/3 + 4*bx1*sx1*w^2/3 + 4*bx1*sx1*w/3 - 2*bx1*sx1/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (1) (0) (0)).1
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_3zpzzm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(2*Y02^2*w^2 + 2*Y02^2*w - 2*Y02*ax0*w^2 - 2*Y02*ax0*w - 2*Y02*br*w^2/3 - 2*Y02*br*w/3 - 2*Y02*br/3 + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 - 2*Y02*sx0*w^2/3 - 2*Y02*sx0*w/3 - 2*Y02*sx0/3 + 2*Y02*w^2/3 + 2*Y02*w/3 + 2*Y02/3 + 2*ax0^2*w^2 + 2*ax0^2*w + 4*ax0*br*w^2/3 + 4*ax0*br*w/3 + 4*ax0*br/3 - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 - 4*ax0*w^2/3 - 4*ax0*w/3 - 4*ax0/3 - 2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 + 4*br*bx0*w^2/3 + 4*br*bx0*w/3 + 4*br*bx0/3 + 4*br*sx0*w^2/3 + 4*br*sx0*w/3 - 2*br*sx0/3 - 4*br*w^2/3 - 4*br*w/3 + 2*br/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 + 4*bx0*w^2/3 + 4*bx0*w/3 - 2*bx0/3 - 2*w^2 - 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (0) (0) (-1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_3zpzzp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(2*Y02^2*w^2 + 2*Y02^2*w - 2*Y02*ax0*w^2 - 2*Y02*ax0*w + 2*Y02*br*w^2/3 + 2*Y02*br*w/3 + 2*Y02*br/3 + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 - 2*Y02*sx0*w^2/3 - 2*Y02*sx0*w/3 - 2*Y02*sx0/3 - 2*Y02*w^2/3 - 2*Y02*w/3 - 2*Y02/3 + 2*ax0^2*w^2 + 2*ax0^2*w - 4*ax0*br*w^2/3 - 4*ax0*br*w/3 - 4*ax0*br/3 - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 + 4*ax0*w^2/3 + 4*ax0*w/3 + 4*ax0/3 - 2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*bx0*w^2/3 - 4*br*bx0*w/3 - 4*br*bx0/3 - 4*br*sx0*w^2/3 - 4*br*sx0*w/3 + 2*br*sx0/3 - 4*br*w^2/3 - 4*br*w/3 + 2*br/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 4*bx0*w^2/3 - 4*bx0*w/3 + 2*bx0/3 - 2*w^2 - 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (0) (0) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_3zpzzz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(2*Y02^2*w^2 + 2*Y02^2*w - 2*Y02*ax0*w^2 - 2*Y02*ax0*w + 2*Y02*bx0*w^2/3 + 2*Y02*bx0*w/3 + 2*Y02*bx0/3 - 2*Y02*sx0*w^2/3 - 2*Y02*sx0*w/3 - 2*Y02*sx0/3 + 2*ax0^2*w^2 + 2*ax0^2*w - 4*ax0*bx0*w^2/3 - 4*ax0*bx0*w/3 - 4*ax0*bx0/3 + 4*ax0*sx0*w^2/3 + 4*ax0*sx0*w/3 + 4*ax0*sx0/3 - 2*bx0^2*w^2/3 - 2*bx0^2*w/3 - 2*bx0^2/3 - 4*bx0*sx0*w^2/3 - 4*bx0*sx0*w/3 + 2*bx0*sx0/3 - 2*w^2 - 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (1) (0) (0) (0)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_3zzzpm {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(2*Y22^2*w^2/3 + 2*Y22^2*w/3 + 2*Y22^2/3 - 2*Y22*ax2*w^2/3 - 2*Y22*ax2*w/3 - 2*Y22*ax2/3 + 2*Y22*br*w^2/3 + 2*Y22*br*w/3 + 2*Y22*br/3 - 2*Y22*bx2*w^2/3 - 2*Y22*bx2*w/3 - 2*Y22*bx2/3 - 2*Y22*sx2*w^2/3 - 2*Y22*sx2*w/3 + Y22*sx2/3 + 2*Y22*w^2/3 + 2*Y22*w/3 - Y22/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 - 4*ax2*br*w^2/3 - 4*ax2*br*w/3 - 4*ax2*br/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 4*ax2*w^2/3 - 4*ax2*w/3 + 2*ax2/3 - 2*br^2*w^2 - 2*br^2*w + 4*br*bx2*w^2 + 4*br*bx2*w + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 + 4*br*sx2/3 - 4*br*w^2/3 - 4*br*w/3 - 4*br/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (0) (1) (-1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_3zzzpp {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(2*Y22^2*w^2/3 + 2*Y22^2*w/3 + 2*Y22^2/3 - 2*Y22*ax2*w^2/3 - 2*Y22*ax2*w/3 - 2*Y22*ax2/3 - 2*Y22*br*w^2/3 - 2*Y22*br*w/3 - 2*Y22*br/3 - 2*Y22*bx2*w^2/3 - 2*Y22*bx2*w/3 - 2*Y22*bx2/3 - 2*Y22*sx2*w^2/3 - 2*Y22*sx2*w/3 + Y22*sx2/3 - 2*Y22*w^2/3 - 2*Y22*w/3 + Y22/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 + 4*ax2*w^2/3 + 4*ax2*w/3 - 2*ax2/3 - 2*br^2*w^2 - 2*br^2*w - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 - 4*br*w^2/3 - 4*br*w/3 - 4*br/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 - 4*bx2*w^2/3 - 4*bx2*w/3 - 4*bx2/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (0) (1) (1)).2.2
 simp only [k1dP] at p
 linear_combination p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1q_P2_20_3zzzpz {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):(2*Y22^2*w^2/3 + 2*Y22^2*w/3 + 2*Y22^2/3 - 2*Y22*ax2*w^2/3 - 2*Y22*ax2*w/3 - 2*Y22*ax2/3 - 2*Y22*bx2*w^2/3 - 2*Y22*bx2*w/3 - 2*Y22*bx2/3 - 2*Y22*sx2*w^2/3 - 2*Y22*sx2*w/3 + Y22*sx2/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 unfold K1HP_P2 at HP
 have p:=(HP (0) (0) (0) (1) (0)).2.2
 simp only [k1dP] at p
 linear_combination p

end Ac.Af
end PEqualNP.Outside.L_gct_215
