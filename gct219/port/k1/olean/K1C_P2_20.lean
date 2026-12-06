import K1X_P2_20_0
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P2_20 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):False:=by
 have q1zzppp:=K1q_P2_20_1zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzppz:=K1q_P2_20_1zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzpzp:=K1q_P2_20_1zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzpzz:=K1q_P2_20_1zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zpzzm:=K1q_P2_20_3zpzzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zpzzp:=K1q_P2_20_3zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zpzzz:=K1q_P2_20_3zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpm:=K1q_P2_20_3zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpp:=K1q_P2_20_3zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpz:=K1q_P2_20_3zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have k0:(-2*Y22*br*w^2/3 - 2*Y22*br*w/3 - 2*Y22*br/3 + 2*Y22*w^2/3 + 2*Y22*w/3 + 2*Y22/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 - 4*ax2*w^2/3 - 4*ax2*w/3 - 4*ax2/3 + 4*br*bx2*w^2/3 + 4*br*bx2*w/3 + 4*br*bx2/3 + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 - 2*br*sx2/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 + 4*bx2*w^2/3 + 4*bx2*w/3 - 2*bx2/3 - 2*w^2/3 - 2*w/3 + 1/3:ℂ)=0:=by linear_combination (1)*q1zzpzz + (-1)*q1zzppz + (-1)*q1zzpzp + (1)*q1zzppp
 have k1:(-2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*w^2/3 - 4*br*w/3 + 2*br/3:ℂ)=0:=by linear_combination (-1)*q3zpzzz + (1/2)*q3zpzzp + (1/2)*q3zpzzm
 have k2:(2*Y22^2*w^2/3 + 2*Y22^2*w/3 + 2*Y22^2/3 - 2*Y22*ax2*w^2/3 - 2*Y22*ax2*w/3 - 2*Y22*ax2/3 - 2*Y22*bx2*w^2/3 - 2*Y22*bx2*w/3 - 2*Y22*bx2/3 - 2*Y22*sx2*w^2/3 - 2*Y22*sx2*w/3 + Y22*sx2/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (1)*q3zzzpz
 have k3:(-2*Y22*br*w^2/3 - 2*Y22*br*w/3 - 2*Y22*br/3 - 2*Y22*w^2/3 - 2*Y22*w/3 + Y22/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*w^2/3 + 4*ax2*w/3 - 2*ax2/3 - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 - 4*bx2*w^2/3 - 4*bx2*w/3 - 4*bx2/3:ℂ)=0:=by linear_combination (1/2)*q3zzzpp + (-1/2)*q3zzzpm
 exact absurd (show (1:ℂ)=0 by linear_combination (-2*bx2/3 - 1/3)*k0 + (-2*bx2*sx2 - sx2/3)*k1 + (-2/3)*k2 + (2*sx2/3)*k3 + (4*Y22^2/9 - 4*Y22*ax2/9 - 4*Y22*br*bx2/9 + 4*Y22*br*sx2/9 - 2*Y22*br/9 + 2*Y22/9 + 4*ax2^2/9 + 8*ax2*br*bx2/9 - 8*ax2*br*sx2/9 + 4*ax2*br/9 - 4*ax2/9 - 4*br^2*bx2*sx2/3 - 2*br^2*sx2/9 + 8*br*bx2^2/9 + 8*br*bx2*sx2/9 + 8*br*sx2^2/9 - 2*br/9 - 4*bx2^2/9 + 10/9)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
