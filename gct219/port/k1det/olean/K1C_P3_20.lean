import K1X_P3_20_0
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P3_20 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y03=0) (c3:Y10=0) (c4:Y11=1) (c5:Y13=0) (c6:Y20=0) (c7:Y21=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):False:=by
 have q3zpmzz:=K1q_P3_20_3zpmzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zppzp:=K1q_P3_20_3zppzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zppzz:=K1q_P3_20_3zppzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zpzzm:=K1q_P3_20_3zpzzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zpzzp:=K1q_P3_20_3zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zpzzz:=K1q_P3_20_3zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzppp:=K1q_P3_20_3zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzppz:=K1q_P3_20_3zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpp:=K1q_P3_20_3zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpz:=K1q_P3_20_3zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have k0:(-2*Y12^2*w^2/3 - 2*Y12^2*w/3 - 2*Y12^2/3 + 2*Y12*ax1*w^2/3 + 2*Y12*ax1*w/3 + 2*Y12*ax1/3 + 2*Y12*bx1*w^2/3 + 2*Y12*bx1*w/3 + 2*Y12*bx1/3 + 2*Y12*sx1*w^2/3 + 2*Y12*sx1*w/3 - Y12*sx1/3 + 2*Y12*w^2/3 + 2*Y12*w/3 + 2*Y12/3 + 2*ax1^2*w^2 + 2*ax1^2*w - 4*ax1*bx1*w^2/3 - 4*ax1*bx1*w/3 - 4*ax1*bx1/3 + 4*ax1*sx1*w^2/3 + 4*ax1*sx1*w/3 + 4*ax1*sx1/3 - 2*ax1*w^2 - 2*ax1*w - 2*bx1^2*w^2/3 - 2*bx1^2*w/3 - 2*bx1^2/3 - 4*bx1*sx1*w^2/3 - 4*bx1*sx1*w/3 + 2*bx1*sx1/3 + 2*bx1*w^2/3 + 2*bx1*w/3 + 2*bx1/3 - 2*sx1*w^2/3 - 2*sx1*w/3 - 2*sx1/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (-1)*q3zpzzz + (1/2)*q3zppzz + (1/2)*q3zpmzz
 have k1:(2*Y12*br*w^2/3 + 2*Y12*br*w/3 + 2*Y12*br/3 + 2*Y12*w^2/3 + 2*Y12*w/3 - Y12/3 - 4*ax1*br*w^2/3 - 4*ax1*br*w/3 - 4*ax1*br/3 + 4*ax1*w^2/3 + 4*ax1*w/3 + 4*ax1/3 - 4*br*bx1*w^2/3 - 4*br*bx1*w/3 - 4*br*bx1/3 - 4*br*sx1*w^2/3 - 4*br*sx1*w/3 + 2*br*sx1/3 + 2*br*w^2/3 + 2*br*w/3 + 2*br/3 - 4*bx1*w^2/3 - 4*bx1*w/3 + 2*bx1/3 - 2*w^2/3 - 2*w/3 - 2/3:ℂ)=0:=by linear_combination (1)*q3zpzzz + (-1)*q3zppzz + (-1)*q3zpzzp + (1)*q3zppzp
 have k2:(-2*br^2*w^2/3 - 2*br^2*w/3 - 2*br^2/3 - 4*br*w^2/3 - 4*br*w/3 + 2*br/3:ℂ)=0:=by linear_combination (-1)*q3zpzzz + (1/2)*q3zpzzp + (1/2)*q3zpzzm
 have k3:(2*Y12*br*w^2 + 2*Y12*br*w + 2*Y12*w^2/3 + 2*Y12*w/3 + 2*Y12/3 + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 + 4*ax1*w^2/3 + 4*ax1*w/3 - 2*ax1/3 - 4*br*bx1*w^2 - 4*br*bx1*w - 4*br*sx1*w^2/3 - 4*br*sx1*w/3 - 4*br*sx1/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 - 4*bx1*w^2/3 - 4*bx1*w/3 - 4*bx1/3 - 2*w^2/3 - 2*w/3 + 1/3:ℂ)=0:=by linear_combination (1)*q3zzzpz + (-1)*q3zzppz + (-1)*q3zzzpp + (1)*q3zzppp
 exact absurd (show (1:ℂ)=0 by linear_combination (-2/3)*k0 + (2*sx1/3)*k1 + (2*Y12*ax1/3 - Y12/3 - 4*ax1*bx1/3 + 2*bx1/3 - 2*sx1^2/3)*k2 + (2*ax1/3 - 1/3)*k3 + (-4*Y12^2/9 + 4*Y12*ax1*br^2/9 - 4*Y12*ax1*br/9 - 2*Y12*br^2/9 - 4*Y12*br*sx1/9 + 2*Y12*br/9 + 4*Y12*bx1/9 + 2*Y12/3 - 8*ax1^2*br/9 + 4*ax1^2/9 - 8*ax1*br^2*bx1/9 + 8*ax1*br*bx1/9 + 16*ax1*br*sx1/9 + 8*ax1*br/9 - 4*ax1/9 + 4*br^2*bx1/9 - 4*br^2*sx1^2/9 + 8*br*bx1*sx1/9 - 4*br*bx1/9 - 8*br*sx1/9 - 2*br/9 - 4*bx1^2/9 + 10/9)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
