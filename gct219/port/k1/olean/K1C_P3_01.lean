import K1X_P3_01_0
import K1X_P3_01_1
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P3_01 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):False:=by
 have q1zpzzm:=K1q_P3_01_1zpzzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zpzzp:=K1q_P3_01_1zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zpzzz:=K1q_P3_01_1zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzppp:=K1q_P3_01_1zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzppz:=K1q_P3_01_1zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzpzp:=K1q_P3_01_1zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzpzz:=K1q_P3_01_1zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzzpp:=K1q_P3_01_1zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzzpz:=K1q_P3_01_1zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzppp:=K1q_P3_01_2zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzppz:=K1q_P3_01_2zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpzp:=K1q_P3_01_2zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpzz:=K1q_P3_01_2zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzzpm:=K1q_P3_01_2zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzzpp:=K1q_P3_01_2zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzzpz:=K1q_P3_01_2zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zpzzm:=K1q_P3_01_3zpzzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zpzzp:=K1q_P3_01_3zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zpzzz:=K1q_P3_01_3zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzzpm:=K1q_P3_01_3zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzzpp:=K1q_P3_01_3zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have k0:(-2*Y00*br^2*w^2/3 - 2*Y00*br^2*w/3 - 2*Y00*br^2/3 - 4*Y00*br*sr*w^2/3 - 4*Y00*br*sr*w/3 + 2*Y00*br*sr/3 - 4*Y00*br*w^2/3 - 4*Y00*br*w/3 - 4*Y00*br/3 + 4*Y00*sr*w^2/3 + 4*Y00*sr*w/3 + 4*Y00*sr/3 + 2*Y00*w^2 + 2*Y00*w + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*sr*w^2/3 + 4*br*sr*w/3 - 2*br*sr/3 + 4*br*w^2/3 + 4*br*w/3 + 4*br/3 - 4*sr*w^2/3 - 4*sr*w/3 - 4*sr/3 - 2*w^2 - 2*w:ℂ)=0:=by linear_combination (-1)*q1zpzzz + (1/2)*q1zpzzp + (1/2)*q1zpzzm
 have k1:(-4*Y10*ax2*br*w^2/3 - 4*Y10*ax2*br*w/3 - 4*Y10*ax2*br/3 + 4*Y10*ax2*sr*w^2/3 + 4*Y10*ax2*sr*w/3 + 4*Y10*ax2*sr/3 + 4*Y10*ax2*w^2 + 4*Y10*ax2*w - 4*Y10*br*bx2*w^2/3 - 4*Y10*br*bx2*w/3 - 4*Y10*br*bx2/3 - 4*Y10*br*sx2*w^2/3 - 4*Y10*br*sx2*w/3 + 2*Y10*br*sx2/3 + 2*Y10*br*w^2/3 + 2*Y10*br*w/3 + 2*Y10*br/3 - 4*Y10*bx2*sr*w^2/3 - 4*Y10*bx2*sr*w/3 + 2*Y10*bx2*sr/3 - 4*Y10*bx2*w^2/3 - 4*Y10*bx2*w/3 - 4*Y10*bx2/3 + 2*Y10*sr*w^2/3 + 2*Y10*sr*w/3 - Y10*sr/3 + 4*Y10*sx2*w^2/3 + 4*Y10*sx2*w/3 + 4*Y10*sx2/3 + 2*Y10*w^2/3 + 2*Y10*w/3 + 2*Y10/3 - 4*Y20*ax1*br*w^2/3 - 4*Y20*ax1*br*w/3 - 4*Y20*ax1*br/3 + 4*Y20*ax1*sr*w^2/3 + 4*Y20*ax1*sr*w/3 + 4*Y20*ax1*sr/3 + 4*Y20*ax1*w^2 + 4*Y20*ax1*w - 4*Y20*br*bx1*w^2/3 - 4*Y20*br*bx1*w/3 - 4*Y20*br*bx1/3 - 4*Y20*br*sx1*w^2/3 - 4*Y20*br*sx1*w/3 + 2*Y20*br*sx1/3 + 2*Y20*br*w^2/3 + 2*Y20*br*w/3 + 2*Y20*br/3 - 4*Y20*bx1*sr*w^2/3 - 4*Y20*bx1*sr*w/3 + 2*Y20*bx1*sr/3 - 4*Y20*bx1*w^2/3 - 4*Y20*bx1*w/3 - 4*Y20*bx1/3 + 2*Y20*sr*w^2/3 + 2*Y20*sr*w/3 - Y20*sr/3 + 4*Y20*sx1*w^2/3 + 4*Y20*sx1*w/3 + 4*Y20*sx1/3 + 2*Y20*w^2/3 + 2*Y20*w/3 + 2*Y20/3:ℂ)=0:=by linear_combination (1)*q1zzpzz + (1)*q1zzzpz + (-1)*q1zzppz + (-1)*q1zzpzp + (-1)*q1zzzpp + (1)*q1zzppp
 have k2:(-4*Y10*ax2*br*w^2/3 - 4*Y10*ax2*br*w/3 - 4*Y10*ax2*br/3 + 4*Y10*ax2*sr*w^2/3 + 4*Y10*ax2*sr*w/3 + 4*Y10*ax2*sr/3 + 4*Y10*ax2*w^2 + 4*Y10*ax2*w - 4*Y10*br*bx2*w^2/3 - 4*Y10*br*bx2*w/3 - 4*Y10*br*bx2/3 - 4*Y10*br*sx2*w^2/3 - 4*Y10*br*sx2*w/3 + 2*Y10*br*sx2/3 + 2*Y10*br*w^2/3 + 2*Y10*br*w/3 + 2*Y10*br/3 - 4*Y10*bx2*sr*w^2/3 - 4*Y10*bx2*sr*w/3 + 2*Y10*bx2*sr/3 - 4*Y10*bx2*w^2/3 - 4*Y10*bx2*w/3 - 4*Y10*bx2/3 + 2*Y10*sr*w^2/3 + 2*Y10*sr*w/3 - Y10*sr/3 + 4*Y10*sx2*w^2/3 + 4*Y10*sx2*w/3 + 4*Y10*sx2/3 + 2*Y10*w^2/3 + 2*Y10*w/3 + 2*Y10/3 - 4*Y20*ax1*br*w^2/3 - 4*Y20*ax1*br*w/3 - 4*Y20*ax1*br/3 + 4*Y20*ax1*sr*w^2/3 + 4*Y20*ax1*sr*w/3 + 4*Y20*ax1*sr/3 + 4*Y20*ax1*w^2 + 4*Y20*ax1*w - 4*Y20*br*bx1*w^2/3 - 4*Y20*br*bx1*w/3 - 4*Y20*br*bx1/3 - 4*Y20*br*sx1*w^2/3 - 4*Y20*br*sx1*w/3 + 2*Y20*br*sx1/3 - 4*Y20*bx1*sr*w^2/3 - 4*Y20*bx1*sr*w/3 + 2*Y20*bx1*sr/3 - 4*Y20*bx1*w^2/3 - 4*Y20*bx1*w/3 - 4*Y20*bx1/3 + 4*Y20*sx1*w^2/3 + 4*Y20*sx1*w/3 + 4*Y20*sx1/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*sr*w^2/3 + 4*ax2*sr*w/3 - 2*ax2*sr/3 + 4*ax2*w^2/3 + 4*ax2*w/3 + 4*ax2/3 - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 + 2*br*w^2 + 2*br*w - 4*bx2*sr*w^2/3 - 4*bx2*sr*w/3 - 4*bx2*sr/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 2*sr*w^2/3 + 2*sr*w/3 + 2*sr/3 + 4*sx2*w^2/3 + 4*sx2*w/3 - 2*sx2/3 - 2*w^2/3 - 2*w/3 - 2/3:ℂ)=0:=by linear_combination (1)*q2zzpzz + (1)*q2zzzpz + (-1)*q2zzppz + (-1)*q2zzpzp + (-1)*q2zzzpp + (1)*q2zzppp
 have k3:(-4*Y20*ax2*br*w^2/3 - 4*Y20*ax2*br*w/3 - 4*Y20*ax2*br/3 + 4*Y20*ax2*sr*w^2/3 + 4*Y20*ax2*sr*w/3 + 4*Y20*ax2*sr/3 + 4*Y20*ax2*w^2 + 4*Y20*ax2*w - 4*Y20*br*bx2*w^2/3 - 4*Y20*br*bx2*w/3 - 4*Y20*br*bx2/3 - 4*Y20*br*sx2*w^2/3 - 4*Y20*br*sx2*w/3 + 2*Y20*br*sx2/3 + 2*Y20*br*w^2/3 + 2*Y20*br*w/3 + 2*Y20*br/3 - 4*Y20*bx2*sr*w^2/3 - 4*Y20*bx2*sr*w/3 + 2*Y20*bx2*sr/3 - 4*Y20*bx2*w^2/3 - 4*Y20*bx2*w/3 - 4*Y20*bx2/3 + 2*Y20*sr*w^2/3 + 2*Y20*sr*w/3 - Y20*sr/3 + 4*Y20*sx2*w^2/3 + 4*Y20*sx2*w/3 + 4*Y20*sx2/3 + 2*Y20*w^2/3 + 2*Y20*w/3 + 2*Y20/3:ℂ)=0:=by linear_combination (1/2)*q2zzzpp + (-1/2)*q2zzzpm
 have k4:(-2*Y00*br^2*w^2/3 - 2*Y00*br^2*w/3 - 2*Y00*br^2/3 - 4*Y00*br*sr*w^2/3 - 4*Y00*br*sr*w/3 + 2*Y00*br*sr/3 - 4*Y00*br*w^2/3 - 4*Y00*br*w/3 - 4*Y00*br/3 + 4*Y00*sr*w^2/3 + 4*Y00*sr*w/3 + 4*Y00*sr/3 + 2*Y00*w^2 + 2*Y00*w:ℂ)=0:=by linear_combination (-1)*q3zpzzz + (1/2)*q3zpzzp + (1/2)*q3zpzzm
 have k5:(-4*Y20*ax2*br*w^2/3 - 4*Y20*ax2*br*w/3 - 4*Y20*ax2*br/3 + 4*Y20*ax2*sr*w^2/3 + 4*Y20*ax2*sr*w/3 + 4*Y20*ax2*sr/3 + 4*Y20*ax2*w^2 + 4*Y20*ax2*w - 4*Y20*br*bx2*w^2/3 - 4*Y20*br*bx2*w/3 - 4*Y20*br*bx2/3 - 4*Y20*br*sx2*w^2/3 - 4*Y20*br*sx2*w/3 + 2*Y20*br*sx2/3 - 4*Y20*bx2*sr*w^2/3 - 4*Y20*bx2*sr*w/3 + 2*Y20*bx2*sr/3 - 4*Y20*bx2*w^2/3 - 4*Y20*bx2*w/3 - 4*Y20*bx2/3 + 4*Y20*sx2*w^2/3 + 4*Y20*sx2*w/3 + 4*Y20*sx2/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*sr*w^2/3 + 4*ax2*sr*w/3 - 2*ax2*sr/3 + 4*ax2*w^2/3 + 4*ax2*w/3 + 4*ax2/3 - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 - 4*bx2*sr*w^2/3 - 4*bx2*sr*w/3 - 4*bx2*sr/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 4*sx2*w^2/3 + 4*sx2*w/3 - 2*sx2/3:ℂ)=0:=by linear_combination (1/2)*q3zzzpp + (-1/2)*q3zzzpm
 exact absurd (show (1:ℂ)=0 by linear_combination (1/2)*k0 + (sr/2)*k1 + (-sr/2)*k2 + (-sr/2)*k3 + (-1/2)*k4 + (sr/2)*k5 + (-br^2/3 + br*sr/3 - 2*br/3 + sr^2/3 + sr/3 + 1)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
