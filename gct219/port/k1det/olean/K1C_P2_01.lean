import K1X_P2_01_0
import K1X_P2_01_1
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P2_01 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):False:=by
 have q1zppzp:=K1q_P2_01_1zppzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zppzz:=K1q_P2_01_1zppzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zpzzp:=K1q_P2_01_1zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zpzzz:=K1q_P2_01_1zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzpzp:=K1q_P2_01_1zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzpzz:=K1q_P2_01_1zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpzm:=K1q_P2_01_2zzpzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpzp:=K1q_P2_01_2zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zppzp:=K1q_P2_01_3zppzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zppzz:=K1q_P2_01_3zppzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zpzzp:=K1q_P2_01_3zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zpzzz:=K1q_P2_01_3zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzpzm:=K1q_P2_01_3zzpzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzpzp:=K1q_P2_01_3zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzpzz:=K1q_P2_01_3zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have k0:(-4*Y00*ax1*br*w^2/3 - 4*Y00*ax1*br*w/3 - 4*Y00*ax1*br/3 + 4*Y00*ax1*sr*w^2/3 + 4*Y00*ax1*sr*w/3 + 4*Y00*ax1*sr/3 + 4*Y00*ax1*w^2 + 4*Y00*ax1*w - 4*Y00*br*bx1*w^2/3 - 4*Y00*br*bx1*w/3 - 4*Y00*br*bx1/3 - 4*Y00*br*sx1*w^2/3 - 4*Y00*br*sx1*w/3 + 2*Y00*br*sx1/3 + 2*Y00*br*w^2/3 + 2*Y00*br*w/3 + 2*Y00*br/3 - 4*Y00*bx1*sr*w^2/3 - 4*Y00*bx1*sr*w/3 + 2*Y00*bx1*sr/3 - 4*Y00*bx1*w^2/3 - 4*Y00*bx1*w/3 - 4*Y00*bx1/3 - 2*Y00*sr*w^2/3 - 2*Y00*sr*w/3 - 2*Y00*sr/3 + 4*Y00*sx1*w^2/3 + 4*Y00*sx1*w/3 + 4*Y00*sx1/3 - 2*Y00*w^2 - 2*Y00*w - 4*Y10*ax0*br*w^2/3 - 4*Y10*ax0*br*w/3 - 4*Y10*ax0*br/3 + 4*Y10*ax0*sr*w^2/3 + 4*Y10*ax0*sr*w/3 + 4*Y10*ax0*sr/3 + 4*Y10*ax0*w^2 + 4*Y10*ax0*w - 4*Y10*br*bx0*w^2/3 - 4*Y10*br*bx0*w/3 - 4*Y10*br*bx0/3 - 4*Y10*br*sx0*w^2/3 - 4*Y10*br*sx0*w/3 + 2*Y10*br*sx0/3 - 4*Y10*bx0*sr*w^2/3 - 4*Y10*bx0*sr*w/3 + 2*Y10*bx0*sr/3 - 4*Y10*bx0*w^2/3 - 4*Y10*bx0*w/3 - 4*Y10*bx0/3 + 4*Y10*sx0*w^2/3 + 4*Y10*sx0*w/3 + 4*Y10*sx0/3 + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 - 4*ax1*sr*w^2/3 - 4*ax1*sr*w/3 - 4*ax1*sr/3 - 4*ax1*w^2 - 4*ax1*w + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 + 4*bx1*sr*w^2/3 + 4*bx1*sr*w/3 - 2*bx1*sr/3 + 4*bx1*w^2/3 + 4*bx1*w/3 + 4*bx1/3 + 2*sr*w^2/3 + 2*sr*w/3 + 2*sr/3 - 4*sx1*w^2/3 - 4*sx1*w/3 - 4*sx1/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (1)*q1zpzzz + (1)*q1zzpzz + (-1)*q1zppzz + (-1)*q1zpzzp + (-1)*q1zzpzp + (1)*q1zppzp
 have k1:(-4*Y10*ax1*br*w^2/3 - 4*Y10*ax1*br*w/3 - 4*Y10*ax1*br/3 + 4*Y10*ax1*sr*w^2/3 + 4*Y10*ax1*sr*w/3 + 4*Y10*ax1*sr/3 + 4*Y10*ax1*w^2 + 4*Y10*ax1*w - 4*Y10*br*bx1*w^2/3 - 4*Y10*br*bx1*w/3 - 4*Y10*br*bx1/3 - 4*Y10*br*sx1*w^2/3 - 4*Y10*br*sx1*w/3 + 2*Y10*br*sx1/3 - 4*Y10*bx1*sr*w^2/3 - 4*Y10*bx1*sr*w/3 + 2*Y10*bx1*sr/3 - 4*Y10*bx1*w^2/3 - 4*Y10*bx1*w/3 - 4*Y10*bx1/3 + 4*Y10*sx1*w^2/3 + 4*Y10*sx1*w/3 + 4*Y10*sx1/3 + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 - 4*ax1*sr*w^2/3 - 4*ax1*sr*w/3 - 4*ax1*sr/3 - 4*ax1*w^2 - 4*ax1*w + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 + 4*bx1*sr*w^2/3 + 4*bx1*sr*w/3 - 2*bx1*sr/3 + 4*bx1*w^2/3 + 4*bx1*w/3 + 4*bx1/3 - 4*sx1*w^2/3 - 4*sx1*w/3 - 4*sx1/3:ℂ)=0:=by linear_combination (1/2)*q2zzpzp + (-1/2)*q2zzpzm
 have k2:(-4*Y00*ax1*br*w^2/3 - 4*Y00*ax1*br*w/3 - 4*Y00*ax1*br/3 + 4*Y00*ax1*sr*w^2/3 + 4*Y00*ax1*sr*w/3 + 4*Y00*ax1*sr/3 + 4*Y00*ax1*w^2 + 4*Y00*ax1*w - 4*Y00*br*bx1*w^2/3 - 4*Y00*br*bx1*w/3 - 4*Y00*br*bx1/3 - 4*Y00*br*sx1*w^2/3 - 4*Y00*br*sx1*w/3 + 2*Y00*br*sx1/3 + 2*Y00*br*w^2/3 + 2*Y00*br*w/3 + 2*Y00*br/3 - 4*Y00*bx1*sr*w^2/3 - 4*Y00*bx1*sr*w/3 + 2*Y00*bx1*sr/3 - 4*Y00*bx1*w^2/3 - 4*Y00*bx1*w/3 - 4*Y00*bx1/3 - 2*Y00*sr*w^2/3 - 2*Y00*sr*w/3 - 2*Y00*sr/3 + 4*Y00*sx1*w^2/3 + 4*Y00*sx1*w/3 + 4*Y00*sx1/3 - 2*Y00*w^2 - 2*Y00*w - 4*Y10*ax0*br*w^2/3 - 4*Y10*ax0*br*w/3 - 4*Y10*ax0*br/3 + 4*Y10*ax0*sr*w^2/3 + 4*Y10*ax0*sr*w/3 + 4*Y10*ax0*sr/3 + 4*Y10*ax0*w^2 + 4*Y10*ax0*w - 4*Y10*br*bx0*w^2/3 - 4*Y10*br*bx0*w/3 - 4*Y10*br*bx0/3 - 4*Y10*br*sx0*w^2/3 - 4*Y10*br*sx0*w/3 + 2*Y10*br*sx0/3 + 2*Y10*br*w^2/3 + 2*Y10*br*w/3 + 2*Y10*br/3 - 4*Y10*bx0*sr*w^2/3 - 4*Y10*bx0*sr*w/3 + 2*Y10*bx0*sr/3 - 4*Y10*bx0*w^2/3 - 4*Y10*bx0*w/3 - 4*Y10*bx0/3 - 2*Y10*sr*w^2/3 - 2*Y10*sr*w/3 - 2*Y10*sr/3 + 4*Y10*sx0*w^2/3 + 4*Y10*sx0*w/3 + 4*Y10*sx0/3 - 2*Y10*w^2 - 2*Y10*w:ℂ)=0:=by linear_combination (1)*q3zpzzz + (1)*q3zzpzz + (-1)*q3zppzz + (-1)*q3zpzzp + (-1)*q3zzpzp + (1)*q3zppzp
 have k3:(-4*Y10*ax1*br*w^2/3 - 4*Y10*ax1*br*w/3 - 4*Y10*ax1*br/3 + 4*Y10*ax1*sr*w^2/3 + 4*Y10*ax1*sr*w/3 + 4*Y10*ax1*sr/3 + 4*Y10*ax1*w^2 + 4*Y10*ax1*w - 4*Y10*br*bx1*w^2/3 - 4*Y10*br*bx1*w/3 - 4*Y10*br*bx1/3 - 4*Y10*br*sx1*w^2/3 - 4*Y10*br*sx1*w/3 + 2*Y10*br*sx1/3 + 2*Y10*br*w^2/3 + 2*Y10*br*w/3 + 2*Y10*br/3 - 4*Y10*bx1*sr*w^2/3 - 4*Y10*bx1*sr*w/3 + 2*Y10*bx1*sr/3 - 4*Y10*bx1*w^2/3 - 4*Y10*bx1*w/3 - 4*Y10*bx1/3 - 2*Y10*sr*w^2/3 - 2*Y10*sr*w/3 - 2*Y10*sr/3 + 4*Y10*sx1*w^2/3 + 4*Y10*sx1*w/3 + 4*Y10*sx1/3 - 2*Y10*w^2 - 2*Y10*w:ℂ)=0:=by linear_combination (1/2)*q3zzpzp + (-1/2)*q3zzpzm
 exact absurd (show (1:ℂ)=0 by linear_combination (-1/2)*k0 + (1/2)*k1 + (1/2)*k2 + (-1/2)*k3 + (-br/3 + sr/3 + 1)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
