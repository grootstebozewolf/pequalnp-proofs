import K1X_P2_31_0
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P2_31 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y02=0) (c3:Y10=0) (c4:Y11=1) (c5:Y12=0) (c6:Y20=0) (c7:Y21=0) (c8:Y22=1) (c9:ar=1):False:=by
 have q1zzppp:=K1q_P2_31_1zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzppz:=K1q_P2_31_1zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzpzp:=K1q_P2_31_1zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q1zzpzz:=K1q_P2_31_1zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzzpm:=K1q_P2_31_2zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzzpp:=K1q_P2_31_2zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have k0:(-2*Y23*br*w^2/3 - 2*Y23*br*w/3 - 2*Y23*br/3 - 2*Y23*sr*w^2/3 - 2*Y23*sr*w/3 + Y23*sr/3 - 2*Y23*w^2/3 - 2*Y23*w/3 - 2*Y23/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 - 4*ax2*sr*w^2/3 - 4*ax2*sr*w/3 - 4*ax2*sr/3 - 4*ax2*w^2 - 4*ax2*w + 4*br*bx2*w^2/3 + 4*br*bx2*w/3 + 4*br*bx2/3 + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 - 2*br*sx2/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 + 4*bx2*sr*w^2/3 + 4*bx2*sr*w/3 - 2*bx2*sr/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 2*sr*w^2/3 + 2*sr*w/3 + 2*sr/3 - 4*sx2*w^2/3 - 4*sx2*w/3 - 4*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (1)*q1zzpzz + (-1)*q1zzppz + (-1)*q1zzpzp + (1)*q1zzppp
 have k1:(-2*Y23*br*w^2/3 - 2*Y23*br*w/3 - 2*Y23*br/3 - 2*Y23*sr*w^2/3 - 2*Y23*sr*w/3 + Y23*sr/3 - 2*Y23*w^2/3 - 2*Y23*w/3 - 2*Y23/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 - 4*ax2*sr*w^2/3 - 4*ax2*sr*w/3 - 4*ax2*sr/3 - 4*ax2*w^2 - 4*ax2*w + 4*br*bx2*w^2/3 + 4*br*bx2*w/3 + 4*br*bx2/3 + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 - 2*br*sx2/3 + 4*bx2*sr*w^2/3 + 4*bx2*sr*w/3 - 2*bx2*sr/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 - 4*sx2*w^2/3 - 4*sx2*w/3 - 4*sx2/3:ℂ)=0:=by linear_combination (1/2)*q2zzzpp + (-1/2)*q2zzzpm
 exact absurd (show (1:ℂ)=0 by linear_combination (-1/2)*k0 + (1/2)*k1 + (-br/3 + sr/3 + 1)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
