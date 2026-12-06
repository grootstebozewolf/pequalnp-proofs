import K1X_P2_30_0
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P2_30 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y01=0) (c2:Y02=0) (c3:Y10=0) (c4:Y11=1) (c5:Y12=0) (c6:Y20=0) (c7:Y21=0) (c8:Y22=1) (c9:ar=0) (c10:sr=1):False:=by
 have q1zzpmz:=K1q_P2_30_1zzpmz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzppz:=K1q_P2_30_1zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzpzz:=K1q_P2_30_1zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzpmz:=K1q_P2_30_2zzpmz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzppp:=K1q_P2_30_2zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzppz:=K1q_P2_30_2zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzzpm:=K1q_P2_30_2zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzzpp:=K1q_P2_30_2zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzzpz:=K1q_P2_30_2zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have k0:(4*Y13*Y23*w^2/3 + 4*Y13*Y23*w/3 + 4*Y13*Y23/3 - 2*Y13*ax2*w^2/3 - 2*Y13*ax2*w/3 - 2*Y13*ax2/3 - 2*Y13*bx2*w^2/3 - 2*Y13*bx2*w/3 - 2*Y13*bx2/3 - 2*Y13*sx2*w^2/3 - 2*Y13*sx2*w/3 + Y13*sx2/3 - 2*Y13*w^2/3 - 2*Y13*w/3 - 2*Y13/3 - 2*Y23*ax1*w^2/3 - 2*Y23*ax1*w/3 - 2*Y23*ax1/3 - 2*Y23*bx1*w^2/3 - 2*Y23*bx1*w/3 - 2*Y23*bx1/3 - 2*Y23*sx1*w^2/3 - 2*Y23*sx1*w/3 + Y23*sx1/3 - 4*ax1*ax2*w^2 - 4*ax1*ax2*w + 4*ax1*bx2*w^2/3 + 4*ax1*bx2*w/3 + 4*ax1*bx2/3 - 4*ax1*sx2*w^2/3 - 4*ax1*sx2*w/3 - 4*ax1*sx2/3 + 2*ax1*w^2 + 2*ax1*w + 4*ax2*bx1*w^2/3 + 4*ax2*bx1*w/3 + 4*ax2*bx1/3 - 4*ax2*sx1*w^2/3 - 4*ax2*sx1*w/3 - 4*ax2*sx1/3 + 4*bx1*bx2*w^2/3 + 4*bx1*bx2*w/3 + 4*bx1*bx2/3 + 4*bx1*sx2*w^2/3 + 4*bx1*sx2*w/3 - 2*bx1*sx2/3 - 2*bx1*w^2/3 - 2*bx1*w/3 - 2*bx1/3 + 4*bx2*sx1*w^2/3 + 4*bx2*sx1*w/3 - 2*bx2*sx1/3 + 2*sx1*w^2/3 + 2*sx1*w/3 + 2*sx1/3:ℂ)=0:=by linear_combination (1/2)*q1zzppz + (-1/2)*q1zzpmz
 have k1:(2*Y23^2*w^2/3 + 2*Y23^2*w/3 + 2*Y23^2/3 - 2*Y23*ax2*w^2/3 - 2*Y23*ax2*w/3 - 2*Y23*ax2/3 - 2*Y23*bx2*w^2/3 - 2*Y23*bx2*w/3 - 2*Y23*bx2/3 - 2*Y23*sx2*w^2/3 - 2*Y23*sx2*w/3 + Y23*sx2/3 - 2*Y23*w^2/3 - 2*Y23*w/3 - 2*Y23/3 - 2*ax2^2*w^2 - 2*ax2^2*w + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 - 4*ax2*sx2*w^2/3 - 4*ax2*sx2*w/3 - 4*ax2*sx2/3 + 2*ax2*w^2 + 2*ax2*w + 2*bx2^2*w^2/3 + 2*bx2^2*w/3 + 2*bx2^2/3 + 4*bx2*sx2*w^2/3 + 4*bx2*sx2*w/3 - 2*bx2*sx2/3 - 2*bx2*w^2/3 - 2*bx2*w/3 - 2*bx2/3 + 2*sx2*w^2/3 + 2*sx2*w/3 + 2*sx2/3 - 2*w^2 - 2*w:ℂ)=0:=by linear_combination (-1)*q1zzpzz + (1/2)*q1zzppz + (1/2)*q1zzpmz
 have k2:(4*Y13*Y23*w^2/3 + 4*Y13*Y23*w/3 + 4*Y13*Y23/3 - 2*Y13*ax2*w^2/3 - 2*Y13*ax2*w/3 - 2*Y13*ax2/3 - 2*Y13*bx2*w^2/3 - 2*Y13*bx2*w/3 - 2*Y13*bx2/3 - 2*Y13*sx2*w^2/3 - 2*Y13*sx2*w/3 + Y13*sx2/3 - 2*Y23*ax1*w^2/3 - 2*Y23*ax1*w/3 - 2*Y23*ax1/3 - 2*Y23*bx1*w^2/3 - 2*Y23*bx1*w/3 - 2*Y23*bx1/3 - 2*Y23*sx1*w^2/3 - 2*Y23*sx1*w/3 + Y23*sx1/3 - 2*Y23*w^2/3 - 2*Y23*w/3 - 2*Y23/3 - 4*ax1*ax2*w^2 - 4*ax1*ax2*w + 4*ax1*bx2*w^2/3 + 4*ax1*bx2*w/3 + 4*ax1*bx2/3 - 4*ax1*sx2*w^2/3 - 4*ax1*sx2*w/3 - 4*ax1*sx2/3 + 4*ax2*bx1*w^2/3 + 4*ax2*bx1*w/3 + 4*ax2*bx1/3 - 4*ax2*sx1*w^2/3 - 4*ax2*sx1*w/3 - 4*ax2*sx1/3 + 2*ax2*w^2 + 2*ax2*w + 4*bx1*bx2*w^2/3 + 4*bx1*bx2*w/3 + 4*bx1*bx2/3 + 4*bx1*sx2*w^2/3 + 4*bx1*sx2*w/3 - 2*bx1*sx2/3 + 4*bx2*sx1*w^2/3 + 4*bx2*sx1*w/3 - 2*bx2*sx1/3 - 2*bx2*w^2/3 - 2*bx2*w/3 - 2*bx2/3 + 2*sx2*w^2/3 + 2*sx2*w/3 + 2*sx2/3:ℂ)=0:=by linear_combination (1/2)*q2zzppz + (1/2)*q2zzpmz
 have k3:(-2*Y13*br*w^2/3 - 2*Y13*br*w/3 - 2*Y13*br/3 - 2*Y13*w^2/3 - 2*Y13*w/3 + Y13/3 + 4*ax1*br*w^2/3 + 4*ax1*br*w/3 + 4*ax1*br/3 - 4*ax1*w^2/3 - 4*ax1*w/3 - 4*ax1/3 + 4*br*bx1*w^2/3 + 4*br*bx1*w/3 + 4*br*bx1/3 + 4*br*sx1*w^2/3 + 4*br*sx1*w/3 - 2*br*sx1/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 + 4*bx1*w^2/3 + 4*bx1*w/3 - 2*bx1/3 + 2*w^2/3 + 2*w/3 + 2/3:ℂ)=0:=by linear_combination (1)*q2zzzpz + (-1)*q2zzppz + (-1)*q2zzzpp + (1)*q2zzppp
 have k4:(2*Y23^2*w^2/3 + 2*Y23^2*w/3 + 2*Y23^2/3 - 2*Y23*ax2*w^2/3 - 2*Y23*ax2*w/3 - 2*Y23*ax2/3 - 2*Y23*bx2*w^2/3 - 2*Y23*bx2*w/3 - 2*Y23*bx2/3 - 2*Y23*sx2*w^2/3 - 2*Y23*sx2*w/3 + Y23*sx2/3 - 2*ax2^2*w^2 - 2*ax2^2*w + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 - 4*ax2*sx2*w^2/3 - 4*ax2*sx2*w/3 - 4*ax2*sx2/3 + 2*bx2^2*w^2/3 + 2*bx2^2*w/3 + 2*bx2^2/3 + 4*bx2*sx2*w^2/3 + 4*bx2*sx2*w/3 - 2*bx2*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (1)*q2zzzpz
 have k5:(-2*Y23*br*w^2/3 - 2*Y23*br*w/3 - 2*Y23*br/3 - 2*Y23*w^2/3 - 2*Y23*w/3 + Y23/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 - 4*ax2*w^2/3 - 4*ax2*w/3 - 4*ax2/3 + 4*br*bx2*w^2/3 + 4*br*bx2*w/3 + 4*br*bx2/3 + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 - 2*br*sx2/3 + 4*bx2*w^2/3 + 4*bx2*w/3 - 2*bx2/3:ℂ)=0:=by linear_combination (1/2)*q2zzzpp + (-1/2)*q2zzzpm
 have k6:(2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*w^2/3 + 4*br*w/3 - 2*br/3:ℂ)=0:=by linear_combination (-1)*q2zzzpz + (1/2)*q2zzzpp + (1/2)*q2zzzpm
 exact absurd (show (1:ℂ)=0 by linear_combination (1/3)*k0 + (ax1/6 + 1/4)*k1 + (-1/4)*k2 + (-sx2/12)*k3 + (-ax1/6 - 1/4)*k4 + (-sx1/12)*k5 + (sx1*sx2/6)*k6 + (-Y13*Y23/9 + Y13*ax2/18 - Y13*br*sx2/18 + Y13*bx2/18 + 2*Y13/9 + Y23*ax1/6 - Y23*br*sx1/18 + Y23*bx1/18 + ax1*br*sx2/9 - ax1*sx2/9 + ax2*br*sx1/9 - ax2*bx1/9 - br^2*sx1*sx2/9 + br*bx1*sx2/9 + br*bx2*sx1/9 - br*sx2/18 - bx1*bx2/9 + 2*bx1/9 - 2*sx1/9 + sx2/18 + 1)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
