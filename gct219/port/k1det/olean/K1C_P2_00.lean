import K1X_P2_00_0
import K1X_P2_00_1
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P2_00 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y01=1) (c1:Y02=0) (c2:Y03=0) (c3:Y11=0) (c4:Y12=1) (c5:Y13=0) (c6:Y21=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=0) (c10:sr=1):False:=by
 have q1zzppp:=K1q_P2_00_1zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzppz:=K1q_P2_00_1zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzpzp:=K1q_P2_00_1zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzpzz:=K1q_P2_00_1zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzzpp:=K1q_P2_00_1zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q1zzzpz:=K1q_P2_00_1zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzppp:=K1q_P2_00_2zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzppz:=K1q_P2_00_2zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzpzm:=K1q_P2_00_2zzpzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzpzp:=K1q_P2_00_2zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzpzz:=K1q_P2_00_2zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzzpm:=K1q_P2_00_2zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzzpp:=K1q_P2_00_2zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q2zzzpz:=K1q_P2_00_2zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzpzm:=K1q_P2_00_3zzpzm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzpzp:=K1q_P2_00_3zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzpzz:=K1q_P2_00_3zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpm:=K1q_P2_00_3zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpp:=K1q_P2_00_3zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have q3zzzpz:=K1q_P2_00_3zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 have k0:(-4*Y10*ax2*br*w^2/3 - 4*Y10*ax2*br*w/3 - 4*Y10*ax2*br/3 + 4*Y10*ax2*w^2/3 + 4*Y10*ax2*w/3 + 4*Y10*ax2/3 - 4*Y10*br*bx2*w^2/3 - 4*Y10*br*bx2*w/3 - 4*Y10*br*bx2/3 - 4*Y10*br*sx2*w^2/3 - 4*Y10*br*sx2*w/3 + 2*Y10*br*sx2/3 + 2*Y10*br*w^2/3 + 2*Y10*br*w/3 + 2*Y10*br/3 - 4*Y10*bx2*w^2/3 - 4*Y10*bx2*w/3 + 2*Y10*bx2/3 + 2*Y10*w^2/3 + 2*Y10*w/3 - Y10/3 - 4*Y20*ax1*br*w^2/3 - 4*Y20*ax1*br*w/3 - 4*Y20*ax1*br/3 + 4*Y20*ax1*w^2/3 + 4*Y20*ax1*w/3 + 4*Y20*ax1/3 - 4*Y20*br*bx1*w^2/3 - 4*Y20*br*bx1*w/3 - 4*Y20*br*bx1/3 - 4*Y20*br*sx1*w^2/3 - 4*Y20*br*sx1*w/3 + 2*Y20*br*sx1/3 + 2*Y20*br*w^2/3 + 2*Y20*br*w/3 + 2*Y20*br/3 - 4*Y20*bx1*w^2/3 - 4*Y20*bx1*w/3 + 2*Y20*bx1/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3:ℂ)=0:=by linear_combination (1)*q1zzpzz + (1)*q1zzzpz + (-1)*q1zzppz + (-1)*q1zzpzp + (-1)*q1zzzpp + (1)*q1zzppp
 have k1:(-4*Y10*ax2*br*w^2/3 - 4*Y10*ax2*br*w/3 - 4*Y10*ax2*br/3 + 4*Y10*ax2*w^2/3 + 4*Y10*ax2*w/3 + 4*Y10*ax2/3 - 4*Y10*br*bx2*w^2/3 - 4*Y10*br*bx2*w/3 - 4*Y10*br*bx2/3 - 4*Y10*br*sx2*w^2/3 - 4*Y10*br*sx2*w/3 + 2*Y10*br*sx2/3 + 2*Y10*br*w^2/3 + 2*Y10*br*w/3 + 2*Y10*br/3 - 4*Y10*bx2*w^2/3 - 4*Y10*bx2*w/3 + 2*Y10*bx2/3 + 2*Y10*w^2/3 + 2*Y10*w/3 - Y10/3 - 4*Y20*ax1*br*w^2/3 - 4*Y20*ax1*br*w/3 - 4*Y20*ax1*br/3 + 4*Y20*ax1*w^2/3 + 4*Y20*ax1*w/3 + 4*Y20*ax1/3 - 4*Y20*br*bx1*w^2/3 - 4*Y20*br*bx1*w/3 - 4*Y20*br*bx1/3 - 4*Y20*br*sx1*w^2/3 - 4*Y20*br*sx1*w/3 + 2*Y20*br*sx1/3 - 4*Y20*bx1*w^2/3 - 4*Y20*bx1*w/3 + 2*Y20*bx1/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 - 4*ax2*w^2/3 - 4*ax2*w/3 - 4*ax2/3 + 4*br*bx2*w^2/3 + 4*br*bx2*w/3 + 4*br*bx2/3 + 4*br*sx2*w^2/3 + 4*br*sx2*w/3 - 2*br*sx2/3 - 2*br*w^2/3 - 2*br*w/3 - 2*br/3 + 4*bx2*w^2/3 + 4*bx2*w/3 - 2*bx2/3 - 2*w^2/3 - 2*w/3 + 1/3:ℂ)=0:=by linear_combination (1)*q2zzpzz + (1)*q2zzzpz + (-1)*q2zzppz + (-1)*q2zzpzp + (-1)*q2zzzpp + (1)*q2zzppp
 have k2:(-2*Y10*br^2*w^2/3 - 2*Y10*br^2*w/3 - 2*Y10*br^2/3 - 4*Y10*br*w^2/3 - 4*Y10*br*w/3 + 2*Y10*br/3 + 2*br^2*w^2/3 + 2*br^2*w/3 + 2*br^2/3 + 4*br*w^2/3 + 4*br*w/3 - 2*br/3:ℂ)=0:=by linear_combination (-1)*q2zzpzz + (1/2)*q2zzpzp + (1/2)*q2zzpzm
 have k3:(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 + 2*Y20*ax2*w^2/3 + 2*Y20*ax2*w/3 + 2*Y20*ax2/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 + 2*Y20*bx2*w^2/3 + 2*Y20*bx2*w/3 + 2*Y20*bx2/3 + 2*Y20*sx2*w^2/3 + 2*Y20*sx2*w/3 - Y20*sx2/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3:ℂ)=0:=by linear_combination (1)*q2zzzpz
 have k4:(-4*Y20*ax2*br*w^2/3 - 4*Y20*ax2*br*w/3 - 4*Y20*ax2*br/3 + 4*Y20*ax2*w^2/3 + 4*Y20*ax2*w/3 + 4*Y20*ax2/3 - 4*Y20*br*bx2*w^2/3 - 4*Y20*br*bx2*w/3 - 4*Y20*br*bx2/3 - 4*Y20*br*sx2*w^2/3 - 4*Y20*br*sx2*w/3 + 2*Y20*br*sx2/3 + 2*Y20*br*w^2/3 + 2*Y20*br*w/3 + 2*Y20*br/3 - 4*Y20*bx2*w^2/3 - 4*Y20*bx2*w/3 + 2*Y20*bx2/3 + 2*Y20*w^2/3 + 2*Y20*w/3 - Y20/3:ℂ)=0:=by linear_combination (1/2)*q2zzzpp + (-1/2)*q2zzzpm
 have k5:(-2*Y10*br^2*w^2/3 - 2*Y10*br^2*w/3 - 2*Y10*br^2/3 - 4*Y10*br*w^2/3 - 4*Y10*br*w/3 + 2*Y10*br/3:ℂ)=0:=by linear_combination (-1)*q3zzpzz + (1/2)*q3zzpzp + (1/2)*q3zzpzm
 have k6:(-2*Y20^3*w^2 - 2*Y20^3*w + 2*Y20^2*w^2/3 + 2*Y20^2*w/3 + 2*Y20^2/3 + 2*Y20*ax2^2*w^2 + 2*Y20*ax2^2*w - 4*Y20*ax2*bx2*w^2/3 - 4*Y20*ax2*bx2*w/3 - 4*Y20*ax2*bx2/3 + 4*Y20*ax2*sx2*w^2/3 + 4*Y20*ax2*sx2*w/3 + 4*Y20*ax2*sx2/3 - 2*Y20*bx2^2*w^2/3 - 2*Y20*bx2^2*w/3 - 2*Y20*bx2^2/3 - 4*Y20*bx2*sx2*w^2/3 - 4*Y20*bx2*sx2*w/3 + 2*Y20*bx2*sx2/3 - 2*Y20*w^2/3 - 2*Y20*w/3 - 2*Y20/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (1)*q3zzzpz
 have k7:(-4*Y20*ax2*br*w^2/3 - 4*Y20*ax2*br*w/3 - 4*Y20*ax2*br/3 + 4*Y20*ax2*w^2/3 + 4*Y20*ax2*w/3 + 4*Y20*ax2/3 - 4*Y20*br*bx2*w^2/3 - 4*Y20*br*bx2*w/3 - 4*Y20*br*bx2/3 - 4*Y20*br*sx2*w^2/3 - 4*Y20*br*sx2*w/3 + 2*Y20*br*sx2/3 - 4*Y20*bx2*w^2/3 - 4*Y20*bx2*w/3 + 2*Y20*bx2/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*w^2/3 + 4*ax2*w/3 - 2*ax2/3 - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 - 4*bx2*w^2/3 - 4*bx2*w/3 - 4*bx2/3:ℂ)=0:=by linear_combination (1/2)*q3zzzpp + (-1/2)*q3zzzpm
 exact absurd (show (1:ℂ)=0 by linear_combination (2*bx2/3 + 1/3)*k0 + (-2*bx2/3 - 1/3)*k1 + (2*bx2*sx2 + sx2/3)*k2 + (2/3)*k3 + (-2*sx2/3)*k4 + (-2*bx2*sx2 - sx2/3)*k5 + (-2/3)*k6 + (2*sx2/3)*k7 + (4*Y20^2/9 - 4*Y20*ax2/9 - 4*Y20*br*bx2/9 + 4*Y20*br*sx2/9 - 2*Y20*br/9 + 2*Y20/9 + 4*ax2^2/9 + 8*ax2*br*bx2/9 - 8*ax2*br*sx2/9 + 4*ax2*br/9 - 4*ax2/9 - 4*br^2*bx2*sx2/3 - 2*br^2*sx2/9 + 8*br*bx2^2/9 + 8*br*bx2*sx2/9 + 8*br*sx2^2/9 - 2*br/9 - 4*bx2^2/9 + 10/9)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
