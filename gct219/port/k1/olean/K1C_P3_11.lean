import K1X_P3_11_0
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma K1C_P3_11 {w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:ℂ} (Q:w^2+w+1=0) (HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br) (c0:Y00=1) (c1:Y02=0) (c2:Y03=0) (c3:Y10=0) (c4:Y12=1) (c5:Y13=0) (c6:Y20=0) (c7:Y22=0) (c8:Y23=1) (c9:ar=1):False:=by
 have q2zpzpp:=K1q_P3_11_2zpzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zpzpz:=K1q_P3_11_2zpzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zpzzp:=K1q_P3_11_2zpzzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zpzzz:=K1q_P3_11_2zpzzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpmz:=K1q_P3_11_2zzpmz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzppp:=K1q_P3_11_2zzppp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzppz:=K1q_P3_11_2zzppz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpzp:=K1q_P3_11_2zzpzp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q2zzpzz:=K1q_P3_11_2zzpzz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzzpm:=K1q_P3_11_3zzzpm HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzzpp:=K1q_P3_11_3zzzpp HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have q3zzzpz:=K1q_P3_11_3zzzpz HP c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
 have k0:(2*Y21*br*w^2/3 + 2*Y21*br*w/3 + 2*Y21*br/3 - 2*Y21*sr*w^2/3 - 2*Y21*sr*w/3 - 2*Y21*sr/3 - 2*Y21*w^2 - 2*Y21*w - 4*ax2*br*w^2/3 - 4*ax2*br*w/3 - 4*ax2*br/3 + 4*ax2*sr*w^2/3 + 4*ax2*sr*w/3 + 4*ax2*sr/3 + 4*ax2*w^2 + 4*ax2*w - 4*br*bx2*w^2/3 - 4*br*bx2*w/3 - 4*br*bx2/3 - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 + 2*br*sx2/3 + 2*br*w^2/3 + 2*br*w/3 + 2*br/3 - 4*bx2*sr*w^2/3 - 4*bx2*sr*w/3 + 2*bx2*sr/3 - 4*bx2*w^2/3 - 4*bx2*w/3 - 4*bx2/3 + 2*sr*w^2/3 + 2*sr*w/3 - sr/3 + 4*sx2*w^2/3 + 4*sx2*w/3 + 4*sx2/3 + 2*w^2/3 + 2*w/3 + 2/3:ℂ)=0:=by linear_combination (1)*q2zpzzz + (-1)*q2zpzpz + (-1)*q2zpzzp + (1)*q2zpzpp
 have k1:(2*Y21^2*w^2/3 + 2*Y21^2*w/3 + 2*Y21^2/3 - 2*Y21*ax2*w^2/3 - 2*Y21*ax2*w/3 - 2*Y21*ax2/3 - 2*Y21*bx2*w^2/3 - 2*Y21*bx2*w/3 - 2*Y21*bx2/3 - 2*Y21*sx2*w^2/3 - 2*Y21*sx2*w/3 + Y21*sx2/3 - 2*Y21*w^2/3 - 2*Y21*w/3 - 2*Y21/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 2*ax2*w^2/3 - 2*ax2*w/3 - 2*ax2/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 2*bx2*w^2 + 2*bx2*w + 2*sx2*w^2/3 + 2*sx2*w/3 + 2*sx2/3 - 2*w^2 - 2*w:ℂ)=0:=by linear_combination (-1)*q2zzpzz + (1/2)*q2zzppz + (1/2)*q2zzpmz
 have k2:(-2*Y21*br*w^2/3 - 2*Y21*br*w/3 - 2*Y21*br/3 - 2*Y21*sr*w^2/3 - 2*Y21*sr*w/3 + Y21*sr/3 - 2*Y21*w^2/3 - 2*Y21*w/3 - 2*Y21/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*sr*w^2/3 + 4*ax2*sr*w/3 - 2*ax2*sr/3 + 4*ax2*w^2/3 + 4*ax2*w/3 + 4*ax2/3 - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 + 2*br*w^2 + 2*br*w - 4*bx2*sr*w^2/3 - 4*bx2*sr*w/3 - 4*bx2*sr/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 2*sr*w^2/3 + 2*sr*w/3 + 2*sr/3 + 4*sx2*w^2/3 + 4*sx2*w/3 - 2*sx2/3 - 2*w^2/3 - 2*w/3 - 2/3:ℂ)=0:=by linear_combination (1)*q2zzpzz + (-1)*q2zzppz + (-1)*q2zzpzp + (1)*q2zzppp
 have k3:(2*Y21^2*w^2/3 + 2*Y21^2*w/3 + 2*Y21^2/3 - 2*Y21*ax2*w^2/3 - 2*Y21*ax2*w/3 - 2*Y21*ax2/3 - 2*Y21*bx2*w^2/3 - 2*Y21*bx2*w/3 - 2*Y21*bx2/3 - 2*Y21*sx2*w^2/3 - 2*Y21*sx2*w/3 + Y21*sx2/3 + 2*ax2^2*w^2/3 + 2*ax2^2*w/3 + 2*ax2^2/3 + 4*ax2*bx2*w^2/3 + 4*ax2*bx2*w/3 + 4*ax2*bx2/3 + 4*ax2*sx2*w^2/3 + 4*ax2*sx2*w/3 - 2*ax2*sx2/3 - 2*bx2^2*w^2 - 2*bx2^2*w - 4*bx2*sx2*w^2/3 - 4*bx2*sx2*w/3 - 4*bx2*sx2/3 + 2*w^2 + 2*w:ℂ)=0:=by linear_combination (1)*q3zzzpz
 have k4:(-2*Y21*br*w^2/3 - 2*Y21*br*w/3 - 2*Y21*br/3 - 2*Y21*sr*w^2/3 - 2*Y21*sr*w/3 + Y21*sr/3 - 2*Y21*w^2/3 - 2*Y21*w/3 - 2*Y21/3 + 4*ax2*br*w^2/3 + 4*ax2*br*w/3 + 4*ax2*br/3 + 4*ax2*sr*w^2/3 + 4*ax2*sr*w/3 - 2*ax2*sr/3 + 4*ax2*w^2/3 + 4*ax2*w/3 + 4*ax2/3 - 4*br*bx2*w^2 - 4*br*bx2*w - 4*br*sx2*w^2/3 - 4*br*sx2*w/3 - 4*br*sx2/3 - 4*bx2*sr*w^2/3 - 4*bx2*sr*w/3 - 4*bx2*sr/3 + 4*bx2*w^2/3 + 4*bx2*w/3 + 4*bx2/3 + 4*sx2*w^2/3 + 4*sx2*w/3 - 2*sx2/3:ℂ)=0:=by linear_combination (1/2)*q3zzzpp + (-1/2)*q3zzzpm
 have k5:(-2*br^2*w^2 - 2*br^2*w - 4*br*sr*w^2/3 - 4*br*sr*w/3 - 4*br*sr/3 + 4*br*w^2/3 + 4*br*w/3 + 4*br/3 + 4*sr*w^2/3 + 4*sr*w/3 - 2*sr/3 + 2*w^2/3 + 2*w/3 + 2/3:ℂ)=0:=by linear_combination (-1)*q3zzzpz + (1/2)*q3zzzpp + (1/2)*q3zzzpm
 exact absurd (show (1:ℂ)=0 by linear_combination (-sx2/12)*k0 + (bx2/6 - sr*sx2/12 + 1/3)*k1 + (-br*sx2/8 - sx2^2/12)*k2 + (-bx2/6 + sr*sx2/12 - 1/6)*k3 + (br*sx2/8 + sx2^2/12)*k4 + (-sx2/8)*k5 + (-Y21^2/9 + Y21*ax2/9 + Y21*br*sx2/18 + 2*Y21*bx2/9 - Y21*sr*sx2/9 - Y21*sx2/18 + 2*Y21/9 - ax2^2/9 - ax2*br*sx2/9 - ax2*bx2/9 + ax2*sr*sx2/18 + ax2*sx2/9 + 2*ax2/9 - br*bx2*sx2/9 - br*sr*sx2/12 + br*sx2^2/18 + 5*br*sx2/36 + bx2*sr*sx2/18 + sr*sx2^2/9 - sr*sx2/9 + sx2^2/18 - sx2/12 + 1)*Q) one_ne_zero

end Ac.Af
end PEqualNP.Outside.L_gct_215
