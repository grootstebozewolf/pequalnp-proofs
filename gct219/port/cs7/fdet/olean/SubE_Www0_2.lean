import PEqualNP.Outside.L_gct_215
import SubG5
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_Www0_pR_3 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : pR_3 (M0F (-1-w) w w (1) (e1) (e2) l0 p0 q0) (M1F (-1-w) w w (0) (s1) (s2) l1 p1 q1) = -16*e1^3*w^2/9 - 16*e1^3*w/9 + 2*e1^2*e2*w^2/3 + 2*e1^2*e2*w/3 - 4*e1^2*l0*w^2/3 - 4*e1^2*l0*w/3 - 4*e1^2*l0/3 + 2*e1^2*p0*w^2/3 + 2*e1^2*p0*w/3 + 2*e1^2*p0/3 + 2*e1^2*q0*w^2/3 + 2*e1^2*q0*w/3 + 2*e1^2*q0/3 - 2*e1^2*w^2/9 - 2*e1^2*w/9 - 2*e1^2/9 + 2*e1*e2^2*w^2/3 + 2*e1*e2^2*w/3 + 10*e1*e2*l0*w^2/3 + 10*e1*e2*l0*w/3 + 10*e1*e2*l0/3 - 2*e1*e2*p0*w^2/3 - 2*e1*e2*p0*w/3 - 2*e1*e2*p0/3 - 2*e1*e2*q0*w^2/3 - 2*e1*e2*q0*w/3 - 2*e1*e2*q0/3 - 4*e1*e2*w^2/9 - 4*e1*e2*w/9 - 4*e1*e2/9 - 10*e1*l0*w^2/3 - 10*e1*l0*w/3 + 5*e1*l0/3 + 2*e1*p0*w^2/3 + 2*e1*p0*w/3 - e1*p0/3 + 2*e1*q0*w^2/3 + 2*e1*q0*w/3 - e1*q0/3 - 2*e1*w^2/9 - 2*e1*w/9 - 2*e1/9 - 16*e2^3*w^2/9 - 16*e2^3*w/9 - 4*e2^2*l0*w^2/3 - 4*e2^2*l0*w/3 - 4*e2^2*l0/3 + 2*e2^2*p0*w^2/3 + 2*e2^2*p0*w/3 + 2*e2^2*p0/3 + 2*e2^2*q0*w^2/3 + 2*e2^2*q0*w/3 + 2*e2^2*q0/3 - 2*e2^2*w^2/9 - 2*e2^2*w/9 - 2*e2^2/9 - 10*e2*l0*w^2/3 - 10*e2*l0*w/3 + 5*e2*l0/3 + 2*e2*p0*w^2/3 + 2*e2*p0*w/3 - e2*p0/3 + 2*e2*q0*w^2/3 + 2*e2*q0*w/3 - e2*q0/3 - 2*e2*w^2/9 - 2*e2*w/9 - 2*e2/9 - 60*l0^3 + 36*l0^2*p0 + 36*l0^2*q0 - 4*l0*w^2/3 - 4*l0*w/3 - 4*l0/3 - 4*p0*w^2/3 - 4*p0*w/3 - 4*p0/3 + 2*q0*w^2/3 + 2*q0*w/3 + 2*q0/3 - 16*w^2/9 - 16*w/9 := by
  simp only [pR_3, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24]; ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_Www0_yW_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : yW_0 (M0F (-1-w) w w (1) (e1) (e2) l0 p0 q0) (M1F (-1-w) w w (0) (s1) (s2) l1 p1 q1) = -24*l1^3*p1 - 24*l1^3*q1 - 12*l1^2*p1 - 30*l1^2*q1 - 4*l1*p1*s1^2*w^2/3 - 4*l1*p1*s1^2*w/3 - 4*l1*p1*s1^2/3 + 4*l1*p1*s1*s2*w^2/3 + 4*l1*p1*s1*s2*w/3 + 4*l1*p1*s1*s2/3 - 4*l1*p1*s2^2*w^2/3 - 4*l1*p1*s2^2*w/3 - 4*l1*p1*s2^2/3 + 4*l1*p1 - 4*l1*q1*s1^2*w^2/3 - 4*l1*q1*s1^2*w/3 - 4*l1*q1*s1^2/3 + 4*l1*q1*s1*s2*w^2/3 + 4*l1*q1*s1*s2*w/3 + 4*l1*q1*s1*s2/3 - 4*l1*q1*s2^2*w^2/3 - 4*l1*q1*s2^2*w/3 - 4*l1*q1*s2^2/3 - 8*l1*q1 - 10*p1*s1^3*w^2/9 - 10*p1*s1^3*w/9 + 2*p1*s1^2*s2*w^2/3 + 2*p1*s1^2*s2*w/3 + 4*p1*s1^2*w^2/9 + 4*p1*s1^2*w/9 + 4*p1*s1^2/9 + 2*p1*s1*s2^2*w^2/3 + 2*p1*s1*s2^2*w/3 - 4*p1*s1*s2*w^2/9 - 4*p1*s1*s2*w/9 - 4*p1*s1*s2/9 - 10*p1*s2^3*w^2/9 - 10*p1*s2^3*w/9 + 4*p1*s2^2*w^2/9 + 4*p1*s2^2*w/9 + 4*p1*s2^2/9 + 8*p1/9 - 10*q1*s1^3*w^2/9 - 10*q1*s1^3*w/9 + 2*q1*s1^2*s2*w^2/3 + 2*q1*s1^2*s2*w/3 - 2*q1*s1^2*w^2/9 - 2*q1*s1^2*w/9 - 2*q1*s1^2/9 + 2*q1*s1*s2^2*w^2/3 + 2*q1*s1*s2^2*w/3 + 2*q1*s1*s2*w^2/9 + 2*q1*s1*s2*w/9 + 2*q1*s1*s2/9 - 10*q1*s2^3*w^2/9 - 10*q1*s2^3*w/9 - 2*q1*s2^2*w^2/9 - 2*q1*s2^2*w/9 - 2*q1*s2^2/9 + 8*q1/9 := by
  simp only [yW_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24]; ring

end Br
end PEqualNP.Outside.L_gct_215
