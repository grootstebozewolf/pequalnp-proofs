import PEqualNP.Outside.L_gct_215
import SubG5
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_wWw1_Y11_0 {w e0 e2 s0 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_0 (uB 1) (M0F w (-1-w) w (e0) (1) (e2) l0 p0 q0) (M1F w (-1-w) w (s0) (0) (s2) l1 p1 q1) = 4*l1*s0^2*w^2 + 4*l1*s0^2*w + 4*l1*s0^2 - 4*l1*s2^2*w^2 - 4*l1*s2^2*w - 4*l1*s2^2 + 2*s0^3*w^2 + 2*s0^3*w + 2*s0^2*s2*w^2 + 2*s0^2*s2*w - 2*s0*s2^2*w^2 - 2*s0*s2^2*w - 2*s2^3*w^2 - 2*s2^3*w := by
  simp only [Y1_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24]; ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_wWw1_Y11_2 {w e0 e2 s0 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_2 (uB 1) (M0F w (-1-w) w (e0) (1) (e2) l0 p0 q0) (M1F w (-1-w) w (s0) (0) (s2) l1 p1 q1) = 4*e0^2*l1*w^2 + 4*e0^2*l1*w + 4*e0^2*l1 + 6*e0^2*s0*w^2 + 6*e0^2*s0*w + 2*e0^2*s2*w^2 + 2*e0^2*s2*w + 4*e0*e2*s0*w^2 + 4*e0*e2*s0*w - 4*e0*e2*s2*w^2 - 4*e0*e2*s2*w + 8*e0*l0*s0*w^2 + 8*e0*l0*s0*w + 8*e0*l0*s0 - 4*e0*w^2/3 - 4*e0*w/3 + 2*e0/3 - 4*e2^2*l1*w^2 - 4*e2^2*l1*w - 4*e2^2*l1 - 2*e2^2*s0*w^2 - 2*e2^2*s0*w - 6*e2^2*s2*w^2 - 6*e2^2*s2*w - 8*e2*l0*s2*w^2 - 8*e2*l0*s2*w - 8*e2*l0*s2 + 4*e2*w^2/3 + 4*e2*w/3 - 2*e2/3 + 2*s0*w^2/3 + 2*s0*w/3 + 2*s0/3 - 2*s2*w^2/3 - 2*s2*w/3 - 2*s2/3 := by
  simp only [Y1_2, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24]; ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_wWw1_Y11_3 {w e0 e2 s0 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_3 (uB 1) (M0F w (-1-w) w (e0) (1) (e2) l0 p0 q0) (M1F w (-1-w) w (s0) (0) (s2) l1 p1 q1) = 2*e0^3*w^2 + 2*e0^3*w + 2*e0^2*e2*w^2 + 2*e0^2*e2*w + 4*e0^2*l0*w^2 + 4*e0^2*l0*w + 4*e0^2*l0 - 2*e0*e2^2*w^2 - 2*e0*e2^2*w + 2*e0*w^2/3 + 2*e0*w/3 + 2*e0/3 - 2*e2^3*w^2 - 2*e2^3*w - 4*e2^2*l0*w^2 - 4*e2^2*l0*w - 4*e2^2*l0 - 2*e2*w^2/3 - 2*e2*w/3 - 2*e2/3 := by
  simp only [Y1_3, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24]; ring

end Br
end PEqualNP.Outside.L_gct_215
