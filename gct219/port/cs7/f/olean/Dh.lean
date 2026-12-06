import PEqualNP.Outside.L_gct_215
import SubG5
open PEqualNP.Outside.L_gct_215
set_option profiler true
set_option profiler.threshold 500
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_cW_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : cW_0 (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = -15*l1 + p1 + q1 - 4 := by
  simp only [cW_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_pQ_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : pQ_0 (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = 60*l1^2 - 12*l1*p1 - 12*l1*q1 + 32*l1 - 2*p1 - 5*q1 + 4*s1^2*w^2/9 + 4*s1^2*w/9 + 4*s1^2/9 - 10*s1*s2*w^2/9 - 10*s1*s2*w/9 - 10*s1*s2/9 + 4*s2^2*w^2/9 + 4*s2^2*w/9 + 4*s2^2/9 + 2/3 := by
  simp only [pQ_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_pR_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : pR_0 (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = -60*l1^3 + 36*l1^2*p1 + 36*l1^2*q1 - 48*l1^2 + 12*l1*p1 + 30*l1*q1 - 4*l1*s1^2*w^2/3 - 4*l1*s1^2*w/3 - 4*l1*s1^2/3 + 10*l1*s1*s2*w^2/3 + 10*l1*s1*s2*w/3 + 10*l1*s1*s2/3 - 4*l1*s2^2*w^2/3 - 4*l1*s2^2*w/3 - 4*l1*s2^2/3 - 2*l1 + 2*p1*s1^2*w^2/3 + 2*p1*s1^2*w/3 + 2*p1*s1^2/3 - 2*p1*s1*s2*w^2/3 - 2*p1*s1*s2*w/3 - 2*p1*s1*s2/3 + 2*p1*s2^2*w^2/3 + 2*p1*s2^2*w/3 + 2*p1*s2^2/3 - 2*p1 + 2*q1*s1^2*w^2/3 + 2*q1*s1^2*w/3 + 2*q1*s1^2/3 - 2*q1*s1*s2*w^2/3 - 2*q1*s1*s2*w/3 - 2*q1*s1*s2/3 + 2*q1*s2^2*w^2/3 + 2*q1*s2^2*w/3 + 2*q1*s2^2/3 + 4*q1 - 16*s1^3*w^2/9 - 16*s1^3*w/9 + 2*s1^2*s2*w^2/3 + 2*s1^2*s2*w/3 + 4*s1^2*w^2/9 + 4*s1^2*w/9 + 4*s1^2/9 + 2*s1*s2^2*w^2/3 + 2*s1*s2^2*w/3 + 8*s1*s2*w^2/9 + 8*s1*s2*w/9 + 8*s1*s2/9 - 16*s2^3*w^2/9 - 16*s2^3*w/9 + 4*s2^2*w^2/9 + 4*s2^2*w/9 + 4*s2^2/9 + 20/9 := by
  simp only [pR_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_yW_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : yW_0 (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = -24*l1^3*p1 - 24*l1^3*q1 - 12*l1^2*p1 - 30*l1^2*q1 - 4*l1*p1*s1^2*w^2/3 - 4*l1*p1*s1^2*w/3 - 4*l1*p1*s1^2/3 + 4*l1*p1*s1*s2*w^2/3 + 4*l1*p1*s1*s2*w/3 + 4*l1*p1*s1*s2/3 - 4*l1*p1*s2^2*w^2/3 - 4*l1*p1*s2^2*w/3 - 4*l1*p1*s2^2/3 + 4*l1*p1 - 4*l1*q1*s1^2*w^2/3 - 4*l1*q1*s1^2*w/3 - 4*l1*q1*s1^2/3 + 4*l1*q1*s1*s2*w^2/3 + 4*l1*q1*s1*s2*w/3 + 4*l1*q1*s1*s2/3 - 4*l1*q1*s2^2*w^2/3 - 4*l1*q1*s2^2*w/3 - 4*l1*q1*s2^2/3 - 8*l1*q1 - 10*p1*s1^3*w^2/9 - 10*p1*s1^3*w/9 + 2*p1*s1^2*s2*w^2/3 + 2*p1*s1^2*s2*w/3 + 4*p1*s1^2*w^2/9 + 4*p1*s1^2*w/9 + 4*p1*s1^2/9 + 2*p1*s1*s2^2*w^2/3 + 2*p1*s1*s2^2*w/3 - 4*p1*s1*s2*w^2/9 - 4*p1*s1*s2*w/9 - 4*p1*s1*s2/9 - 10*p1*s2^3*w^2/9 - 10*p1*s2^3*w/9 + 4*p1*s2^2*w^2/9 + 4*p1*s2^2*w/9 + 4*p1*s2^2/9 + 8*p1/9 - 10*q1*s1^3*w^2/9 - 10*q1*s1^3*w/9 + 2*q1*s1^2*s2*w^2/3 + 2*q1*s1^2*s2*w/3 - 2*q1*s1^2*w^2/9 - 2*q1*s1^2*w/9 - 2*q1*s1^2/9 + 2*q1*s1*s2^2*w^2/3 + 2*q1*s1*s2^2*w/3 + 2*q1*s1*s2*w^2/9 + 2*q1*s1*s2*w/9 + 2*q1*s1*s2/9 - 10*q1*s2^3*w^2/9 - 10*q1*s2^3*w/9 - 2*q1*s2^2*w^2/9 - 2*q1*s2^2*w/9 - 2*q1*s2^2/9 + 8*q1/9 := by
  simp only [yW_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_Y10_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_0 (uB 0) (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = -4*l1*s1^2*w^2 - 4*l1*s1^2*w - 4*l1*s1^2 - 2*s1^3*w^2 - 2*s1^3*w + 2*s1*s2^2*w^2 + 2*s1*s2^2*w - 4*s1*s2*w^2/3 - 4*s1*s2*w/3 - 4*s1*s2/3 := by
  simp only [Y1_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_Y10_1 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_1 (uB 0) (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = -8*e1*l1*s1*w^2 - 8*e1*l1*s1*w - 8*e1*l1*s1 - 6*e1*s1^2*w^2 - 6*e1*s1^2*w + 2*e1*s2^2*w^2 + 2*e1*s2^2*w - 4*e1*s2*w^2/3 - 4*e1*s2*w/3 - 4*e1*s2/3 + 4*e2*s1*s2*w^2 + 4*e2*s1*s2*w - 4*e2*s1*w^2/3 - 4*e2*s1*w/3 - 4*e2*s1/3 - 4*l0*s1^2*w^2 - 4*l0*s1^2*w - 4*l0*s1^2 - 2*s1^2*w^2 - 2*s1^2*w - 2*s2^2*w^2 - 2*s2^2*w + 4*s2*w^2/3 + 4*s2*w/3 + 4*s2/3 := by
  simp only [Y1_1, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_Y11_0 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_0 (uB 1) (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = -4*l1*s2^2*w^2 - 4*l1*s2^2*w - 4*l1*s2^2 + 2*s1^2*s2*w^2 + 2*s1^2*s2*w - 4*s1*s2*w^2/3 - 4*s1*s2*w/3 - 4*s1*s2/3 - 2*s2^3*w^2 - 2*s2^3*w := by
  simp only [Y1_0, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ev_www0_Y11_1 {w e1 e2 s1 s2 l0 l1 p0 q0 p1 q1:ℂ} : Y1_1 (uB 1) (M0F w w w (1) (e1) (e2) l0 p0 q0) (M1F w w w (0) (s1) (s2) l1 p1 q1) = 4*e1*s1*s2*w^2 + 4*e1*s1*s2*w - 4*e1*s2*w^2/3 - 4*e1*s2*w/3 - 4*e1*s2/3 - 8*e2*l1*s2*w^2 - 8*e2*l1*s2*w - 8*e2*l1*s2 + 2*e2*s1^2*w^2 + 2*e2*s1^2*w - 4*e2*s1*w^2/3 - 4*e2*s1*w/3 - 4*e2*s1/3 - 6*e2*s2^2*w^2 - 6*e2*s2^2*w - 4*l0*s2^2*w^2 - 4*l0*s2^2*w - 4*l0*s2^2 - 2*s1^2*w^2 - 2*s1^2*w + 4*s1*w^2/3 + 4*s1*w/3 + 4*s1/3 - 2*s2^2*w^2 - 2*s2^2*w := by
  simp only [Y1_1, M0F_00, M0F_01, M0F_02, M0F_03, M0F_04, M0F_10, M0F_11, M0F_12, M0F_13, M0F_14, M0F_20, M0F_21, M0F_22, M0F_23, M0F_24, M0F_30, M0F_31, M0F_32, M0F_33, M0F_34, M1F_00, M1F_01, M1F_02, M1F_03, M1F_04, M1F_10, M1F_11, M1F_12, M1F_13, M1F_14, M1F_20, M1F_21, M1F_22, M1F_23, M1F_24, M1F_30, M1F_31, M1F_32, M1F_33, M1F_34, uB_00, uB_01, uB_02, uB_03, uB_04, uB_10, uB_11, uB_12, uB_13, uB_14, uB_20, uB_21, uB_22, uB_23, uB_24];
  grind

end Br
end PEqualNP.Outside.L_gct_215
