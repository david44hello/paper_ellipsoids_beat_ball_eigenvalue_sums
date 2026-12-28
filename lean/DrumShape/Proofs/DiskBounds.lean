-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

def clusterTerm (l s : ℝ) : ℝ :=
  s * (-2 + (l+1)*s / (4*(l+1)*(l+2)-s) + (1-l)*s / (4*(1-l)*(2-l)-s))

theorem disk_bounds {a b c d e f : ℝ} (ha : a ∈ Ioo (5:ℝ) 6) (hb : b ∈ Ioo (14:ℝ) 15)
    (hc : c ∈ Ioo (26:ℝ) 27) (hd : d ∈ Ioo (30:ℝ) 31)
    (he : e ∈ Ioo (40:ℝ) 41) (hf : f ∈ Ioo (49:ℝ) 50) :
    clusterTerm 0 a < 24 ∧ 2 * clusterTerm 1 b < 40 ∧ 2 * clusterTerm 2 c < 155 ∧
    clusterTerm 0 d < -120 ∧ 2 * clusterTerm 3 e < 390 ∧ 2 * clusterTerm 1 f < -570 := by
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  obtain ⟨hc1,hc2⟩ := hc
  obtain ⟨hd1,hd2⟩ := hd
  obtain ⟨he1,he2⟩ := he
  obtain ⟨hf1,hf2⟩ := hf
  have zero (s : ℝ) : clusterTerm 0 s = s * (-2 + s/(8-s) + s/(8-s)) := by
    norm_num [clusterTerm]
  have one (s : ℝ) : clusterTerm 1 s = s * (-2 + 2*s/(24-s)) := by
    norm_num [clusterTerm]
  have two : clusterTerm 2 c = c * (-2 + 3*c/(48-c) + 1) := by
    have hn : c ≠ 0 := by linarith
    norm_num [clusterTerm, hn]
    <;> field_simp
    <;> ring
  have three : clusterTerm 3 e = e * (-2 + 4*e/(80-e) + (-2)*e/(8-e)) := by
    norm_num [clusterTerm]
    <;> ring
  rw [zero,one,two,zero,three,one]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h : a/(8-a) < 3 := (div_lt_iff₀ (by linarith : 0 < 8-a)).mpr (by linarith)
    nlinarith
  · have h : 2*b/(24-b) < 10/3 := (div_lt_iff₀ (by linarith : 0 < 24-b)).mpr (by linarith)
    nlinarith
  · have h : 3*c/(48-c) < 81/21 := (div_lt_iff₀ (by linarith : 0 < 48-c)).mpr (by linarith)
    nlinarith
  · have h : d/(8-d) < -1 := (div_lt_iff_of_neg (by linarith : 8-d < 0)).mpr (by linarith)
    nlinarith
  · have h : 4*e/(80-e) < 164/39 := (div_lt_iff₀ (by linarith : 0 < 80-e)).mpr (by linarith)
    have h' : -2*e/(8-e) < 80/32 :=
      (div_lt_iff_of_neg (by linarith : 8-e < 0)).mpr (by linarith)
    nlinarith
  · have h : 2*f/(24-f) < -(100/26) :=
      (div_lt_iff_of_neg (by linarith : 24-f < 0)).mpr (by linarith)
    nlinarith

theorem weighted_tail {a b c d e f u v w x y z : ℝ}
    (ha : a < 24) (hb : b < 40) (hc : c < 155) (hd : d < -120)
    (he : e < 390) (hf : f < -570) (hu : 0 < u) (hv : u ≤ v)
    (hw : v ≤ w) (hx : w ≤ x) (hy : x ≤ y) (hz : y ≤ z) :
    a+b+c+d+e+f < -81 ∧ a*u + b*v + c*w + d*x + e*y + f*z < 0 := by
  have hv' := hu.trans_le hv
  have hw' := hv'.trans_le hw
  have hx' := hw'.trans_le hx
  have hy' := hx'.trans_le hy
  have hz' := hy'.trans_le hz
  constructor
  · linarith
  · linarith [mul_lt_mul_of_pos_right ha hu, mul_lt_mul_of_pos_right hb hv',
      mul_lt_mul_of_pos_right hc hw', mul_lt_mul_of_pos_right hd hx',
      mul_lt_mul_of_pos_right he hy', mul_lt_mul_of_pos_right hf hz']

end DrumShape
