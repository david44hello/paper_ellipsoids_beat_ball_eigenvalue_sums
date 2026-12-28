-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Energy
public import DrumShape.Proofs.Endpoint

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

def centerLo (L : ℝ) := 5/4*L
def centerHi (L : ℝ) := 7/4*L

structure WindowBounds (d : ℕ) (b C L : ℝ) : Prop where
  many : b*L*bandUnit d L ≤ (ballCount d (centerHi L):ℝ) - ballCount d (centerLo L)
  cap : (ballCount d (2*L):ℝ) ≤ C*L*bandUnit d L
  interval : ∀ x ∈ Icc (centerLo L) (centerHi L), ∀ r : ℝ, sqrt L ≤ r → r < L/16 →
    (ballCount d (x+r):ℝ) - ballCount d (x-2*r) ≤ C*r*bandUnit d L

theorem window_bounds (hd : 3 ≤ d) (h : WeylRemainder d) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop, WindowBounds d b C L := by
  obtain ⟨A,D,hA,hD,h⟩ := h
  let p := (d:ℝ)/2
  have hp : 0 < p := by unfold p; positivity
  have hdiff : ContDiffOn ℝ 1 (fun u : ℝ => u^p) (Icc 1 2) := by
    intro u hu
    exact (contDiffAt_rpow_const_of_ne (zero_lt_one.trans_le hu.1).ne').contDiffWithinAt
  obtain ⟨K,hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  let b := A*((7/4:ℝ)^p-(5/4:ℝ)^p)/2
  have hb : 0 < b := half_pos (mul_pos hA (sub_pos.mpr
    (rpow_lt_rpow (by norm_num) (by norm_num) hp)))
  let C := A*2^p+3*D+3*A*K
  have hk : 0 ≤ (K:ℝ) := K.coe_nonneg
  have hc : 0 < C := by unfold C; positivity
  refine ⟨b,C,hb,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (2*D/b))] with L hw hL hbig
  have hl := zero_lt_one.trans_le hL
  have hP : 0 < bandUnit d L := rpow_pos_of_pos hl _
  have ht : sqrt L ≤ L := sqrt_le_iff.mpr ⟨hl.le,by nlinarith⟩
  have hh : 2*D*sqrt L ≤ b*L := by
    rw [div_le_iff₀ hb] at hbig
    have h' := mul_le_mul_of_nonneg_right hbig (sqrt_nonneg L)
    nlinarith only [h',congrArg (b*·) (sq_sqrt hl.le)]
  have hm := (abs_le.mp (hw (7/4) (by constructor <;> norm_num))).1
  have hn := (abs_le.mp (hw (5/4) (by constructor <;> norm_num))).2
  constructor
  · unfold centerHi centerLo b p
    unfold b p at hh
    linarith only [hm,hn,mul_le_mul_of_nonneg_right hh hP.le]
  · have h1 := (abs_le.mp (hw 2 (by constructor <;> norm_num))).2
    unfold C p
    linarith only [h1,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hP.le) hD.le,
      show 0 ≤ D*L*bandUnit d L by positivity,show 0 ≤ A*K*L*bandUnit d L by positivity]
  · rintro x ⟨hx,hy⟩ r hr hr'
    have hr0 := (sqrt_nonneg L).trans hr
    unfold centerLo at hx
    unfold centerHi at hy
    let u := (x+r)/L
    let v := (x-2*r)/L
    have hu : u ∈ Icc (1:ℝ) 2 := by
      unfold u; rw [mem_Icc,le_div_iff₀ hl,div_le_iff₀ hl]; constructor <;> linarith
    have hv : v ∈ Icc (1:ℝ) 2 := by
      unfold v; rw [mem_Icc,le_div_iff₀ hl,div_le_iff₀ hl]; constructor <;> linarith
    have h1 := (abs_le.mp (hw u hu)).2
    have h2 := (abs_le.mp (hw v hv)).1
    have he : u*L = x+r := div_mul_cancel₀ _ hl.ne'
    have hf : v*L = x-2*r := div_mul_cancel₀ _ hl.ne'
    rw [he] at h1
    rw [hf] at h2
    have hk' := hK.dist_le_mul u hu v hv
    have huv : v ≤ u := div_le_div_of_nonneg_right (by linarith) hl.le
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr huv)] at hk'
    have h3 := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hk') hl.le
    rw [mul_assoc (K:ℝ),sub_mul u,he,hf] at h3
    change (u^p-v^p)*L ≤ _ at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ A*bandUnit d L by positivity)
    have h5 := mul_le_mul_of_nonneg_right hr (show 0 ≤ D*bandUnit d L by positivity)
    unfold C p
    unfold p at h4
    linarith only [h1,h2,h4,h5,show 0 ≤ A*2^((d:ℝ)/2)*r*bandUnit d L by positivity,
      show 0 ≤ D*r*bandUnit d L by positivity]

end DrumShape
