-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Threshold
public import DrumShape.Proofs.Records

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem uniform_count (hd : 2 ≤ d) (hs : SignedCount d) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ t ∈ Ioo (0:ℝ) 1,
      |energyDeficit U 0 t| ≤ K * loss U 1 := by
  let L := weylConst 0 d
  have hl : 0 < L := weylConst_pos le_rfl _
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  refine ⟨616*L*(1+(d:ℝ)/12),by positivity,?_⟩
  intro U hu t ht
  have ht0 := ht.1
  let ν := (d:ℝ)/2
  let s := (d:ℝ)/(12*t)
  have hp : 0 < s := by unfold s;positivity
  have ht1 : t ^ ν ≤ t := Real.rpow_le_self_of_le_one ht0.le ht.2.le (by unfold ν;linarith)
  have hm : t * max 1 s ≤ 1+(d:ℝ)/12 := by
    rw [mul_max_of_nonneg _ _ ht0.le, mul_one]
    apply max_le
    · linarith [ht.2]
    · rw [show t*s = (d:ℝ)/12 by unfold s; field_simp]
      linarith
  have h0 := loss_nonneg U zero_le_one
  have h1 := loss_nonneg U hp.le
  have hle : t * loss U s ≤ (1+(d:ℝ)/12)*loss U 1 :=
    calc
      _ ≤ t * (max 1 s * loss U 1) := mul_le_mul_of_nonneg_left (loss_upper U hp) ht0.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm h0
  have he : energyDeficit U 0 t = L * t^ν * deficit U 0 t := by
    have hn : L * t^ν ≠ 0 := by positivity
    unfold energyDeficit deficit
    simp only [add_zero]
    change L * vol U * t^ν - riesz U 0 t = L * t^ν * (vol U - riesz U 0 t / (L*t^ν))
    rw [mul_sub, mul_div_cancel₀ _ hn]
    ring
  rw [he,abs_mul,abs_of_pos (show 0 < L*t^ν by positivity)]
  calc
    _ ≤ L * t^ν * (616*loss U s) :=
      mul_le_mul_of_nonneg_left (hs U hu t ht0) (by positivity)
    _ ≤ L * t * (616*loss U s) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hle hl.le]

end DrumShape
