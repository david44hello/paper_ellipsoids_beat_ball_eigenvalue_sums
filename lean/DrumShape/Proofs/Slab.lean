-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.ModelFace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def slab (i : Fin d) (a t : ℝ) := box d a ∩ {x | x i ∈ Ioo (-t) 0}

theorem volume_slab (i : Fin d) {a t : ℝ} (ht : 0 < t) (ha : t ≤ a) :
    vol (slab i a t) = faceArea d a * t := by
  classical
  have hcoord : Continuous (fun x : Euc d => x i) := by
    fun_prop
  have hs : MeasurableSet {x : Euc d | x i ∈ Ioo (-t) 0} :=
    measurableSet_Ioo.preimage hcoord.measurable
  have hfun :
      (fun x : Euc d =>
        (Ioo (-t) 0).indicator (fun _ => (1 : ℝ)) (x i)) =
      {x : Euc d | x i ∈ Ioo (-t) 0}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x i ∈ Ioo (-t) 0
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem
          (show x ∈ {y : Euc d | y i ∈ Ioo (-t) 0} from hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem
          (show x ∉ {y : Euc d | y i ∈ Ioo (-t) 0} from hx)]
  have hslab :
      (∫ x in box d a,
        (Ioo (-t) 0).indicator (fun _ => (1 : ℝ)) (x i)) =
      vol (slab i a t) := by
    rw [hfun, setIntegral_indicator hs]
    simp [integral_const, slab, vol, measureReal_def]
  have hsub : Ioo (-t) (0 : ℝ) ⊆ Ioo (-a) a := by
    rintro s ⟨hs₁, hs₂⟩
    constructor <;> linarith
  have hint :
      (∫ s in Ioo (-a) a,
        (Ioo (-t) 0).indicator (fun _ => (1 : ℝ)) s) = t := by
    rw [setIntegral_indicator measurableSet_Ioo]
    simp [inter_eq_right.mpr hsub,
      integral_const, measureReal_def, Real.volume_Ioo, ht.le]
  calc
    vol (slab i a t) =
        ∫ x in box d a,
          (Ioo (-t) 0).indicator (fun _ => (1 : ℝ)) (x i) := hslab.symm
    _ = (2 * a) ^ (d - 1) *
        (∫ s in Ioo (-a) a,
          (Ioo (-t) 0).indicator (fun _ => (1 : ℝ)) s) :=
      box_integral_coord i (lt_of_lt_of_le ht ha)
        (measurable_const.indicator measurableSet_Ioo)
    _ = faceArea d a * t := by
      rw [hint]
      rfl

theorem enlarged_shell (hd : 2 ≤ d) {a h : ℝ} (ha : 1 ≤ a) (hh : 1 ≤ h) :
    vol (box d (a+h) \ box d a) ≤
      (2*(d:ℝ)*2^(d-1)) * h^d * faceArea d a := by
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hh0 : 0 ≤ h := le_trans zero_le_one hh
  have hbase : 2 * (a + h) ≤ 2 * h * (2 * a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) ha0,
      mul_nonneg (sub_nonneg.mpr ha) hh0]
  have hp :
      (2 * (a + h)) ^ (d - 1) ≤
        (2 * h * (2 * a)) ^ (d - 1) := by
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hhpow : h ^ (d - 1) * h = h ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  calc
    vol (box d (a + h) \ box d a) ≤
        2 * (d : ℝ) * h * (2 * (a + h)) ^ (d - 1) := by
      have hshell :=
        box_shell_volume (d := d) hd (a := a + h) (h := h)
          hh0 (by linarith)
      simpa only [add_sub_cancel_right] using hshell
    _ ≤ 2 * (d : ℝ) * h * (2 * h * (2 * a)) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (2 * (d : ℝ) * 2 ^ (d - 1)) * h ^ d * faceArea d a := by
      rw [faceArea, mul_pow, mul_pow, ← hhpow]
      ring

end DrumShape
