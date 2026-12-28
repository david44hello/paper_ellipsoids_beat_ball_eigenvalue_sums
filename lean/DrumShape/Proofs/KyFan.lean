-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

/-- Expanding a positive contraction in an eigenbasis gives weights at
most one. Their sum is the desired rank. -/
theorem ky_fan_sum {e w : ℕ → ℝ} (he : Monotone e)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (n : ℕ) {E : ℝ}
    (hm : HasSum w (n : ℝ)) (ht : HasSum (fun i => w i * e i) E) :
    ∑ i ∈ Finset.range n, e i ≤ E := by
  let bound : ℕ → ℝ := fun i => if i < n then e n - e i else 0
  have hf : HasSum bound (∑ i ∈ Finset.range n, bound i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    exact ite_eq_right (show ¬ i < n from fun h => hi (Finset.mem_range.mpr h))
  have hh : ∀ i, e n * w i - w i * e i ≤ bound i := by
    intro i
    unfold bound
    split_ifs with h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr (he h.le))]
    · nlinarith [mul_nonneg (hw i).1 (sub_nonneg.mpr (he (le_of_not_gt h)))]
  have hl := hasSum_le hh ((hm.mul_left (e n)).sub ht) hf
  have hb : (∑ i ∈ Finset.range n, bound i) = n * e n - ∑ i ∈ Finset.range n, e i := by
    calc
      _ = ∑ i ∈ Finset.range n, (e n - e i) := by
        exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      _ = _ := by simp [Finset.sum_sub_distrib]
  rw [hb] at hl
  linarith

theorem ky_fan_riesz {e w : ℕ → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    {M E s : ℝ} (hm : HasSum w M) (ht : HasSum (fun i => w i * e i) E)
    (hs : Summable (fun i => max (s - e i) 0)) :
    s * M - E ≤ ∑' i, max (s - e i) 0 := by
  refine hasSum_le (fun i => ?_) ((hm.mul_left s).sub ht) hs.hasSum
  change s * w i - w i * e i ≤ max (s - e i) 0
  rcases le_total (e i) s with h | h
  · exact le_max_of_le_left (by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr h)])
  · exact le_max_of_le_right (by
      nlinarith [mul_nonneg (hw i).1 (sub_nonneg.mpr h)])

end DrumShape
