-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

def occupation (h m r a : ℝ) := (h + r*a) / m

theorem occupation_range {h m r a : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (hrh : r ≤ h) (hrm : r ≤ m-h) (ha : |a| ≤ 1) :
    0 ≤ occupation h m r a ∧ occupation h m r a ≤ 1 := by
  obtain ⟨hl,hh⟩ := abs_le.mp ha
  constructor
  · exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hl hr]) hm.le
  · exact (div_le_one hm).mpr (by nlinarith [mul_le_mul_of_nonneg_left hh hr])

theorem occupation_moments (s : Finset ℕ) (a : ℕ → ℝ) (h r κ : ℝ)
    (hs : 0 < s.card) (hr : 0 ≤ r)
    (hzero : ∑ i ∈ s, a i = 0) (hsq : κ * s.card ≤ ∑ i ∈ s, (a i)^2) :
    (∑ i ∈ s, occupation h s.card r (a i)) = h ∧
      κ*r ≤ ∑ i ∈ s, occupation h s.card r (a i) * a i := by
  have hm : 0 < (s.card : ℝ) := by exact_mod_cast hs
  unfold occupation
  constructor
  · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hzero,
        mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ h hm.ne'
  · simp_rw [div_mul_eq_mul_div, add_mul, mul_assoc, ← sq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hzero, mul_zero, zero_add, le_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hsq hr]
end DrumShape
