-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Localization
public import DrumShape.Proofs.Cut

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem local_power (b : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 8 ≤ R →
    (1 + n * jump (R^((1:ℝ)/3))) ^ b ≤ 1 + K * shrinking R := by
  let m := ⌈b⌉₊
  let a : ℝ := (n : ℝ) * 9
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨(1 + a)^m, by positivity, ?_⟩
  intro R hR
  have hR0 : 0 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hs : 0 ≤ shrinking R := by
    unfold shrinking
    exact Real.rpow_nonneg hR0 _
  have hs1 : shrinking R ≤ 1 := by
    unfold shrinking
    exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
  have hj : (n : ℝ) * jump (R^((1:ℝ)/3)) = a * shrinking R := by
    unfold jump shrinking a
    rw [← Real.rpow_mul_natCast hR0,
      show (1:ℝ) / 3 * ((2:ℕ):ℝ) = 2 / 3 by norm_num,
      neg_div, Real.rpow_neg hR0, div_eq_mul_inv (9:ℝ), mul_assoc]
  rw [hj]
  have hx : 1 ≤ 1 + a * shrinking R :=
    le_add_of_nonneg_right (mul_nonneg ha hs)
  have hle : 1 + a * shrinking R ≤ 1 + a :=
    add_le_add le_rfl (mul_le_of_le_one_right ha hs1)
  have hp : (1 + a * shrinking R)^b ≤ (1 + a * shrinking R)^m :=
    (Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil b)).trans_eq
      (Real.rpow_natCast _ _)
  let S (x : ℝ) := ∑ i ∈ Finset.range m, (1 + x)^i
  have hgeom (x : ℝ) : (1 + x)^m - 1 = S x * x := by
    unfold S
    rw [← geom_sum_mul, add_sub_cancel_left]
  have hsum : S (a * shrinking R) ≤ S a := by
    unfold S
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (zero_le_one.trans hx) hle i
  refine hp.trans (sub_le_iff_le_add'.mp ?_)
  rw [hgeom]
  refine (mul_le_mul_of_nonneg_right hsum (mul_nonneg ha hs)).trans ?_
  rw [← mul_assoc, ← hgeom a]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hs

end DrumShape
