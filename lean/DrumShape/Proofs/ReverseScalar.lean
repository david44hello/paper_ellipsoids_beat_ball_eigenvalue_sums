-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AxisRank

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem reverse_exponential {F : ℝ → ℝ} {c t : ℝ} (v p : Fin d → ℝ)
    (hv : ∀ i, |v i| ≤ 2) (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : DifferentiableAt ℝ F t)
    (he : F t = c - ∑ i, Real.exp (v i * t) * p i)
    (hbound : ∀ u : ℝ, c - ∑ i, Real.exp (v i * u) * p i ≤ F u) :
    F t - F 0 - 8*t^2*(c - F t) ≤ t * deriv F t := by
  let w (i : Fin d) := Real.exp (v i * t) * p i
  have hs : HasDerivAt (fun u : ℝ => ∑ i, Real.exp (v i * u) * p i)
      (∑ i, v i * w i) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    apply (((hasDerivAt_id' t).const_mul (v i)).exp.mul_const (p i)).congr_deriv
    unfold w
    ring
  have hmin : IsLocalMin (fun u : ℝ =>
      F u - (c - ∑ i, Real.exp (v i * u) * p i)) t := by
    filter_upwards with u
    rw [he, sub_self]
    exact sub_nonneg.mpr (hbound u)
  have hd : deriv F t = -(∑ i, v i * w i) :=
    sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hf.hasDerivAt.sub (hs.const_sub c)))
  have hexp (x : ℝ) (hx : |x| ≤ 2*t) : Real.exp x ≤ 1 + x + 8*t^2 := by
    have hr := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans (by linarith)))).2
    have hsq : |x|^2 ≤ (2*t)^2 := by gcongr
    rw [sq_abs] at hsq
    nlinarith
  have hsum : (∑ i, p i) ≤ (∑ i, w i) - t * (∑ i, v i * w i) +
      8*t^2 * (∑ i, w i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hx : |-(v i * t)| ≤ 2*t := by
      rw [abs_neg, abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_right (hv i) ht
    have hw : 0 ≤ w i := mul_nonneg (Real.exp_pos _).le (hp i)
    calc
      p i = Real.exp (-(v i * t)) * w i := by
        unfold w
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ (1 + -(v i * t) + 8*t^2) * w i :=
        mul_le_mul_of_nonneg_right (hexp _ hx) hw
      _ = _ := by ring
  have h0 := hbound 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h0
  change F t = c - ∑ i, w i at he
  rw [he, hd, sub_sub_cancel, mul_neg]
  linarith only [h0, hsum]

end DrumShape
