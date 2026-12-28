-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open Filter Topology
namespace DrumShape

theorem singular_density_scalar {d : ℕ} (hd : 2 ≤ d) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ p r m : ℝ, 0 ≤ p → 0 < r → 0 ≤ m →
      (∀ w : ℝ, 1 ≤ w →
        -(C * (Real.exp (-c * w ^ 2) * r ^ (d - 1 : ℕ) + w / r * m)) ≤ μ) →
      m ≤ C * r * p →
      m ≤ C * p ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) →
      -K * p ≤ μ := by
  let n : ℕ := d - 1
  have hnNat : 0 < n := by unfold n; omega
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  let A := (n : ℝ) / c
  have hA : 0 < A := div_pos hn hc
  refine ⟨C * (A ^ n + C), mul_pos hC (add_pos (pow_pos hA n) hC), ?_⟩
  intro μ p r m hp hr hm hμ hmr hmp
  rcases hp.eq_or_lt with hp0 | hp'
  · subst p
    have hm0 : m = 0 := le_antisymm (by simpa using hmr) hm
    have hs : Tendsto (fun w : ℝ => w ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have he : Tendsto (fun w : ℝ => Real.exp (-c * w ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    have hl : Tendsto (fun w : ℝ => -(C * (Real.exp (-c * w ^ 2) * r ^ n)))
        atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero, neg_zero] using
        ((he.mul_const (r ^ n)).const_mul C).neg
    rw [mul_zero]
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    simpa only [hm0, mul_zero, add_zero] using hμ w hw
  let t := p ^ (1 / (n : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hp' _
  have htPow : t ^ n = p := by
    unfold t
    rw [← Real.rpow_mul_natCast hp'.le, div_mul_cancel₀ _ hn.ne', Real.rpow_one]
  have hd' : (d : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (show d = n + 1 by unfold n; omega)
  have hexp : (d : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 := by
    rw [hd', add_div, div_self hn.ne', add_comm]
  change m ≤ C * p ^ ((d : ℝ) / (n : ℝ)) at hmp
  rw [hexp, Real.rpow_add_one hp'.ne'] at hmp
  have hmt : m ≤ C * (t * p) := hmp
  let w := max 1 (r / t)
  have hw : 1 ≤ w := le_max_left _ _
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hrt : r ≤ w * t := (div_le_iff₀ ht).mp (le_max_right _ _)
  have hmass : w / r * m ≤ C * p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    unfold w
    rcases le_total (r / t) 1 with h | h
    · rw [max_eq_left h, one_mul, mul_right_comm C p r]
      exact hmr
    · rw [max_eq_right h, div_mul_eq_mul_div, div_le_iff₀ ht]
      calc
        r * m ≤ r * (C * (t * p)) := mul_le_mul_of_nonneg_left hmt hr.le
        _ = C * p * r * t := by ring
  let x := c * w ^ 2 / (n : ℝ)
  have hx : (n : ℝ) * x = c * w ^ 2 := mul_div_cancel₀ _ hn.ne'
  have hwExp : w ≤ A * Real.exp x := by
    calc
      w ≤ w ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right hw0 hw
      _ = A * x := by
        unfold A
        rw [div_mul_eq_mul_div, hx, mul_div_cancel_left₀ _ hc.ne']
      _ ≤ A * Real.exp x :=
        mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)) hA.le
  have hdecay : Real.exp (-c * w ^ 2) * w ^ n ≤ A ^ n := by
    calc
      _ ≤ Real.exp (-c * w ^ 2) * (A * Real.exp x) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwExp n) (Real.exp_pos _).le
      _ = A ^ n := by
        rw [mul_pow, ← Real.exp_natCast_mul, hx, mul_left_comm, ← Real.exp_add,
          neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  have hgauss : Real.exp (-c * w ^ 2) * r ^ n ≤ A ^ n * p := by
    calc
      _ ≤ Real.exp (-c * w ^ 2) * (w * t) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt n) (Real.exp_pos _).le
      _ = Real.exp (-c * w ^ 2) * w ^ n * p := by
        rw [mul_pow, htPow, mul_assoc]
      _ ≤ A ^ n * p := mul_le_mul_of_nonneg_right hdecay hp'.le
  refine le_trans ?_ (hμ w hw)
  rw [neg_mul, neg_le_neg_iff, mul_assoc C (A ^ n + C) p, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hgauss hmass) hC.le

end DrumShape
