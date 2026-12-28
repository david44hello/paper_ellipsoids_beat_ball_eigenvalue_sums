-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem frequent_doubling {f : ℝ → ℝ} {t q C : ℝ} (hC : 0 < C)
    (ht : t ∈ Ioo (0:ℝ) 1) (hq : 0 < q) (hlt : q < t^d)
    (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), r^d ≤ C * f r) :
    ∃ᶠ r in 𝓝[>] (0:ℝ), q * f r ≤ f (t*r) := by
  classical
  by_contra h
  have hbad : ∀ᶠ r in 𝓝[>] (0 : ℝ), f (t * r) < q * f r := by
    simpa only [Filter.Frequently, not_not, not_le] using h
  have hpow : Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2
  have hpowWithin :
      Tendsto (fun n : ℕ => t ^ n) atTop (𝓝[>] (0 : ℝ)) := by
    rw [nhdsWithin, tendsto_inf, tendsto_principal]
    exact ⟨hpow, Filter.Eventually.of_forall fun n => pow_pos ht.1 n⟩
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (hpowWithin.eventually (hf.and hbad))
  have hiter : ∀ n : ℕ, f (t ^ (N + n)) ≤ q ^ n * f (t ^ N) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        calc
          f (t ^ (N + (n + 1))) = f (t * t ^ (N + n)) := by
            congr 1
            rw [show N + (n + 1) = (N + n) + 1 by omega, pow_succ]
            ring
          _ ≤ q * f (t ^ (N + n)) :=
            (hN (N + n) (by omega)).2.le
          _ ≤ q * (q ^ n * f (t ^ N)) :=
            mul_le_mul_of_nonneg_left ih hq.le
          _ = q ^ (n + 1) * f (t ^ N) := by
            rw [pow_succ]
            ring
  have hlower (n : ℕ) :
      (t ^ N) ^ d ≤ (C * f (t ^ N)) * (q / t ^ d) ^ n := by
    have hbase :
        (t ^ (N + n)) ^ d ≤ C * (q ^ n * f (t ^ N)) :=
      (hN (N + n) (by omega)).1.trans
        (mul_le_mul_of_nonneg_left (hiter n) hC.le)
    have heq :
        (t ^ (N + n)) ^ d = (t ^ N) ^ d * (t ^ d) ^ n := by
      rw [pow_add, mul_pow]
      congr 1
      rw [← pow_mul, ← pow_mul, Nat.mul_comm n d]
    have hpos : 0 < (t ^ d) ^ n := pow_pos (pow_pos ht.1 d) n
    calc
      (t ^ N) ^ d ≤ (C * (q ^ n * f (t ^ N))) / (t ^ d) ^ n := by
        apply (le_div_iff₀ hpos).2
        rw [← heq]
        exact hbase
      _ = (C * f (t ^ N)) * (q / t ^ d) ^ n := by
        rw [div_pow]
        ring
  have hratio_nonneg : 0 ≤ q / t ^ d :=
    (div_pos hq (pow_pos ht.1 d)).le
  have hratio_lt : q / t ^ d < 1 := by
    apply (div_lt_iff₀ (pow_pos ht.1 d)).2
    simpa only [one_mul] using hlt
  have hlim :
      Tendsto (fun n : ℕ => (C * f (t ^ N)) * (q / t ^ d) ^ n)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt) :
        Tendsto (fun n : ℕ => (C * f (t ^ N)) * (q / t ^ d) ^ n)
          atTop (𝓝 ((C * f (t ^ N)) * 0)))
  have hzero : (t ^ N) ^ d ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall hlower)
  exact (not_le_of_gt (pow_pos (pow_pos ht.1 N) d)) hzero

end DrumShape
