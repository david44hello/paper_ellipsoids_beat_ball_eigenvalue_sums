-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskCertificate

@[expose] public noncomputable section
open Filter Set Topology
namespace DrumShape

def besselRatio (l x k : ℕ) : ℝ :=
  (x : ℝ) / (4 * ((k : ℝ) + 1) * ((l : ℝ) + k + 1))

theorem besselTerm_zero (l x : ℕ) : besselTerm l x 0 = 1 := by
  simp only [besselTerm, pow_zero, Nat.add_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))

theorem besselTerm_succ (l x k : ℕ) :
    besselTerm l x (k + 1) = -(besselTerm l x k * besselRatio l x k) := by
  unfold besselTerm besselRatio
  rw [← Nat.add_assoc l k 1, Nat.factorial_succ k, Nat.factorial_succ (l + k),
    pow_succ (-1 : ℝ) k, pow_succ (x : ℝ) k, pow_succ (4 : ℝ) k]
  push_cast
  rw [div_mul_div_comm, ← neg_div]
  congr 1 <;> ring

theorem besselPolynomial_eq_sum (l x N : ℕ) :
    (besselPolynomial l x N : ℝ) =
      ∑ k ∈ Finset.range (N + 1), besselTerm l x k := by
  have hfold (n : ℕ) (w : ℚ) :
      (((List.range n).foldr (fun k z =>
        1 - x * z / (4 * (k + 1 : ℚ) * (l + k + 1 : ℚ))) w : ℚ) : ℝ) =
        (∑ k ∈ Finset.range n, besselTerm l x k) +
          besselTerm l x n * (w : ℝ) := by
    induction n generalizing w with
    | zero => simp [besselTerm_zero]
    | succ n ih =>
      simp only [List.range_succ, List.bind_eq_flatMap, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.pure_def, List.append_nil,
        List.foldr_append, List.foldr_cons, List.foldr_nil] at ih ⊢
      rw [ih, Finset.sum_range_succ, besselTerm_succ]
      unfold besselRatio
      push_cast
      ring
  unfold besselPolynomial
  rw [hfold N 1, Finset.sum_range_succ (besselTerm l x) N]
  simp

theorem besselRatio_mem_Icc (l : ℕ) {x k : ℕ} (hx : x ≤ 50) (hk : 15 ≤ k) :
    besselRatio l x k ∈ Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) < 4 * ((k : ℝ) + 1) * ((l : ℝ) + k + 1) := by
    positivity
  have hx' : (x : ℝ) ≤ 50 := by exact_mod_cast hx
  have hk' : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold besselRatio
  refine ⟨div_nonneg (Nat.cast_nonneg x) hd.le, (div_le_one hd).mpr ?_⟩
  calc
    (x : ℝ) ≤ 4 * ((k : ℝ) + 1) := by linarith
    _ ≤ 4 * ((k : ℝ) + 1) * ((l : ℝ) + k + 1) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))

theorem besselPolynomial_bounds (l x : ℕ) {v : ℝ}
    (hx : x ≤ 50) (hs : HasSum (besselTerm l x) v) :
    (besselPolynomial l x 15 : ℝ) ≤ v ∧ v ≤ (besselPolynomial l x 16 : ℝ) := by
  let S (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, besselTerm l x k
  have hS (n : ℕ) : S (n + 1) = S n + besselTerm l x n :=
    Finset.sum_range_succ (besselTerm l x) n
  have h16 : S 16 ≤ S 17 := by
    rw [show S 17 = S 16 + besselTerm l x 16 from hS 16]
    apply le_add_of_nonneg_right
    unfold besselTerm
    rw [show (-1 : ℝ) ^ 16 = 1 by norm_num]
    positivity
  have hpair (n : ℕ) :
      S (n + 1 + 1) =
        besselRatio l x n • S n + (1 - besselRatio l x n) • S (n + 1) := by
    rw [hS (n + 1), hS n, besselTerm_succ]
    simp only [smul_eq_mul]
    ring
  have hc : Convex ℝ (Icc (S 16) (S 17)) := convex_Icc _ _
  have hmem (n : ℕ) (hn : 16 ≤ n) :
      S n ∈ Icc (S 16) (S 17) ∧ S (n + 1) ∈ Icc (S 16) (S 17) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨⟨le_rfl, h16⟩, ⟨h16, le_rfl⟩⟩
    | succ n hn ih =>
      refine ⟨ih.2, ?_⟩
      rw [hpair n]
      have hr := besselRatio_mem_Icc l hx (show 15 ≤ n by omega)
      exact hc ih.1 ih.2 hr.1 (sub_nonneg.mpr hr.2) (by ring)
  rw [besselPolynomial_eq_sum, besselPolynomial_eq_sum]
  change v ∈ Icc (S 16) (S 17)
  refine isClosed_Icc.mem_of_tendsto hs.tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  exact (hmem n hn).1

end DrumShape
