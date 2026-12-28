-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

private lemma discrete_layers_pointwise
    {α : Type*} (c M : ℝ) (hM : 0 ≤ M)
    (S : Set α) (f : α → ℝ) (A : ℕ → Set α)
    (hbound : ∀ x ∈ S, |f x| ≤ M)
    (hdecay : ∀ n : ℕ, ∀ x ∈ S, x ∉ A (n + 1) →
      |f x| ≤ M * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) :
    ∀ m : ℕ, ∀ x ∈ S,
      |f x| ≤ M * Real.exp (-c * (m : ℝ) ^ 2) +
        ∑ n ∈ Finset.range m,
          M * Real.exp (-c * (n : ℝ) ^ 2) *
            (A (n + 1)).indicator (fun _ => (1 : ℝ)) x := by
  intro m
  induction m with
  | zero =>
      intro x hx
      simpa using hbound x hx
  | succ m ih =>
      intro x hx
      by_cases hmem : x ∈ A (m + 1)
      · have hprev := ih x hx
        have hnon :
            0 ≤ M * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) :=
          mul_nonneg hM (Real.exp_nonneg _)
        rw [Finset.sum_range_succ, Set.indicator_of_mem hmem, mul_one]
        linarith
      · have hd :
            |f x| ≤ M * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hdecay m x hx hmem
        have hnon :
            0 ≤ ∑ n ∈ Finset.range (m + 1),
              M * Real.exp (-c * (n : ℝ) ^ 2) *
                (A (n + 1)).indicator (fun _ => (1 : ℝ)) x := by
          apply Finset.sum_nonneg
          intro n hn
          by_cases hnmem : x ∈ A (n + 1)
          · simp only [Set.indicator_of_mem hnmem, mul_one]
            exact mul_nonneg hM (Real.exp_nonneg _)
          · simp only [Set.indicator_of_notMem hnmem, mul_zero, le_refl]
        exact hd.trans (le_add_of_nonneg_right hnon)

private lemma discrete_layers_summable (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ =>
      ((n : ℝ) + 1) ^ d * Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
  let a : ℝ := c / 2
  have ha : 0 < a := by
    dsimp [a]
    positivity
  change Summable (fun n : ℕ =>
    ((n : ℝ) + 1) ^ d * Real.exp (-a * (n : ℝ) ^ 2))
  have hbase :
      Summable (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-a * (n : ℝ))) := by
    exact Real.summable_pow_mul_exp_neg_nat_mul d ha
  have hshift :
      Summable (fun n : ℕ =>
        ((n : ℝ) + 1) ^ d * Real.exp (-a * ((n : ℝ) + 1))) := by
    have ht := (summable_nat_add_iff 1).2 hbase
    simpa only [Nat.cast_add, Nat.cast_one] using ht
  have hlinear :
      Summable (fun n : ℕ =>
        ((n : ℝ) + 1) ^ d * Real.exp (-a * (n : ℝ))) := by
    apply (hshift.mul_left (Real.exp a)).congr
    intro n
    calc
      Real.exp a *
          (((n : ℝ) + 1) ^ d * Real.exp (-a * ((n : ℝ) + 1))) =
          ((n : ℝ) + 1) ^ d *
            (Real.exp a * Real.exp (-a * ((n : ℝ) + 1))) := by ring
      _ = ((n : ℝ) + 1) ^ d * Real.exp (-a * (n : ℝ)) := by
        rw [← Real.exp_add,
          show a + -a * ((n : ℝ) + 1) = -a * (n : ℝ) by ring]
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hlinear
  intro n
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hn2 (neg_nonpos.mpr ha.le))

theorem discrete_layers (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ M p q w : ℝ, 0 ≤ M → 0 ≤ p → 0 ≤ q → 1 ≤ w →
    ∀ (S : Set (Euc d)) (f : Euc d → ℝ) (A : ℕ → Set (Euc d)),
      MeasurableSet S → volume S ≠ ⊤ → IntegrableOn f S →
      (∀ n, MeasurableSet (A n) ∧ A n ⊆ S) →
      (∀ n : ℕ, vol (A (n+1)) ≤ ((n:ℝ)+1)^d * (p + (if w < (n:ℝ)+1 then q else 0))) →
      (∀ x ∈ S, |f x| ≤ M) →
      (∀ n : ℕ, ∀ x ∈ S, x ∉ A (n+1) → |f x| ≤ M * Real.exp (-c * ((n:ℝ)+1)^2)) →
      (∫ x in S, f x) ≤ K*M*(p + q*Real.exp (-(c/2)*(w-1)^2)) := by
  let g : ℕ → ℝ := fun n =>
    ((n : ℝ) + 1) ^ d * Real.exp (-(c / 2) * (n : ℝ) ^ 2)
  have hg : Summable g := discrete_layers_summable d hc
  have hgn (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    positivity
  have htotal : 0 ≤ ∑' n, g n := tsum_nonneg hgn
  refine ⟨(∑' n, g n) + 1, by linarith, ?_⟩
  intro M p q w hM hp hq hw S f A hS hSfin hf hA hvol hbound hdecay
  let B : ℝ := p + q * Real.exp (-(c / 2) * (w - 1) ^ 2)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hneg : -(c / 2) ≤ 0 := by linarith
  have hlocal (n : ℕ) :
      (p + (if w < (n : ℝ) + 1 then q else 0)) *
          Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ B := by
    have heone :
        Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ 1 := by
      calc
        Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr
            (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _))
        _ = 1 := Real.exp_zero
    have hpe :
        p * Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ p := by
      calc
        p * Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ p * 1 :=
          mul_le_mul_of_nonneg_left heone hp
        _ = p := mul_one p
    by_cases hwn : w < (n : ℝ) + 1
    · rw [ite_eq_left hwn]
      have hsq : (w - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hzero : 0 ≤ w - 1 := by linarith
        have hle : w - 1 ≤ (n : ℝ) := by linarith
        simpa only [pow_two] using mul_self_le_mul_self hzero hle
      have hew :
          Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤
            Real.exp (-(c / 2) * (w - 1) ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq hneg)
      have hqe := mul_le_mul_of_nonneg_left hew hq
      dsimp [B]
      nlinarith [hpe, hqe]
    · rw [ite_eq_right hwn, add_zero]
      exact hpe.trans (by
        dsimp [B]
        exact le_add_of_nonneg_right
          (mul_nonneg hq (Real.exp_nonneg _)))
  have hsplit (n : ℕ) :
      Real.exp (-c * (n : ℝ) ^ 2) =
        Real.exp (-(c / 2) * (n : ℝ) ^ 2) *
          Real.exp (-(c / 2) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hterm (n : ℕ) :
      M * Real.exp (-c * (n : ℝ) ^ 2) * vol (A (n + 1)) ≤
        M * B * g n := by
    calc
      M * Real.exp (-c * (n : ℝ) ^ 2) * vol (A (n + 1)) ≤
          M * Real.exp (-c * (n : ℝ) ^ 2) *
            (((n : ℝ) + 1) ^ d *
              (p + (if w < (n : ℝ) + 1 then q else 0))) :=
        mul_le_mul_of_nonneg_left (hvol n)
          (mul_nonneg hM (Real.exp_nonneg _))
      _ = (M * ((n : ℝ) + 1) ^ d *
            Real.exp (-(c / 2) * (n : ℝ) ^ 2)) *
          ((p + (if w < (n : ℝ) + 1 then q else 0)) *
            Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
        rw [hsplit n]
        ring
      _ ≤ (M * ((n : ℝ) + 1) ^ d *
            Real.exp (-(c / 2) * (n : ℝ) ^ 2)) * B :=
        mul_le_mul_of_nonneg_left (hlocal n) (by positivity)
      _ = M * B * g n := by
        dsimp [g]
        ring
  have : IsFiniteMeasure (volume.restrict S) := by
    constructor
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      (lt_top_iff_ne_top.mpr hSfin : volume S < ⊤)
  have hindint (n : ℕ) :
      IntegrableOn ((A (n + 1)).indicator (fun _ => (1 : ℝ))) S := by
    exact (integrable_const (1 : ℝ)).indicator (hA (n + 1)).1
  have hindval (n : ℕ) :
      (∫ x in S, (A (n + 1)).indicator (fun _ => (1 : ℝ)) x) =
        vol (A (n + 1)) := by
    rw [setIntegral_indicator (hA (n+1)).1,inter_eq_right.mpr (hA (n+1)).2,
      setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hconst (r : ℝ) :
      (∫ _x in S, r) = vol S * r := by
    simp [integral_const, vol, Measure.real, smul_eq_mul]
  let b : ℕ → Euc d → ℝ := fun n x =>
    M * Real.exp (-c * (n : ℝ) ^ 2) *
      (A (n + 1)).indicator (fun _ => (1 : ℝ)) x
  have hbi (n : ℕ) : IntegrableOn (b n) S := by
    dsimp [b]
    exact (hindint n).const_mul _
  have hbval (n : ℕ) :
      (∫ x in S, b n x) =
        M * Real.exp (-c * (n : ℝ) ^ 2) * vol (A (n + 1)) := by
    dsimp [b]
    rw [integral_const_mul, hindval n]
  have hsumint (m : ℕ) :
      IntegrableOn (fun x => ∑ n ∈ Finset.range m, b n x) S := by
    exact integrable_finsetSum (Finset.range m) fun n _ => hbi n
  have hsumval (m : ℕ) :
      (∫ x in S, ∑ n ∈ Finset.range m, b n x) =
        ∑ n ∈ Finset.range m,
          M * Real.exp (-c * (n : ℝ) ^ 2) * vol (A (n + 1)) := by
    rw [integral_finsetSum (Finset.range m) (fun n _ => hbi n)]
    exact Finset.sum_congr rfl (fun n _ => hbval n)
  have hpoint :=
    discrete_layers_pointwise c M hM S f A hbound hdecay
  have hm (m : ℕ) :
      (∫ x in S, f x) ≤
        vol S * (M * Real.exp (-c * (m : ℝ) ^ 2)) +
          M * B * ∑ n ∈ Finset.range m, g n := by
    calc
      (∫ x in S, f x) ≤
          ∫ x in S,
            M * Real.exp (-c * (m : ℝ) ^ 2) +
              ∑ n ∈ Finset.range m, b n x := by
        apply integral_mono_ae hf
          ((integrable_const _).add (hsumint m))
        filter_upwards [ae_restrict_mem hS] with x hx
        exact (le_abs_self (f x)).trans (hpoint m x hx)
      _ = vol S * (M * Real.exp (-c * (m : ℝ) ^ 2)) +
          ∑ n ∈ Finset.range m,
            M * Real.exp (-c * (n : ℝ) ^ 2) * vol (A (n + 1)) := by
        rw [integral_add (integrable_const _) (hsumint m),
          hconst, hsumval m]
      _ ≤ vol S * (M * Real.exp (-c * (m : ℝ) ^ 2)) +
          M * B * ∑ n ∈ Finset.range m, g n := by
        apply add_le_add le_rfl
        calc
          (∑ n ∈ Finset.range m,
              M * Real.exp (-c * (n : ℝ) ^ 2) * vol (A (n + 1))) ≤
              ∑ n ∈ Finset.range m, M * B * g n :=
            Finset.sum_le_sum (fun n _ => hterm n)
          _ = M * B * ∑ n ∈ Finset.range m, g n := by
            rw [Finset.mul_sum]
  have htaille (n : ℕ) :
      Real.exp (-c * (n : ℝ) ^ 2) ≤ g n := by
    have hpow : 1 ≤ ((n : ℝ) + 1) ^ d := by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_le_pow₀ hn
    have hccomp : -c ≤ -(c / 2) := by linarith
    calc
      Real.exp (-c * (n : ℝ) ^ 2) ≤
          Real.exp (-(c / 2) * (n : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hccomp (sq_nonneg _))
      _ = 1 * Real.exp (-(c / 2) * (n : ℝ) ^ 2) := (one_mul _).symm
      _ ≤ g n := by
        dsimp [g]
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
  have htail :
      Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2))
        atTop (𝓝 0) :=
    squeeze_zero (fun n => Real.exp_nonneg _) htaille hg.tendsto_atTop_zero
  have hlim :
      Tendsto
        (fun m : ℕ =>
          vol S * (M * Real.exp (-c * (m : ℝ) ^ 2)) +
            M * B * ∑ n ∈ Finset.range m, g n)
        atTop (𝓝 (M * B * ∑' n, g n)) := by
    have h₁ :
        Tendsto
          (fun m : ℕ => vol S * (M * Real.exp (-c * (m : ℝ) ^ 2)))
          atTop (𝓝 (vol S * (M * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul htail)
    have h₂ :
        Tendsto
          (fun m : ℕ => M * B * ∑ n ∈ Finset.range m, g n)
          atTop (𝓝 (M * B * ∑' n, g n)) :=
      tendsto_const_nhds.mul hg.hasSum.tendsto_sum_nat
    simpa only [mul_zero, zero_add] using h₁.add h₂
  change (∫ x in S, f x) ≤ ((∑' n, g n) + 1) * M * B
  calc
    (∫ x in S, f x) ≤ M * B * ∑' n, g n :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hm)
    _ ≤ M * B * (∑' n, g n) + M * B :=
      le_add_of_nonneg_right (mul_nonneg hM hB)
    _ = ((∑' n, g n) + 1) * M * B := by ring

end DrumShape
