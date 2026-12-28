-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Gegenbauer
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

private lemma integral_dual_on_span {α : ℝ} (R : Recurrence α)
    (μ : Measure ℝ) (c : ℕ → ℝ)
    (hi : ∀ k l, Integrable (fun t => R.P k t * R.P l t) μ)
    (ho : ∀ k l, (∫ t, R.P k t * R.P l t ∂μ) = if k = l then c k else 0)
    (k : ℕ) {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range R.P)) :
    Integrable (fun t => R.P k t * f t) μ ∧
      (∫ t, R.P k t * f t ∂μ) = R.dual k f * c k := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨l, rfl⟩
      refine ⟨hi k l, ?_⟩
      rw [ho k l, R.orthogonal k l]
      by_cases h : k = l <;> simp [h]
  | zero =>
      constructor
      · simp
      · simp
  | add f g hf hg ihf ihg =>
      have heq : (fun t => R.P k t * (f + g) t) =
          (fun t => R.P k t * f t) + (fun t => R.P k t * g t) := by
        ext t
        simp only [Pi.add_apply, mul_add]
      rw [heq]
      refine ⟨ihf.1.add ihg.1, ?_⟩
      change (∫ t, R.P k t * f t + R.P k t * g t ∂μ) =
        R.dual k (f + g) * c k
      rw [integral_add ihf.1 ihg.1, ihf.2, ihg.2, map_add]
      ring
  | smul a f hf ih =>
      have heq : (fun t => R.P k t * (a • f) t) =
          a • (fun t => R.P k t * f t) := by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      refine ⟨ih.1.smul a, ?_⟩
      change (∫ t, a • (R.P k t * f t) ∂μ) =
        R.dual k (a • f) * c k
      rw [integral_smul, ih.2, map_smul]
      simp only [smul_eq_mul]
      ring

theorem dual_integral {α : ℝ} (R : Recurrence α) (μ : Measure ℝ) (c : ℕ → ℝ)
    (hc : ∀ k, 0 < c k)
    (hi : ∀ k l, Integrable (fun t => R.P k t * R.P l t) μ)
    (ho : ∀ k l, (∫ t, R.P k t * R.P l t ∂μ) = if k = l then c k else 0)
    (k : ℕ) :
    (∫ t, t^2 * (R.P k t)^2 ∂μ) / c k =
      R.dual k (fun t => t^2 * R.P k t) := by
  let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range R.P)
  have hP (n : ℕ) : R.P n ∈ V := by
    exact Submodule.subset_span ⟨n, rfl⟩
  have hXP (n : ℕ) : timesX (R.P n) ∈ V := by
    change (fun t => t * R.P n t) ∈ V
    rw [R.mul n]
    exact V.add_mem (hP (n + 1)) (V.smul_mem (betaG α n) (hP (n - 1)))
  have hXX : timesX (timesX (R.P k)) ∈ V := by
    have hmul : timesX (R.P k) =
        R.P (k + 1) + betaG α k • R.P (k - 1) := R.mul k
    rw [hmul, map_add, map_smul]
    exact V.add_mem (hXP (k + 1)) (V.smul_mem (betaG α k) (hXP (k - 1)))
  have hsq : (fun t : ℝ => t ^ 2 * R.P k t) =
      timesX (timesX (R.P k)) := by
    ext t
    change t ^ 2 * R.P k t = t * (t * R.P k t)
    ring
  have hspan : (fun t : ℝ => t ^ 2 * R.P k t) ∈
      Submodule.span ℝ (Set.range R.P) := by
    rw [hsq]
    exact hXX
  have hproj := (integral_dual_on_span R μ c hi ho k hspan).2
  apply (div_eq_iff (ne_of_gt (hc k))).2
  have hprod : (fun t : ℝ => t ^ 2 * (R.P k t) ^ 2) =
      (fun t : ℝ => R.P k t * (t ^ 2 * R.P k t)) := by
    ext t
    ring
  rw [hprod]
  exact hproj

end DrumShape
