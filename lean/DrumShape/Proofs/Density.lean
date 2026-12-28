-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The earlier grant for this proof is preserved. See NOTICE and THIRD_PARTY.md.
-- Modified from AndersonDiffusion/Proofs/Convergence.lean. Isolated the density
-- argument, renamed the enclosing namespace and changed imports for Lean 4.37.1.
module
public import DrumShape.Defs.Claims
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace DrumShape

/-- The density of the span of the exponentials `exp(-ατ)`, `α > 0`, in `L¹([0,∞))`. -/
theorem exponentials_dense_proof (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Set.Ioi 0)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ α ∈ s, 0 < α) ∧
      ∫ t in Set.Ioi (0 : ℝ), |φ t - ∑ α ∈ s, c α * Real.exp (-(α * t))| ≤ ε := by
  obtain ⟨g, hgs, hg1, hgc, hgi⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hφ
    (half_pos hε)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, M < t → g t = 0 := by
    obtain ⟨M, hM⟩ := hgs.isCompact.bddAbove
    exact ⟨M, fun t ht => image_eq_zero_of_notMem_tsupport fun h => absurd (hM h) (not_le.2 ht)⟩
  let h : ℝ → ℝ := fun x => g (-Real.log x) / x
  have hh : Continuous h := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      have h0 : h =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (-M))] with x hx
        by_cases hx0 : x = 0
        · simp [h, hx0]
        · have h1 : |x| < Real.exp (-M) := by simpa using hx
          have h2 := (Real.log_lt_iff_lt_exp (abs_pos.2 hx0)).2 h1
          rw [Real.log_abs] at h2
          simp [h, hM (-Real.log x) (by linarith)]
      exact (continuousAt_const.congr h0.symm)
    · exact (hgc.continuousAt.comp (Real.continuousAt_log hx).neg).div continuousAt_id hx
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh.continuousOn (ε / 2)
    (half_pos hε)
  refine ⟨(Finset.range (p.natDegree + 1)).image fun n : ℕ => (n : ℝ) + 1,
    fun α => p.coeff (⌊α⌋₊ - 1), ?_, ?_⟩
  · intro α hα
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hα
    positivity
  have hsum : ∀ t : ℝ, ∑ α ∈ (Finset.range (p.natDegree + 1)).image fun n : ℕ => (n : ℝ) + 1,
      p.coeff (⌊α⌋₊ - 1) * Real.exp (-(α * t)) = Real.exp (-t) * p.eval (Real.exp (-t)) := by
    intro t
    rw [Finset.sum_image fun a _ b _ hab => by exact_mod_cast add_right_cancel hab,
      Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
    rw [h1, Nat.add_sub_cancel, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hexp : IntegrableOn (fun t : ℝ => ε / 2 * Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      |φ t - ∑ α ∈ (Finset.range (p.natDegree + 1)).image fun n : ℕ => (n : ℝ) + 1,
        p.coeff (⌊α⌋₊ - 1) * Real.exp (-(α * t))| ≤ ‖φ t - g t‖ + ε / 2 * Real.exp (-t) := by
    intro t ht
    rw [hsum]
    have h1 := (hp (Real.exp (-t)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
      simpa using (Set.mem_Ioi.1 ht).le)⟩).le
    have h2 : g t = Real.exp (-t) * h (Real.exp (-t)) := by
      simp only [h, Real.log_exp, neg_neg]
      field_simp
    calc |φ t - Real.exp (-t) * p.eval (Real.exp (-t))|
        ≤ |φ t - g t| + |g t - Real.exp (-t) * p.eval (Real.exp (-t))| := abs_sub_le _ _ _
      _ = ‖φ t - g t‖ + |p.eval (Real.exp (-t)) - h (Real.exp (-t))| * Real.exp (-t) := by
          rw [h2, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm (h _),
            Real.norm_eq_abs, mul_comm (Real.exp (-t)) |_|]
      _ ≤ _ := by gcongr
  calc _ ≤ ∫ t in Set.Ioi (0 : ℝ), (‖φ t - g t‖ + ε / 2 * Real.exp (-t)) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          ((hφ.sub hgi).norm.add hexp) ?_
        exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hbound)
    _ = (∫ t in Set.Ioi (0 : ℝ), ‖φ t - g t‖) + ε / 2 := by
        have h1 : Integrable (fun t => ‖φ t - g t‖) (volume.restrict (Set.Ioi 0)) :=
          (hφ.sub hgi).norm
        rw [integral_add h1 hexp, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    _ ≤ ε := by linarith

end DrumShape
