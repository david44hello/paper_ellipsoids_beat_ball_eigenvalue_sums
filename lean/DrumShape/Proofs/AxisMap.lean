-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Diagonal

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {a : Fin d → ℝ}

def axes (a : Fin d → ℝ) : Euc d →ₗ[ℝ] Euc d :=
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  e.toLinearMap.comp ((Matrix.toLin' (Matrix.diagonal (fun k => Real.exp (a k)))).comp
    e.symm.toLinearMap)

theorem axes_apply (a : Fin d → ℝ) (x : Euc d) (k : Fin d) :
    axes a x k = Real.exp (a k) * x k :=
  Matrix.mulVec_diagonal (fun j => Real.exp (a j)) (WithLp.ofLp x) k

theorem axes_det (a : Fin d → ℝ) : LinearMap.det (axes a) = ∏ k, Real.exp (a k) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  exact (LinearMap.det_conj (Matrix.toLin' (Matrix.diagonal (fun k => Real.exp (a k)))) e).trans
    ((Matrix.det_mulVecLin _).trans Matrix.det_diagonal)

theorem axes_emb (a : Fin d → ℝ) : MeasurableEmbedding (axes a) := by
  have h : LinearMap.det (axes a) ≠ 0 := by rw [axes_det]; positivity
  exact ((axes a).equivOfDetNeZero h).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

theorem axes_mp (h : ∏ k, Real.exp (a k) = 1) :
    MeasurePreserving (axes a) volume volume := by
  have he := (axes_det a).trans h
  have hm := (axes a).continuous_of_finiteDimensional.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.addHaar_preimage_linearMap volume
    (he.trans_ne one_ne_zero),he,inv_one, abs_one,ENNReal.ofReal_one,one_mul]

theorem axes_norm (a : Fin d → ℝ) (x : Euc d) :
    ‖axes a x‖^2 = ∑ k, (Real.exp (a k)*x k)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,axes_apply,Real.norm_eq_abs,sq_abs]

theorem axes_domain (a : Fin d → ℝ) : diagonalDomain a = axes a ⁻¹' ball d := by
  ext x
  change _ ↔ dist (axes a x) 0 < 1
  rw [dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,axes_norm,one_pow]
  rfl

theorem axes_single (a : Fin d → ℝ) (k : Fin d) :
    axes a (EuclideanSpace.single k 1) = Real.exp (a k) • EuclideanSpace.single k 1 := by
  ext j
  rw [axes_apply]
  by_cases he : j = k
  · subst j; simp
  simp [he]

theorem axes_deriv {f : Euc d → ℝ} (hf : Differentiable ℝ f) (a : Fin d → ℝ)
    (x : Euc d) (k : Fin d) :
    pd k (f ∘ axes a) x = Real.exp (a k) * pd k f (axes a x) := by
  let T : Euc d →L[ℝ] Euc d := LinearMap.toContinuousLinearMap (axes a)
  have h := ((hf (T x)).hasFDerivAt.comp x T.hasFDerivAt).fderiv
  unfold pd
  change fderiv ℝ (f ∘ T) x _ = _
  rw [h,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (axes a x) (axes a (EuclideanSpace.single k 1)) = _
  rw [axes_single,map_smul,smul_eq_mul]

theorem axes_energy {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f)
    (h : ∏ k, Real.exp (a k) = 1) :
    (∫ x in diagonalDomain a, gradSq (f ∘ axes a) x) =
      ∑ k, Real.exp (2*a k) * ∫ x in ball d, (pd k f x)^2 := by
  let g (k : Fin d) (y : Euc d) := Real.exp (2*a k) * (pd k f y)^2
  have hi (k) : IntegrableOn (g k) (ball d) := by
    have hc : Continuous (pd k f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hg : Continuous (g k) := continuous_const.mul (hc.pow 2)
    exact (hg.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Euc d) 1)).mono_set Metric.ball_subset_closedBall
  have hp : gradSq (f ∘ axes a) = fun x => ∑ k, g k (axes a x) := by
    funext x
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [axes_deriv (hf.differentiable one_ne_zero),mul_pow]
    unfold g
    rw [two_mul,Real.exp_add,sq]
  rw [hp,axes_domain,(axes_mp h).setIntegral_preimage_emb (axes_emb a)
      (fun x => ∑ k, g k x) (ball d), integral_finsetSum _ (fun k _ => hi k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

end DrumShape
