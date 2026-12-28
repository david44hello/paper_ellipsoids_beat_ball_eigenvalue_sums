-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AxisRank

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem pull_eigenfunctions (h : SmoothEigenfunctions d)
    (a : Fin d → ℝ) (ha : ∏ k, Real.exp (a k) = 1) :
    ∃ U : BallModes d, ∀ i,
      (∑ k, Real.exp (2*a k) * ∫ x in ball d, (pd k (U.fn i) x)^2) =
        dirichletEig0 (diagonalDomain a) i := by
  obtain ⟨f,hf,hwall,hmem,horth,henergy⟩ := h a
  let g (i : ℕ) := f i ∘ axes (-a)
  have hinv (b : Fin d → ℝ) (x : Euc d) : axes (-b) (axes b x) = x := by
    ext k
    rw [axes_apply,axes_apply,Pi.neg_apply,← mul_assoc,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,one_mul]
  have hright (x : Euc d) : axes a (axes (-a) x) = x := by
    simpa only [neg_neg] using hinv (-a) x
  have hneg : ∏ k, Real.exp ((-a) k) = 1 := by
    simp only [Pi.neg_apply,Real.exp_neg,Finset.prod_inv_distrib,ha,inv_one]
  have hball : ball d = axes (-a) ⁻¹' diagonalDomain a := by
    rw [axes_domain]
    ext x
    change x ∈ ball d ↔ axes a (axes (-a) x) ∈ ball d
    rw [hright]
  have hdiff (i : ℕ) : ContDiff ℝ 1 (g i) :=
    (hf i).comp (LinearMap.toContinuousLinearMap (axes (-a))).contDiff
  refine ⟨⟨g,hdiff,?_,?_,?_⟩,?_⟩
  · intro i x hx
    apply hwall i (axes (-a) x)
    rw [← axes_norm a (axes (-a) x),hright,hx,one_pow]
  · intro i
    rw [hball]
    exact (hmem i).comp_measurePreserving
      ((axes_mp hneg).restrict_preimage (isOpen_diagonal a).measurableSet)
  · intro i j
    rw [hball]
    exact ((axes_mp hneg).setIntegral_preimage_emb (axes_emb (-a))
      (fun x => f i x * f j x) (diagonalDomain a)).trans (horth i j)
  · intro i
    have hcomp : g i ∘ axes a = f i := by
      funext x
      change f i (axes (-a) (axes a x)) = f i x
      rw [hinv]
    have he := axes_energy (hdiff i) ha
    rw [hcomp] at he
    exact he.symm.trans (henergy i)

end DrumShape
