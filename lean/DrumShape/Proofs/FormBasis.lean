-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AxisMap
public import DrumShape.Proofs.Parseval

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace BallModes
variable (U : BallModes d) {a : Fin d → ℝ}
variable (h : ∏ k, Real.exp (a k) = 1)

theorem pull_mem (k : ℕ) (h : ∏ k, Real.exp (a k) = 1) :
    MemLp (U.fn k ∘ axes a) 2 (volume.restrict (diagonalDomain a)) := by
  rw [axes_domain]
  exact (U.square k).comp_measurePreserving
    ((axes_mp h).restrict_preimage Metric.isOpen_ball.measurableSet)

def pull (k : ℕ) : Lp ℝ 2 (volume.restrict (diagonalDomain a)) :=
  (U.pull_mem k h).toLp _

theorem orthogonal_pull : Orthonormal ℝ (U.pull h) := by
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [MeasureTheory.L2.inner_def,← U.orth i j]
  calc
    _ = ∫ x in diagonalDomain a, U.fn i (axes a x) * U.fn j (axes a x) := by
      refine integral_congr_ae ?_
      filter_upwards [(U.pull_mem i h).coeFn_toLp,(U.pull_mem j h).coeFn_toLp]
        with x hi hj
      unfold pull
      rw [hi,hj]
      simp [mul_comm]
    _ = _ := by
      rw [axes_domain]
      exact (axes_mp h).setIntegral_preimage_emb (axes_emb a)
        (fun x => U.fn i x * U.fn j x) (ball d)

theorem form_expansion (hs : FormSpectrum d) (a : Fin d → ℝ)
    (h : ∏ k, Real.exp (a k) = 1) :
    Nonempty (ExpansionMatrix (dirichletEig0 (diagonalDomain a))
      (fun i => ∑ k, Real.exp (2*a k) * ∫ x in ball d, (pd k (U.fn i) x)^2)) := by
  obtain ⟨b,hb⟩ := hs a
  refine expansion_from_basis b (U.pull h) (U.orthogonal_pull h) _ _ fun i => ?_
  rw [← axes_energy (U.diff i) h]
  have hc : ContDiff ℝ 1 (U.fn i ∘ axes a) :=
    (U.diff i).comp (LinearMap.toContinuousLinearMap (axes a)).contDiff
  refine hb _ hc ?_ (U.pull_mem i h)
  intro x hx
  apply U.wall i
  have he := (axes_norm a x).trans hx
  nlinarith [norm_nonneg (axes a x)]

end BallModes

theorem ball_weyl (h : WeylEigenvalue d) : BallWeyl d := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨c/2,2*c,half_pos hc,by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hc)),
    ht.eventually (gt_mem_nhds (by linarith : c < 2*c)),eventually_gt_atTop 0] with n h1 h2 hn
  have hp : 0 < scale d n := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨((lt_div_iff₀ hp).mp h1).le,((div_lt_iff₀ hp).mp h2).le⟩

end DrumShape
