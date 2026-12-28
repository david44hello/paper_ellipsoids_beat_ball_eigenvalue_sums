-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Coercive
public import DrumShape.Proofs.Diagonal
public import DrumShape.Proofs.Heat

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- The origin lies inside the undeformed domain. Its squared Euclidean
norm is the sum used in the equation for the deformations. -/
theorem zero_stretch (d : ℕ) : ellipsoid d 0 = ball d := by
  ext x
  simp only [ellipsoid,ball,Metric.mem_ball, dist_zero_right,EuclideanSpace.norm_eq,
    Real.sqrt_lt' one_pos, mem_ofPred_eq,neg_zero,zero_div,ite_self,Real.exp_zero,
    one_mul,one_pow,Real.norm_eq_abs,sq_abs]

theorem normalized_unit (hd : 1 ≤ d) : UnitDomain (normalizedBall d) := by
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hh : 0 < unitBallVol d ^ (-(1:ℝ)/d) := Real.rpow_pos_of_pos hp _
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have he : (unitBallVol d ^ (-(1:ℝ)/d)) ^ d = (unitBallVol d)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,div_mul_cancel₀ _ hd0, Real.rpow_neg_one]
  have hv : volume (Metric.ball (0:Euc d) 1) = ENNReal.ofReal (unitBallVol d) :=
    (ENNReal.ofReal_toReal (unitBall_example d).2.2.ne).symm
  refine ⟨Metric.isOpen_ball,?_⟩
  unfold normalizedBall
  rw [Measure.addHaar_ball_of_pos volume (0:Euc d) hh,finrank_euclideanSpace_fin,he,hv,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

theorem ball_stacks (d : ℕ) : Admissible .stacks (ball d) := by
  refine ⟨unitBall_example d,Metric.isBounded_ball,Filter.Eventually.of_forall fun h => ?_⟩
  intro x hx y hy a b ha hb hab
  constructor
  · exact convex_ball (0:Euc d) 1 hx.1 hy.1 ha hb hab
  intro i hi
  change a * x i + b * y i = h
  rw [hx.2 i hi,hy.2 i hi,← add_mul,hab,one_mul]

/-- In dimension at least two the unit ball belongs to both classes,
has positive variational loss at time one, eigenvalues tending to infinity
and a nonzero closed count for all sufficiently large energies. -/
theorem witness (hd : 2 ≤ d) :
    Admissible .unrestricted (ball d) ∧ Admissible .stacks (ball d) ∧
    0 < loss (ball d) 1 ∧ Tendsto (dirichletEig0 (ball d)) atTop atTop ∧
    (∀ᶠ E in atTop, 1 ≤ dirichletCount (ball d) E) := by
  have hd1 : 1 ≤ d := by omega
  have hU : IsFiniteVolOpen (ball d) := unitBall_example d
  refine ⟨⟨hU,trivial⟩,ball_stacks d,loss_pos_of_poincare hU
    (core_poincare hd1 hU) one_pos,dirichletEig0_tendsto_atTop hd1 hU,?_⟩
  filter_upwards [eventually_ge_atTop (dirichletEig (ball d) 1)] with E hE
  exact (le_dirichletCount_iff_eig_le hd1 hU (by decide : 1 ≤ 1)).mpr hE

end DrumShape
