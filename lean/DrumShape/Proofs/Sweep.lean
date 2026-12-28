-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DisjointBalls

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
namespace DrumShape

variable {d k : ℕ} {f g : Euc d → ℝ}

theorem integrableOn_sublevel_integral (hg : Measurable g) (hf : Integrable f)
    (a b : ℝ) :
    IntegrableOn (fun t => ∫ x in {x | g x ≤ t}, f x) (Ioc a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let S : Set (ℝ × Euc d) := {p | g p.2 ≤ p.1}
  have hG : Measurable (fun p : ℝ × Euc d => g p.2) := hg.comp measurable_snd
  have hS : MeasurableSet S := measurableSet_le hG measurable_fst
  let F : ℝ × Euc d → ℝ := S.indicator (fun p => f p.2)
  have hF : Integrable F ((volume.restrict (Ioc a b)).prod volume) :=
    (hf.comp_snd (volume.restrict (Ioc a b))).indicator hS
  have hrow (t : ℝ) :
      (∫ x, F (t, x)) = ∫ x in {x | g x ≤ t}, f x := by
    have ht : MeasurableSet {x | g x ≤ t} :=
      measurableSet_le hg (measurable_const (a := t))
    rw [← integral_indicator ht]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [F, S, Set.indicator])
  exact hF.integral_prod_left.congr (Eventually.of_forall hrow)

theorem integrableOn_closedBall_integral (y : Euc d) (hf : Integrable f)
    (a b : ℝ) :
    IntegrableOn (fun t => ∫ x in Metric.closedBall y t, f x) (Ioc a b) := by
  have hg : Measurable (fun x : Euc d => dist x y) :=
    (continuous_id.dist continuous_const).measurable
  have heq (t : ℝ) : Metric.closedBall y t = {x | dist x y ≤ t} := by
    ext x
    exact Metric.mem_closedBall
  simp_rw [heq]
  exact integrableOn_sublevel_integral hg hf a b

section

variable [Nonempty (Fin k)] (c : Fin k → Euc d)

theorem measurable_nearestDist : Measurable (nearestDist c) := by
  have hlip : LipschitzWith 1 (nearestDist c) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        abs_nearestDist_sub_le c x y
  exact hlip.continuous.measurable

theorem integrableOn_nearestDist_sublevel_integral (hf : Integrable f)
    (a b : ℝ) :
    IntegrableOn (fun t => ∫ x in {x | nearestDist c x ≤ t}, f x) (Ioc a b) :=
  integrableOn_sublevel_integral (measurable_nearestDist c) hf a b

theorem integral_nearestDist_sublevel_eq_sum (hf : Integrable f) (a b : ℝ)
    (hdis : ∀ t : ℝ, t ≤ b → Pairwise (fun j l =>
      Disjoint (Metric.closedBall (c j) t) (Metric.closedBall (c l) t))) :
    (∫ t in Ioc a b, ∫ x in {x | nearestDist c x ≤ t}, f x) =
      ∑ j, ∫ t in Ioc a b, ∫ x in Metric.closedBall (c j) t, f x := by
  have hint (j : Fin k) :
      Integrable (fun t => ∫ x in Metric.closedBall (c j) t, f x)
        (volume.restrict (Ioc a b)) :=
    integrableOn_closedBall_integral (c j) hf a b
  rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hm (j : Fin k) : MeasurableSet (Metric.closedBall (c j) t) :=
    measurableSet_closedBall
  rw [nearestDist_sublevel c t,
    integral_iUnion hm (hdis t ht.2) hf.integrableOn, tsum_fintype]

end

theorem integrableOn_gaussian_average (hg : Measurable g)
    {U : Set (Euc d)} (hU : volume U ≠ ⊤) {q : ℝ} (hq : 0 < q)
    (a b : ℝ) :
    IntegrableOn (fun t => ∫ x in U, Real.exp (-q * (g x - t) ^ 2))
      (Ioc a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU
  let F : ℝ × Euc d → ℝ := fun p => Real.exp (-q * (g p.2 - p.1) ^ 2)
  have hG : Measurable (fun p : ℝ × Euc d => g p.2 - p.1) :=
    (hg.comp measurable_snd).sub measurable_fst
  have hM : Measurable F :=
    Real.continuous_exp.measurable.comp
      ((measurable_const (a := -q)).mul (hG.pow_const (2 : ℕ)))
  have hF : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict U)) := by
    refine Integrable.of_bound hM.aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    change ‖Real.exp (-q * (g p.2 - p.1) ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (sq_nonneg _))
  exact hF.integral_prod_left

end DrumShape
