-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Sweep

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

open Metric

variable {d : ℕ}

def ballTent (r : ℝ) (x : Euc d) := max (2*r - max r ‖x‖) 0 / r

private lemma integral_radius_cutoff (a b c v : ℝ) :
    (∫ t in Ioc a b, if c ≤ t then v else 0) =
      max (b - max a c) 0 * v := by
  have h :
      (Ioc a b).indicator (fun t => if c ≤ t then v else 0)
        =ᵐ[volume] (Icc (max a c) b).indicator (fun _ => v) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
      simp [ae_iff]
    filter_upwards [hne] with t ht
    by_cases ha : a < t
    · have ha' : a ≤ t := ha.le
      by_cases hb : t ≤ b <;> by_cases hc : c ≤ t <;>
        simp [Set.indicator, Set.mem_Ioc, Set.mem_Icc, max_le_iff,
          ha, ha', hb, hc]
    · have ha' : ¬ a ≤ t := by
        intro hle
        exact ht (le_antisymm (not_lt.mp ha) hle)
      simp [Set.indicator, Set.mem_Ioc, Set.mem_Icc, max_le_iff, ha, ha']
  calc
    (∫ t in Ioc a b, if c ≤ t then v else 0) =
        ∫ t : ℝ, (Ioc a b).indicator
          (fun t => if c ≤ t then v else 0) t :=
      (integral_indicator measurableSet_Ioc).symm
    _ = ∫ t : ℝ, (Icc (max a c) b).indicator (fun _ => v) t :=
      integral_congr_ae h
    _ = ∫ t in Icc (max a c) b, v :=
      integral_indicator measurableSet_Icc
    _ = max (b - max a c) 0 * v := by
      simp [Real.volume_real_Icc, smul_eq_mul]

theorem ball_average (z : Euc d) (f : Euc d → ℝ) (hf : Integrable f) (a b : ℝ) :
    (∫ t in Ioc a b, ∫ x in Metric.closedBall z t, f x) =
      ∫ x, max (b - max a (dist x z)) 0 * f x := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  have hbase : Integrable (fun p : ℝ × Euc d => f p.2) (μ.prod volume) := hf.comp_snd μ
  have hS : MeasurableSet {p : ℝ × Euc d | dist p.2 z ≤ p.1} :=
    (isClosed_le (continuous_snd.dist continuous_const)
      continuous_fst).measurableSet
  have hF :
      Integrable
        (fun p : ℝ × Euc d =>
          if dist p.2 z ≤ p.1 then f p.2 else 0)
        (μ.prod volume) := by
    apply (hbase.indicator hS).congr
    filter_upwards [] with p
    by_cases hp : dist p.2 z ≤ p.1
    · rw [Set.indicator_of_mem hp, ite_eq_left hp]
    · rw [Set.indicator_of_notMem hp, ite_eq_right hp]
  calc
    (∫ t in Ioc a b, ∫ x in Metric.closedBall z t, f x) =
        ∫ t in Ioc a b, ∫ x,
          if dist x z ≤ t then f x else 0 := by
      apply integral_congr_ae
      filter_upwards [] with t
      have ht : MeasurableSet (Metric.closedBall z t) :=
        isClosed_closedBall.measurableSet
      rw [← integral_indicator ht]
      rfl
    _ = ∫ x, ∫ t in Ioc a b,
          if dist x z ≤ t then f x else 0 := by
      exact integral_integral_swap
        (f := fun t (x : Euc d) =>
          if dist x z ≤ t then f x else 0) hF
    _ = ∫ x, max (b - max a (dist x z)) 0 * f x := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact integral_radius_cutoff a b (dist x z) (f x)

theorem ballTent_props {r : ℝ} (hr : 0 < r) :
    Continuous (ballTent (d := d) r) ∧ HasCompactSupport (ballTent (d := d) r) ∧
      (∀ x : Euc d, ballTent r x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ Metric.ball (0:Euc d) r, ballTent r x = 1) := by
  have hcont : Continuous (ballTent (d := d) r) := by
    unfold ballTent
    fun_prop
  have hsupp :
      Function.support (ballTent (d := d) r) ⊆
        Metric.closedBall (0 : Euc d) (2 * r) := by
    intro x hx
    change ballTent r x ≠ 0 at hx
    have hnorm : ‖x‖ ≤ 2 * r := by
      by_contra h
      have hlt : 2 * r < ‖x‖ := lt_of_not_ge h
      have hle : 2 * r - max r ‖x‖ ≤ 0 := by
        linarith [le_max_right r ‖x‖]
      exact hx (by simp [ballTent, max_eq_right hle])
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
  have htsupp :
      tsupport (ballTent (d := d) r) ⊆
        Metric.closedBall (0 : Euc d) (2 * r) :=
    closure_minimal hsupp isClosed_closedBall
  have hcompact : HasCompactSupport (ballTent (d := d) r) := by
    change IsCompact (tsupport (ballTent (d := d) r))
    exact (isCompact_closedBall (0 : Euc d) (2 * r)).of_isClosed_subset
      isClosed_closure htsupp
  refine ⟨hcont, hcompact, ?_, ?_⟩
  · intro x
    constructor
    · change 0 ≤ max (2 * r - max r ‖x‖) 0 / r
      exact div_nonneg (le_max_right _ _) hr.le
    · have hnum : max (2 * r - max r ‖x‖) 0 ≤ r := by
        apply max_le
        · linarith [le_max_left r ‖x‖]
        · exact hr.le
      change max (2 * r - max r ‖x‖) 0 / r ≤ 1
      exact (div_le_iff₀ hr).2 (by simpa only [one_mul] using hnum)
  · intro x hx
    have hxr : ‖x‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    change max (2 * r - max r ‖x‖) 0 / r = 1
    rw [max_eq_left hxr.le, show 2 * r - r = r by ring,
      max_eq_left hr.le, div_self (ne_of_gt hr)]

end DrumShape
