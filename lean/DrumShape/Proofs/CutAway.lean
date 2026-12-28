-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.HeatLocal
public import DrumShape.Proofs.Radii

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal

namespace DrumShape

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {g : X → ℝ} {a b c : ℝ}

theorem integrable_gaussian_comp (hg : Measurable g) (hc : 0 < c) :
    Integrable (fun x => Real.exp (-c * (g x) ^ 2)) μ := by
  have hM : Measurable (fun x => Real.exp (-c * (g x) ^ 2)) :=
    Real.continuous_exp.measurable.comp
      ((measurable_const (a := -c)).mul (hg.pow_const (2 : ℕ)))
  refine Integrable.of_bound hM.aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  change ‖Real.exp (-c * (g x) ^ 2)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))

theorem exists_gaussian_le (hg : Measurable g) (hc : 0 < c) (hab : a < b) :
    ∃ t ∈ Ioc a b, (∫ x, Real.exp (-c * (g x - t) ^ 2) ∂μ) ≤
      Real.sqrt (Real.pi / c) * μ.real univ / (b - a) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let F : ℝ × X → ℝ := fun p => Real.exp (-c * (g p.2 - p.1) ^ 2)
  have hG : Measurable (fun p : ℝ × X => g p.2 - p.1) :=
    (hg.comp measurable_snd).sub measurable_fst
  have hF : Integrable F ((volume.restrict (Ioc a b)).prod μ) :=
    integrable_gaussian_comp hG hc
  refine (fubini_average_Ioc (K := Real.sqrt (Real.pi / c)) hab hF ?_).2
  intro x
  calc
    (∫ t in Ioc a b, F (t, x)) ≤
        ∫ t : ℝ, Real.exp (-c * (g x - t) ^ 2) :=
      setIntegral_le_integral ((integrable_exp_neg_mul_sq hc).comp_sub_left (g x))
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = ∫ t : ℝ, Real.exp (-c * t ^ 2) :=
      integral_sub_left_eq_self (fun t : ℝ => Real.exp (-c * t ^ 2)) volume (g x)
    _ = Real.sqrt (Real.pi / c) := by rw [integral_gaussian]

end

theorem HeatSum.exterior_bound {d : ℕ} (hd : 2 ≤ d) (hb : BridgeLaw d)
    (J : HeatSum) (hJ : ∀ O : Set (Euc d), IsOpen O → volume O ≠ ⊤ → 0 ≤ J.value O)
    {U : Set (Euc d)} (ho : IsOpen U) (hv : volume U ≠ ⊤)
    {g : Euc d → ℝ} (hg : ∀ x y, |g x - g y| ≤ dist x y)
    (t : ℝ) :
    -(J.prefactor d * ∫ x in U, Real.exp (-J.decay * (g x - t) ^ 2)) ≤
        ∫ x in U ∩ {x | t < g x}, J.j U x := by
  have hd1 : 1 ≤ d := (Nat.le_succ 1).trans hd
  have hlip : LipschitzWith 1 g :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hg x y
  have hgm := hlip.continuous.measurable
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hv
  let O := U ∩ {x | t < g x}
  have hO : IsOpen O := ho.inter (isOpen_lt continuous_const hlip.continuous)
  have hOU : O ⊆ U := inter_subset_left
  have hfin : volume O ≠ ⊤ := ne_top_of_le_ne_top hv (measure_mono hOU)
  let G : Euc d → ℝ := fun x => Real.exp (-J.decay * (g x - t) ^ 2)
  have hG : IntegrableOn G U :=
    integrable_gaussian_comp (μ := volume.restrict U)
      (hgm.sub (measurable_const (a := t))) J.decay_pos
  have hGle : (∫ x in O, G x) ≤ ∫ x in U, G x :=
    setIntegral_mono_set hG (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx => hOU hx)
  have hnonneg : 0 ≤ ∫ x in O, J.j O x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := O)
      (fun _ hx => J.j_off hx), J.total hd1 hO hfin]
    exact hJ O hO hfin
  have hjO := J.integrable_j_on hO hfin
  have hjU := J.integrable_j_on ho hfin
  have herr : (∫ x in O, J.j O x - J.j U x) ≤
      ∫ x in O, J.prefactor d * G x := by
    refine setIntegral_mono_on (hjO.sub hjU)
      ((hG.mono_set hOU).const_mul (J.prefactor d)) hO.measurableSet ?_
    intro x hx
    have hr : 0 < g x - t := sub_pos.mpr hx.2
    have hagree : ∀ y ∈ Metric.ball x (g x - t), y ∈ U ↔ y ∈ O := by
      intro y hy
      have hdist : dist y x < g x - t := Metric.mem_ball.mp hy
      have hty : t < g y := by
        linarith only [hdist, (abs_le.mp (hg y x)).1]
      exact ⟨fun hyU => ⟨hyU, hty⟩, fun hyO => hyO.1⟩
    exact (abs_le.mp (J.abs_j_local hd1 hb ho hO hr hagree)).2
  rw [integral_sub hjO hjU, integral_const_mul] at herr
  have hbound := herr.trans (mul_le_mul_of_nonneg_left hGle (J.prefactor_pos d).le)
  exact neg_le_iff_add_nonneg'.mpr (hnonneg.trans (sub_le_iff_le_add.mp hbound))

end DrumShape
