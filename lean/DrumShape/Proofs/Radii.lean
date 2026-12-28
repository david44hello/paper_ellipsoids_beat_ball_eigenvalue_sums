-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter

namespace DrumShape

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {g : X → ℝ} {h a b c : ℝ}

theorem fubini_average_Ioc {F : ℝ × X → ℝ} {K : ℝ} (hab : a < b)
    (hF : Integrable F ((volume.restrict (Ioc a b)).prod μ))
    (hK : ∀ x, (∫ t in Ioc a b, F (t, x)) ≤ K) :
    (∫ t in Ioc a b, (∫ x, F (t, x) ∂μ)) ≤ K * μ.real univ ∧
      ∃ t ∈ Ioc a b, (∫ x, F (t, x) ∂μ) ≤ K * μ.real univ / (b - a) := by
  have hle : (∫ t in Ioc a b, (∫ x, F (t, x) ∂μ)) ≤ K * μ.real univ := by
    rw [integral_integral_swap (f := fun t x => F (t, x)) hF]
    calc
      _ ≤ ∫ _x, K ∂μ :=
        integral_mono hF.integral_prod_right (integrable_const K) hK
      _ = K * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  refine ⟨hle, ?_⟩
  let f : ℝ → ℝ := fun t => ∫ x, F (t, x) ∂μ
  let m := K * μ.real univ / (b - a)
  have hf : IntegrableOn f (Ioc a b) := hF.integral_prod_left
  have hm : IntegrableOn (fun _ : ℝ => m) (Ioc a b) :=
    integrableOn_const (by simp)
  have hd : IntegrableOn (fun t => f t - m) (Ioc a b) := hf.sub hm
  change ∃ t ∈ Ioc a b, f t ≤ m
  by_contra! hlt
  have hp (t : ℝ) (ht : t ∈ Ioc a b) : 0 < f t - m :=
    sub_pos.mpr (hlt t ht)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun t => f t - m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hp t ht).le
  have hpos : 0 < ∫ t in Ioc a b, f t - m := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hn hd]
    have hv : 0 < volume (Ioc a b) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hv.trans_le (measure_mono fun t ht => ⟨(hp t ht).ne', ht⟩)
  have hmul : (b - a) * m = K * μ.real univ :=
    mul_div_cancel₀ _ (sub_pos.mpr hab).ne'
  rw [integral_sub hf hm, setIntegral_const, Real.volume_real_Ioc_of_le hab.le,
    smul_eq_mul, hmul] at hpos
  exact (sub_pos.mp hpos).not_ge hle

theorem integral_strip_le_and_exists (hg : Measurable g) (hh : 0 ≤ h) (hab : a < b) :
    (∫ t in Ioc a b, μ.real {x | g x < t ∧ t ≤ g x + h}) ≤ h * μ.real univ ∧
      ∃ t ∈ Ioc a b, μ.real {x | g x < t ∧ t ≤ g x + h} ≤
        h * μ.real univ / (b - a) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let S : Set (ℝ × X) := {p | g p.2 < p.1 ∧ p.1 ≤ g p.2 + h}
  have hG : Measurable (fun p : ℝ × X => g p.2) := hg.comp measurable_snd
  have hS : MeasurableSet S :=
    (measurableSet_lt hG measurable_fst).inter
      (measurableSet_le measurable_fst (hG.add_const h))
  let F := S.indicator (1 : ℝ × X → ℝ)
  have hF : Integrable F ((volume.restrict (Ioc a b)).prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hrow (t : ℝ) :
      μ.real {x | g x < t ∧ t ≤ g x + h} = ∫ x, F (t, x) ∂μ := by
    have hs : MeasurableSet {x | g x < t ∧ t ≤ g x + h} :=
      (measurableSet_lt hg (measurable_const (a := t))).inter
        (measurableSet_le (measurable_const (a := t)) (hg.add_const h))
    rw [← integral_indicator_one hs]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [F, S, Set.indicator])
  simp_rw [hrow]
  refine fubini_average_Ioc hab hF ?_
  intro x
  calc
    (∫ t in Ioc a b, F (t, x)) =
        (volume.restrict (Ioc a b)).real (Ioc (g x) (g x + h)) := by
      rw [← integral_indicator_one measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        simp [F, S, Set.indicator])
    _ ≤ volume.real (Ioc (g x) (g x + h)) := by
      rw [measureReal_restrict_apply measurableSet_Ioc]
      exact measureReal_mono inter_subset_left (by simp)
    _ = h := by
      rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hh), add_sub_cancel_left]

theorem integral_strip_le (hg : Measurable g) (hh : 0 ≤ h) (hab : a < b) :
    (∫ t in Ioc a b, μ.real {x | g x < t ∧ t ≤ g x + h}) ≤ h * μ.real univ :=
  (integral_strip_le_and_exists (μ := μ) hg hh hab).1

theorem exists_strip_le (hg : Measurable g) (hh : 0 ≤ h) (hab : a < b) :
    ∃ t ∈ Ioc a b, μ.real {x | g x < t ∧ t ≤ g x + h} ≤
      h * μ.real univ / (b - a) :=
  (integral_strip_le_and_exists (μ := μ) hg hh hab).2

theorem integral_gaussian_average_le (hg : Measurable g) (hc : 0 < c) (hab : a < b) :
    (∫ t in Ioc a b, (∫ x, Real.exp (-c * (g x - t) ^ 2) ∂μ)) ≤
      Real.sqrt (Real.pi / c) * μ.real univ := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let F : ℝ × X → ℝ := fun p => Real.exp (-c * (g p.2 - p.1) ^ 2)
  have hG : Measurable (fun p : ℝ × X => g p.2 - p.1) :=
    (hg.comp measurable_snd).sub measurable_fst
  have hM : Measurable F :=
    Real.continuous_exp.measurable.comp
      ((measurable_const (a := -c)).mul (hG.pow_const (2 : ℕ)))
  have hF : Integrable F ((volume.restrict (Ioc a b)).prod μ) := by
    refine Integrable.of_bound hM.aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    change ‖Real.exp (-c * (g p.2 - p.1) ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  refine (fubini_average_Ioc (K := Real.sqrt (Real.pi / c)) hab hF ?_).1
  intro x
  calc
    (∫ t in Ioc a b, F (t, x)) ≤
        ∫ t : ℝ, Real.exp (-c * (g x - t) ^ 2) :=
      setIntegral_le_integral ((integrable_exp_neg_mul_sq hc).comp_sub_left (g x))
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = ∫ t : ℝ, Real.exp (-c * t ^ 2) :=
      integral_sub_left_eq_self (fun t : ℝ => Real.exp (-c * t ^ 2)) volume (g x)
    _ = Real.sqrt (Real.pi / c) := by rw [integral_gaussian]

end DrumShape
