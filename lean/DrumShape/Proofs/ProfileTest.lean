-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Tent
public import DrumShape.Proofs.Vague
public import DrumShape.Proofs.DensityComparison

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {P N p : Measure (Euc d)} {b r : ℝ}

theorem test_lower [IsFiniteMeasure P] [IsFiniteMeasure N] [IsFiniteMeasure p]
    (hb : 0 < b) (hr : 0 < r) (hle : referenceMass N p b ≤ P) :
    b * p.real (Metric.ball 0 r) ≤
      (∫ x, ballTent r x ∂P) - (∫ x, ballTent r x ∂N) := by
  obtain ⟨hc,hs,hbds,he⟩ := ballTent_props (d := d) hr
  have hi (μ : Measure (Euc d)) [IsFiniteMeasure μ] : Integrable (ballTent r) μ :=
    hc.integrable_of_hasCompactSupport hs
  have hp : p.real (Metric.ball 0 r) ≤ ∫ x, ballTent r x ∂p := by
    have h := setIntegral_le_integral (s := Metric.ball 0 r) (hi p)
      (Eventually.of_forall fun x => (hbds x).1)
    refine le_trans (le_of_eq ?_) h
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet he,setIntegral_const,
      smul_eq_mul,mul_one]
  have hlim := integral_mono_measure hle (f := ballTent r)
    (Eventually.of_forall fun x => (hbds x).1) (hi P)
  rw [referenceMass,integral_add_measure (hi N) (hi (b.toNNReal • p)),
    integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hb.le] at hlim
  linarith only [hlim,mul_le_mul_of_nonneg_left hp hb.le]

namespace HeatSum
variable (J : HeatSum)

theorem window_as_test {U : Set (Euc d)} (ho : IsOpen U) (hv : volume U ≠ ⊤)
    {R : ℝ} (hR : 0 < R) (y : Euc d) (hr : 0 < r) :
    J.window R U y r =
      (∫ x, ballTent r (viewAt R y x) * J.posPart R U x) -
      (∫ x, ballTent r (viewAt R y x) * J.negPart R U x) := by
  obtain ⟨hc,_,hbds,_⟩ := ballTent_props (d := d) hr
  have him (g : Euc d → ℝ) (h : Integrable g) :
      Integrable (fun x => ballTent r (viewAt R y x) * g x) := by
    have hZ : Continuous (viewAt R y) := by unfold viewAt;fun_prop
    refine h.bdd_mul (hc.comp hZ).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hbds _).1]
    exact (hbds _).2
  obtain ⟨hp,hn⟩ := J.parts_integrable ho hv R
  rw [window,ball_average _ _ (J.integrable_j ho hv),← integral_const_mul,
    ← integral_sub (him _ hp) (him _ hn)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hdist : dist x (R • y) = ‖viewAt R y x‖ * R := by
    have hvec : x-R • y = R • viewAt R y x := by
      rw [viewAt,smul_sub,smul_inv_smul₀ hR.ne']
    rw [dist_eq_norm,hvec,norm_smul,Real.norm_of_nonneg hR.le,mul_comm]
  have hmax : max (2*r*R - max (r*R) (dist x (R • y))) 0 =
      max (2*r - max r ‖viewAt R y x‖) 0 * R := by
    rw [hdist,max_mul_of_nonneg _ _ hR.le,zero_mul,sub_mul,max_mul_of_nonneg _ _ hR.le]
  dsimp only
  rw [← mul_sub,J.part_difference,hmax]
  unfold ballTent renormalized
  field_simp

theorem window_limit {R : ℕ → ℝ} {U : ℕ → Set (Euc d)} {y : ℕ → Euc d}
    (hR : Tendsto R atTop atTop) (hU : ∀ n, IsOpen (U n) ∧ volume (U n) ≠ ⊤)
    (h : J.PairLimit R U y P N) (hr : 0 < r) :
    Tendsto (fun n => J.window (R n) (U n) (y n) r) atTop
      (𝓝 ((∫ x, ballTent r x ∂P) - (∫ x, ballTent r x ∂N))) := by
  obtain ⟨hc,hs,_⟩ := ballTent_props (d := d) hr
  apply ((h.1.test _ hc hs).sub (h.2.test _ hc hs)).congr'
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn
  exact (J.window_as_test (hU n).1 (hU n).2 hn _ hr).symm

end HeatSum
end DrumShape
