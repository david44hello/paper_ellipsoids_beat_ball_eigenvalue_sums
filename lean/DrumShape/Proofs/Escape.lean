-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CutAway
public import DrumShape.Proofs.Sweep

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum
variable (J : HeatSum) {U : Set (Euc d)} {k : ℕ}

def escapeFactor (d : ℕ) := J.prefactor d * Real.sqrt (Real.pi / J.decay)

theorem escapeFactor_pos (d : ℕ) : 0 < J.escapeFactor d :=
  mul_pos (J.prefactor_pos d) (Real.sqrt_pos.mpr (div_pos Real.pi_pos J.decay_pos))

theorem interior_bound (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hJ : ∀ O : Set (Euc d), IsOpen O → volume O ≠ ⊤ → 0 ≤ J.value O)
    (ho : IsOpen U) (hv : volume U ≠ ⊤) {g : Euc d → ℝ}
    (hg : ∀ x y, |g x - g y| ≤ dist x y) (t : ℝ) :
    (∫ x in {x | g x ≤ t}, J.j U x) ≤ J.value U +
      J.prefactor d * (∫ x in U, Real.exp (-J.decay*(g x-t)^2)) := by
  have he := J.exterior_bound hd hb hJ ho hv hg t
  have hcont : Continuous g := LipschitzWith.continuous (K := 1)
    (LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using hg x y)
  have hm : MeasurableSet {x | g x ≤ t} :=
    measurableSet_le hcont.measurable measurable_const
  have hout : (∫ x in U ∩ {x | t < g x}, J.j U x) =
      ∫ x in {x | g x ≤ t}ᶜ, J.j U x := by
    rw [show {x | g x ≤ t}ᶜ = {x | t < g x} by ext; simp,inter_comm,
      ← setIntegral_indicator ho.measurableSet]
    refine setIntegral_congr_fun (isOpen_lt continuous_const hcont).measurableSet ?_
    intro x _
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx, J.j_off hx]
  rw [hout] at he
  have htotal := integral_add_compl hm (J.integrable_j ho hv)
  rw [J.total (by omega) ho hv] at htotal
  linarith only [htotal,he]

/-- A common radius for all the centers. Distance to the nearest ball
gives a single Gaussian integral independent of the number of balls. -/
theorem average_inside (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hJ : ∀ O : Set (Euc d), IsOpen O → volume O ≠ ⊤ → 0 ≤ J.value O)
    (ho : IsOpen U) (hv : volume U ≠ ⊤) [Nonempty (Fin k)] (z : Fin k → Euc d)
    {a b : ℝ} (hab : a < b) (hdis : ∀ t : ℝ, t ≤ b → Pairwise (fun j l =>
      Disjoint (Metric.closedBall (z j) t) (Metric.closedBall (z l) t))) :
    (∑ j, ∫ t in Ioc a b, ∫ x in Metric.closedBall (z j) t, J.j U x) ≤
      (b-a) * J.value U + J.escapeFactor d * vol U := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hv
  have hi := J.integrable_j ho hv
  have hm := measurable_nearestDist z
  have hl := integrableOn_nearestDist_sublevel_integral z hi a b
  have hc : IntegrableOn (fun _ => J.value U) (Ioc a b) := integrableOn_const (by simp)
  have hg := (integrableOn_gaussian_average hm hv J.decay_pos a b).const_mul (J.prefactor d)
  have he := setIntegral_mono_on hl (hc.add hg) measurableSet_Ioc
    (fun t _ => J.interior_bound hd hb hJ ho hv (abs_nearestDist_sub_le z) t)
  rw [← integral_nearestDist_sublevel_eq_sum z hi a b hdis]
  apply he.trans
  have hu := integral_gaussian_average_le (μ := volume.restrict U) hm J.decay_pos hab
  rw [measureReal_def, Measure.restrict_apply_univ] at hu
  rw [integral_add' hc hg, setIntegral_const, Real.volume_real_Ioc_of_le hab.le,smul_eq_mul,
    integral_const_mul,escapeFactor,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hu (J.prefactor_pos d).le) _

def window (R : ℝ) (O : Set (Euc d)) (y : Euc d) (r : ℝ) :=
  R ^ (1-(d:ℝ)) / (r*R) *
    (∫ t in Ioc (r*R) (2*r*R), ∫ x in Metric.closedBall (R • y) t, J.j O x)

theorem window_sum (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hJ : ∀ O : Set (Euc d), IsOpen O → volume O ≠ ⊤ → 0 ≤ J.value O)
    (ho : IsOpen U) {R r C : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hv : volume U ≤ ENNReal.ofReal (C*R^d)) [Nonempty (Fin k)] (y : Fin k → Euc d)
    (hdis : ∀ t : ℝ, t ≤ 2*r*R → Pairwise (fun j l =>
      Disjoint (Metric.closedBall (R • y j) t) (Metric.closedBall (R • y l) t))) :
    (∑ j, J.window R U (y j) r) ≤ R^(1-(d:ℝ)) * J.value U + J.escapeFactor d * |C|/r := by
  have hf := hv.trans_lt ENNReal.ofReal_lt_top
  have hvol : vol U ≤ |C| * R^d := by
    have hv' := hv.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_pos hR d).le))
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hv').trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have he := J.average_inside hd hb hJ ho hf.ne (fun j => R • y j)
    (show r*R < 2*r*R by nlinarith) hdis
  rw [show 2*r*R-r*R=r*R by ring] at he
  unfold window
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hvol (J.escapeFactor_pos d).le) _))
      (by positivity : 0 ≤ R^(1-(d:ℝ))/(r*R))).trans_eq
  rw [Real.rpow_sub hR,Real.rpow_one,Real.rpow_natCast]
  field_simp

end HeatSum
end DrumShape
