-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Bridge
public import DrumShape.Proofs.TraceIdentity

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U : Set (Euc d)} {t : ℝ}

theorem measurable_density (ho : IsOpen U) (ht : 0 < t) : Measurable (density U t) :=
  (measurable_const.indicator ho.measurableSet).sub
    (measurable_const.mul (HeatDomain.measurable_diag ho ht))

theorem density_int (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Integrable (density U t) := by
  have h := (integrable_indicator_iff ho.measurableSet).mpr (density_integrable ho hv ht)
  rwa [show U.indicator (density U t) = density U t from funext fun x => by
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    exact (indicator_of_notMem hx _).trans (density_off hx _).symm] at h

theorem density_total (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    (∫ x, density U t x) = traceLoss U t := by
  rw [← density_integral hd ho hv ht]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => density_off hx _).symm

theorem means_trace_all (hm : MeansTrace d) (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (ht : 0 < t) : traceLoss U t ≤ 7 * (max 1 (t/6) * loss U 1) := by
  by_cases he : U = ∅
  · have hz : traceLoss U t = 0 := by simp [he,traceLoss,vol,heatTrace]
    rw [hz]
    exact mul_nonneg (by norm_num) (mul_nonneg (le_max_of_le_left zero_le_one)
      (loss_nonneg _ zero_le_one))
  have hu : IsFiniteVolOpen U :=
    ⟨ho,ho.measure_pos volume (Set.ne_empty_iff_nonempty.mp he),hv.lt_top⟩
  exact (hm _ hu t ht).trans (mul_le_mul_of_nonneg_left (loss_upper U (by positivity)) (by norm_num))

namespace HeatSum

variable (J : HeatSum)

def absolute : HeatSum := ⟨J.indices, fun a => |J.coeff a|, J.positive⟩

def j (O : Set (Euc d)) (x : Euc d) := ∑ a ∈ J.indices, J.coeff a * density O (a+1) x

def ell (O : Set (Euc d)) := J.absolute.j O

def size : ℝ := ∑ a ∈ J.indices, |J.coeff a|

def lossFactor : ℝ := ∑ a ∈ J.indices, |J.coeff a| * (7 * max 1 ((a+1)/6))

theorem time_pos {a : ℝ} (ha : a ∈ J.indices) : 0 < a+1 := J.positive a ha

theorem j_off {x : Euc d} (hx : x ∉ U) : J.j U x = 0 := by simp [j,density_off hx]

theorem ell_nonneg (O : Set (Euc d)) (x : Euc d) : 0 ≤ J.ell O x :=
  Finset.sum_nonneg fun _ ha =>
    mul_nonneg (abs_nonneg _) (density_range (J.time_pos ha) _ _).1

theorem abs_le_ell (O : Set (Euc d)) (x : Euc d) : |J.j O x| ≤ J.ell O x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  simp only [absolute,abs_mul,abs_of_nonneg (density_range (J.time_pos ha) O x).1,le_refl]

theorem ell_le_size (O : Set (Euc d)) (x : Euc d) : J.ell O x ≤ J.size :=
  Finset.sum_le_sum fun _ ha => mul_le_of_le_one_right (abs_nonneg _)
    (density_range (J.time_pos ha) _ _).2

theorem measurable_j (ho : IsOpen U) : Measurable (J.j U) :=
  Finset.measurable_fun_sum _ fun _ ha => measurable_const.mul
    (measurable_density ho (J.time_pos ha))

theorem integrable_j_on (ho : IsOpen U) {B : Set (Euc d)} (hv : volume B ≠ ⊤) :
    IntegrableOn (J.j U) B := by
  refine (integrableOn_const (C := J.size) hv).mono'
    (J.measurable_j ho).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (J.abs_le_ell U x).trans (J.ell_le_size U x)

theorem integrable_j (ho : IsOpen U) (hv : volume U ≠ ⊤) : Integrable (J.j U) :=
  integrable_finsetSum _ fun _ ha => (density_int ho hv (J.time_pos ha)).const_mul _

theorem total (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤) :
    (∫ x, J.j U x) = J.value U := by
  unfold j value
  rw [integral_finsetSum _ fun _ ha => (density_int ho hv (J.time_pos ha)).const_mul _]
  exact Finset.sum_congr rfl fun a ha => by
    rw [integral_const_mul,density_total hd ho hv (J.time_pos ha)]

theorem variation (hd : 1 ≤ d) (hm : MeansTrace d) (ho : IsOpen U) (hv : volume U ≠ ⊤) :
    (∫ x, |J.j U x|) ≤ (∫ x, J.ell U x) ∧
    (∫ x, J.ell U x) ≤ J.lossFactor * loss U 1 := by
  refine ⟨integral_mono (J.integrable_j ho hv).abs (J.absolute.integrable_j ho hv)
    (J.abs_le_ell U),?_⟩
  rw [ell,J.absolute.total hd ho hv]
  unfold value absolute lossFactor
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (means_trace_all hm ho hv (J.time_pos ha)) (abs_nonneg _)

end HeatSum
end DrumShape
