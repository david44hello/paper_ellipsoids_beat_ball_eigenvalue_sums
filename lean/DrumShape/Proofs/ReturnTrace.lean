-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.InsertTrace
public import DrumShape.Proofs.BackAxis
public import DrumShape.Proofs.ReverseScalar
public import DrumShape.Proofs.HeatBand

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real
variable {t E : ℝ}

def axisSpeed (d : ℕ) (k : Fin d) := 2*logAxis d 1 k

theorem logAxis_linear (u : ℝ) (k : Fin d) :
    2 * logAxis d u k = axisSpeed d k * u := by
  unfold axisSpeed logAxis
  split <;> ring

theorem axis_bound (hd : 3 ≤ d) (k : Fin d) : |axisSpeed d k| ≤ 2 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold axisSpeed logAxis
  split
  · norm_num
  · have : 0 < (d:ℝ)-1 := by linarith
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by linarith)).mpr (by linarith))

theorem zero_ellipsoid (d : ℕ) : ellipsoid d 0 = ball d := by
  change diagonalDomain (logAxis d 0) = _
  have he : ⇑(axes (logAxis d 0)) = id := by
    funext x
    ext k
    simp [axes_apply,logAxis]
  rw [axes_domain,he,preimage_id]

def response (d : ℕ) (E t : ℝ) := riesz (ellipsoid d t) 1 E

variable [NeZero d]

theorem reverse_trace (hd : 3 ≤ d) (hS : SmoothEigenfunctions d) (hF : FormSpectrum d)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hreg : DifferentiableAt ℝ (response d E) t) :
    response d E t - riesz (ball d) 1 E -
      8*t^2*((dirichletCount (ellipsoid d t) E:ℝ)*E - response d E t) ≤
      t * deriv (response d E) t := by
  obtain ⟨U,he⟩ := pull_eigenfunctions hS (logAxis d t) (logAxis_det hd t)
  let N := dirichletCount (ellipsoid d t) E
  let P (i : ℕ) (k : Fin d) := ∫ x in ball d, (pd k (U.fn i) x)^2
  let p (k : Fin d) := ∑ i ∈ Finset.range N, P i k
  let M (u : ℝ) (i : ℕ) := ∑ k, exp (2*logAxis d u k) * P i k
  have hp (k) : 0 ≤ p k :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hsum (u : ℝ) :
      (N:ℝ)*E - ∑ k, exp (axisSpeed d k * u) * p k =
        ∑ i ∈ Finset.range N, (E - M u i) := by
    unfold M p
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      logAxis_linear,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hu : ∀ u, (N:ℝ)*E - ∑ k, exp (axisSpeed d k * u) * p k ≤ response d E u := by
    intro u
    rw [hsum]
    obtain ⟨B⟩ := U.form_expansion hF _ (logAxis_det hd u)
    exact transported_trace hd u E B _
  have heq : response d E t = (N:ℝ)*E - ∑ k, exp (axisSpeed d k * t) * p k := by
    rw [hsum,response,first_trace (by omega) (ellipsoid_adm hd t)]
    exact Finset.sum_congr rfl fun i _ => congrArg (E - ·) (he i).symm
  have h := reverse_exponential _ _ (axis_bound hd) hp ht.le ht' hreg heq hu
  rwa [show response d E 0 = riesz (ball d) 1 E by rw [response,zero_ellipsoid]] at h

omit [NeZero d] in
theorem occupied_sum {U : Set (Euc d)} (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) :
    sumEig U (dirichletCount U E) = (dirichletCount U E:ℝ)*E - riesz U 1 E ∧
    0 ≤ riesz U 1 E := by
  constructor
  · rw [first_trace hd hU,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,sub_sub_cancel]; rfl
  · rw [riesz_finite hd hU one_pos]
    exact Finset.sum_nonneg fun _ _ => rpow_nonneg (le_max_right _ _) _

end DrumShape
