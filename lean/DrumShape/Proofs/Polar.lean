-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

theorem normalizer_pos (t : ℝ) : 0 < 1 + t^2/2 := by positivity

theorem radius_positive {t : ℝ} (ht : |t| < 1) (θ : ℝ) : 0 < radius t θ := by
  have h : |t * cos (3*θ)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)).trans_lt ht
  exact div_pos (by linarith [(abs_lt.mp h).1]) (sqrt_pos.mpr (normalizer_pos t))

theorem radius_period (t : ℝ) : Function.Periodic (radius t) (2*π) := by
  intro θ
  unfold radius
  rw [show 3 * (θ + 2*π) = 3*θ+2*π+2*π+2*π by ring]
  simp only [cos_add_two_pi]

def primitive (t θ : ℝ) : ℝ :=
  θ + (2*t/3 * sin (3*θ) + t^2/12 * sin (6*θ))/(1+t^2/2)

theorem primitive_deriv (t θ : ℝ) : HasDerivAt (primitive t) (radius t θ ^ 2) θ := by
  have h3 := ((hasDerivAt_id' θ).const_mul (3:ℝ)).sin
  have h6 := ((hasDerivAt_id' θ).const_mul (6:ℝ)).sin
  have h := (hasDerivAt_id' θ).add
    (((h3.const_mul (2*t/3)).add (h6.const_mul (t^2/12))).div_const (1+t^2/2))
  apply h.congr_deriv
  unfold radius
  simp only [mul_one,div_pow,Real.sq_sqrt (normalizer_pos t).le]
  rw [show 6*θ = 2*(3*θ) by ring, Real.cos_two_mul]
  have hp := normalizer_pos t
  field_simp
  <;> ring

theorem disk_area (h : PolarFormula) (t : ℝ) (ht : |t| < 1) :
    volume (disk t) = ENNReal.ofReal π := by
  have hc : Continuous (radius t) := by unfold radius; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2*π) (fun θ _ => primitive_deriv t θ)
    ((hc.pow 2).intervalIntegrable _ _)
  have hp : primitive t (2*π) = 2*π := by
    unfold primitive
    rw [show 3 * (2*π) = (6:ℕ)*π by push_cast; ring,
      show 6 * (2*π) = (12:ℕ)*π by push_cast; ring]
    rw [Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
    simp
  refine (h _ hc (radius_positive ht) (radius_period t)).trans ?_
  rw [hi,hp,show primitive t 0 = 0 by simp [primitive]]
  congr 1
  ring

theorem radius_first (t : ℝ) :
    deriv (radius t) = fun θ => (-3*t*sin (3*θ)) / sqrt (1+t^2/2) := by
  ext θ
  have h := ((((hasDerivAt_id' θ).const_mul (3:ℝ)).cos.const_mul t).const_add 1).div_const
    (sqrt (1+t^2/2))
  exact h.deriv.trans (by ring)

theorem radius_second (t θ : ℝ) :
    deriv (deriv (radius t)) θ = (-9*t*cos (3*θ)) / sqrt (1+t^2/2) := by
  rw [radius_first]
  have h := (((hasDerivAt_id' θ).const_mul (3:ℝ)).sin.const_mul (-3*t)).div_const
    (sqrt (1+t^2/2))
  exact h.deriv.trans (by ring)

theorem disk_curvature : ∀ᶠ t in 𝓝 0, AnalyticStrictlyCurved t := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < (1:ℝ)/20 by norm_num)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  intro θ
  have hr := radius_positive (ht.trans (by norm_num)) θ
  refine ⟨?_,hr,?_⟩
  · unfold radius
    exact (analyticAt_const.add (analyticAt_const.mul
      (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)))).div_const
  have hs : |t*cos (3*θ)| < 1/20 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)).trans_lt ht
  have hl : deriv (deriv (radius t)) θ < radius t θ := by
    rw [radius_second]
    exact (div_lt_div_iff_of_pos_right (sqrt_pos.mpr (normalizer_pos t))).mpr
      (by linarith [(abs_lt.mp hs).1])
  nlinarith only [mul_lt_mul_of_pos_left hl hr, sq_nonneg (deriv (radius t) θ)]

end DrumShape
