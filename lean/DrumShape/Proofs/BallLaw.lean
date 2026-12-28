-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.OrderTwo

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

theorem normal_radius_pos (d : ℕ) : 0 < unitBallVol d ^ (-(1:ℝ)/d) :=
  Real.rpow_pos_of_pos (unitBall_example d).vol_pos _

theorem area_value (h : SphereArea d) {r : ℝ} (hr : 0 < r) :
    (perimeter (Metric.ball (0:Euc d) r)).toReal = (d:ℝ) * unitBallVol d * r^(d-1) := by
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  rw [h r hr, ENNReal.toReal_ofReal (by positivity)]

theorem ballArea_pos (hd : 1 ≤ d) (h : SphereArea d) : 0 < ballArea d := by
  have hd' : 0 < d := hd
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hr := normal_radius_pos d
  unfold ballArea normalizedBall
  rw [area_value h hr]
  positivity

theorem radius_normalization (hU : IsFiniteVolOpen U) :
    unitScale U * volRadius U = unitBallVol d ^ (-(1:ℝ)/d) := by
  have hv := hU.vol_pos
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  unfold unitScale volRadius
  rw [Real.div_rpow hv.le hp.le,neg_div,Real.rpow_neg hv.le,Real.rpow_neg hp.le]
  have h1 := Real.rpow_pos_of_pos hv (1/(d:ℝ))
  have h2 := Real.rpow_pos_of_pos hp (1/(d:ℝ))
  field_simp

theorem area_scaling (hd : 1 ≤ d) (h : SphereArea d) : AreaScaling d := by
  intro V hV
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hv := hV.vol_pos
  have hs : 0 < volRadius V := Real.rpow_pos_of_pos (div_pos hv hp) _
  have he : unitScale V ^ (d-1) * vol V ^ (1-1/(d:ℝ)) = 1 := by
    have hd' : 0 < (d:ℝ) := by positivity
    unfold unitScale
    rw [← Real.rpow_mul_natCast hv.le,← Real.rpow_add hv,Nat.cast_sub hd,Nat.cast_one,
      show -(1:ℝ)/d * ((d:ℝ)-1) + (1-1/(d:ℝ)) = 0 by field_simp; ring,
      Real.rpow_zero]
  unfold equalVolBall ballArea normalizedBall
  rw [area_value h hs, area_value h (normal_radius_pos d), ← radius_normalization hV, mul_pow]
  calc
    _ = ((d:ℝ) * unitBallVol d * volRadius V ^ (d-1)) *
        (unitScale V ^ (d-1) * vol V ^ (1-1/(d:ℝ))) := by rw [he,mul_one]
    _ = _ := by ring

theorem ball_normalization (hU : IsFiniteVolOpen U) :
    dilateSet (unitScale U) (equalVolBall U) = normalizedBall d := by
  have hp := unitScale_pos hU
  ext x
  change (unitScale U)⁻¹ • x ∈ Metric.ball (0:Euc d) (volRadius U) ↔
    x ∈ Metric.ball (0:Euc d) (unitBallVol d ^ (-(1:ℝ)/d))
  rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp,radius_normalization hU]

theorem ball_count_bound (hA : AreaScaling d) (h : UnitBallCounting d) : BallCountBound d := by
  intro η hη
  filter_upwards [h η hη,eventually_gt_atTop 0] with y hy hp V hv
  rw [← ball_normalization hv,dirichletCount_dilateSet (unitScale_pos hv),
    mul_comm (unitScale V ^ 2),← predict_scale hp hv] at hy
  rw [mul_assoc (1+η),shift_mul hA hv hp]
  exact hy

end DrumShape
