-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Polar

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

theorem initial_length (h : RadialLength) :
    Tendsto (fun t => perimeter (disk t)) (𝓝 0) (𝓝 (ENNReal.ofReal (2*π))) := by
  let speed (t θ : ℝ) := sqrt (radius t θ ^ 2 + deriv (radius t) θ ^ 2)
  let L (t : ℝ) := ∫ θ in (0:ℝ)..(2*π), speed t θ
  have hc : Continuous L := by
    unfold L
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => speed p.1 p.2)
    simp only [speed, radius_first]
    unfold radius
    fun_prop (disch := intros; positivity)
  have hzero : L 0 = 2*π := by
    simp only [L, speed, radius_first]
    simp [radius, intervalIntegral.integral_const, smul_eq_mul]
  have hlim := ENNReal.tendsto_ofReal (hc.tendsto 0)
  rw [hzero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hd : ContDiff ℝ 1 (radius t) := by
    unfold radius
    apply ContDiff.div_const
    fun_prop
  exact (h _ hd (radius_positive ht) (radius_period t)).symm

end DrumShape
