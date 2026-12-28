-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskVariation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics
theorem analytic_second {f : ℝ → ℝ} {s c : ℝ} (ha : AnalyticAt ℝ f 0)
    (hf : (fun t => f t - s - c*t^2) =O[𝓝 0] (fun t : ℝ => t^3)) :
    (fun t => deriv f t - 2*c*t) =O[𝓝 0] (fun t : ℝ => t^2) := by
  have htaylor (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) :
      (fun t => g t - (g 0 + deriv g 0 * t + 1/2 * deriv (deriv g) 0 * t^2))
        =o[𝓝 0] (fun t : ℝ => t^2) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
    have hC : ContDiffOn ℝ (2 : ℕ) g (Metric.ball 0 r) :=
      fun t ht => (hball t ht).contDiffAt.contDiffWithinAt
    have hT := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr)
      (n := 2) hC
    rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds _ hr)] at hT
    have hp (t : ℝ) : taylorWithinEval g 2 (Metric.ball 0 r) 0 t =
        g 0 + deriv g 0 * t + 1/2 * deriv (deriv g) 0 * t^2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval,
        iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr),
        iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul]
      norm_num [Nat.factorial]
      ring
    simpa only [hp, sub_zero] using hT
  have hsquare (a : ℝ) :
      (fun t : ℝ => a*t^2) =O[𝓝 0] (fun t : ℝ => t^2) :=
    isBigO_const_mul_self a _ _
  have hf₂ : (fun t => f t - s - c*t^2) =o[𝓝 0] (fun t : ℝ => t^2) :=
    hf.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self 2))
  have hs : f 0 = s := by
    simpa [Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] using
      (hf₂.bound one_pos).self_of_nhds
  have hd : deriv f 0 = 0 := by
    have h : (fun t => f t - s) =O[𝓝 0] (fun t : ℝ => t^2) := by
      refine (hf₂.isBigO.add (hsquare c)).congr_left fun t => ?_
      ring
    have h' : HasDerivAt f 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simpa only [zero_add, hs, smul_zero, sub_zero, pow_one, id_eq] using
        h.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self 1))
    exact h'.deriv
  have hq : (fun t : ℝ => (1/2 * deriv (deriv f) 0 - c) * t^2)
      =o[𝓝 0] (fun t : ℝ => t^2) := by
    refine (hf₂.sub (htaylor f ha)).congr_left fun t => ?_
    rw [hs, hd]
    ring
  have hdd : deriv (deriv f) 0 = 2*c := by
    have hlim : Tendsto (fun _ : ℝ => 1/2 * deriv (deriv f) 0 - c)
        (𝓝[≠] 0) (𝓝 0) := by
      refine (hq.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      exact mul_div_cancel_right₀ _ (pow_ne_zero 2 ht)
    have hc : 1/2 * deriv (deriv f) 0 - c = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    linarith only [hc]
  refine ((htaylor (deriv f) ha.deriv).isBigO.add
    (hsquare (1/2 * deriv (deriv (deriv f)) 0))).congr_left fun t => ?_
  rw [hd, hdd]
  ring

end DrumShape
