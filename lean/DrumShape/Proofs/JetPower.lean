-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskVariation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics
theorem rpow_second {f : ℝ → ℝ} {s c E γ : ℝ} (hs : s < E)
    (hf : (fun t => f t - s - c*t^2) =O[𝓝 0] (fun t : ℝ => t^3)) :
    (fun t => (E-f t)^γ - (E-s)^γ - (-γ*(E-s)^(γ-1)*c)*t^2)
      =O[𝓝 0] (fun t : ℝ => t^3) := by
  let a := E - s
  let D := fun x : ℝ => γ * x ^ (γ - 1)
  let g := fun x : ℝ => x ^ γ - D a * x
  have ha : 0 < a := sub_pos.mpr hs
  have hD : (fun x => D x - D a) =O[𝓝 a] (fun x => x - a) :=
    ((Real.hasDerivAt_rpow_const (x := a) (p := γ - 1)
      (Or.inl ha.ne')).const_mul γ).hasFDerivAt.isBigO_sub
  have hg : (fun x => g x - g a) =O[𝓝 a] (fun x => (x - a)^2) := by
    obtain ⟨C, hC, hO⟩ := hD.exists_pos
    have hpos : ∀ᶠ x in 𝓝 a, 0 < x := lt_mem_nhds ha
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hpos.and hO.bound)
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds a hr] with y hy
    have hlocal (z : ℝ) (hz : z ∈ Metric.closedBall a (dist y a)) :
        0 < z ∧ ‖D z - D a‖ ≤ C * ‖z - a‖ :=
      hball ((Metric.mem_closedBall.mp hz).trans_lt (Metric.mem_ball.mp hy))
    have hder (z : ℝ) (hz : z ∈ Metric.closedBall a (dist y a)) :
        HasDerivAt g (D z - D a) z := by
      have hlin : HasDerivAt (fun x : ℝ => D a * x) (D a) z := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (D a)
      exact (Real.hasDerivAt_rpow_const (x := z) (p := γ)
        (Or.inl (hlocal z hz).1.ne')).sub hlin
    have hbound (z : ℝ) (hz : z ∈ Metric.closedBall a (dist y a)) :
        ‖D z - D a‖ ≤ C * ‖y - a‖ := by
      refine (hlocal z hz).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    rw [norm_pow, sq, ← mul_assoc]
    exact (convex_closedBall a (dist y a)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hder z hz).hasDerivWithinAt) hbound
      (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl)
  have h32 : (fun t : ℝ => t^3) =O[𝓝 0] (fun t : ℝ => t^2) :=
    (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self 2)).isBigO
  have hΔ : (fun t => E - f t - a) =O[𝓝 0] (fun t : ℝ => t^2) := by
    have h2 := (isBigO_refl (fun t : ℝ => t^2) (𝓝 0)).const_mul_left (-c)
    refine (h2.sub (hf.trans h32)).congr_left fun t => ?_
    dsimp only [a]
    ring
  have hlim : Tendsto (fun t => E - f t) (𝓝 0) (𝓝 a) := by
    refine tendsto_sub_nhds_zero_iff.mp (hΔ.trans_tendsto ?_)
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have h43 : (fun t : ℝ => (t^2)^2) =O[𝓝 0] (fun t : ℝ => t^3) := by
    simp only [← pow_mul]
    exact (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self 3)).isBigO
  have hcomp : (fun t => g (E - f t) - g a) =O[𝓝 0] (fun t : ℝ => t^3) :=
    (hg.comp_tendsto hlim).trans ((hΔ.pow 2).trans h43)
  refine (hcomp.sub (hf.const_mul_left (D a))).congr_left fun t => ?_
  dsimp only [g, D, a]
  ring

end DrumShape
