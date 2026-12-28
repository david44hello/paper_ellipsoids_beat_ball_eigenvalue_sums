-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.NormalPair

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem controlled_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v b : ℝ → X} {a : ℝ} (hv : AnalyticAt ℝ v 0)
    (hb : DifferentiableAt ℝ b 0) (h0 : v 0 = 0) (h1 : deriv v 0 = -a • b 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ (W : X →L[ℝ] ℝ) (M : ℝ),
      ‖W‖ ≤ M → W (v t) ≤ -a * (t * W (b t)) + D*t^2*M := by
  have h : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun t => v t + (a*t) • b t) (fun t : ℝ => t^2) := by
    have hv' := analytic_linear hv h0
    have hb' := ((Asymptotics.isBigO_refl (fun t : ℝ => t) (𝓝 0)).const_mul_left a).smul
      hb.isBigO_sub
    simp only [sub_zero,smul_eq_mul,← sq] at hb'
    refine (hv'.add hb').congr_left fun t => ?_
    rw [h1]
    module
  obtain ⟨D,hD,hO⟩ := Asymptotics.IsBigO.exists_pos h
  refine ⟨D,hD,?_⟩
  filter_upwards [hO.bound] with t ht
  intro W M hM
  change ‖v t + (a*t) • b t‖ ≤ D * ‖t^2‖ at ht
  rw [Real.norm_of_nonneg (sq_nonneg t)] at ht
  have hw : ‖W (v t + (a*t) • b t)‖ ≤ D*t^2*M := by
    calc
      _ ≤ ‖W‖ * ‖v t + (a*t) • b t‖ := W.le_opNorm _
      _ = ‖v t + (a*t) • b t‖ * ‖W‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul ht hM (norm_nonneg _) (mul_nonneg hD.le (sq_nonneg t))
  rw [map_add,map_smul,smul_eq_mul,Real.norm_eq_abs] at hw
  linarith only [(le_abs_self _).trans hw]

end DrumShape
