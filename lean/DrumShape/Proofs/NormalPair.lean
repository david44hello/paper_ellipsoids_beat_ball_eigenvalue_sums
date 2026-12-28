-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.JetDeriv

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem analytic_linear {v : ℝ → X} (hv : AnalyticAt ℝ v 0) (h0 : v 0 = 0) :
    (fun t => v t - t • deriv v 0) =O[𝓝 0] (fun t : ℝ => t^2) := by
  obtain ⟨p,hp⟩ := hv
  have ht := hp.isBigO_sub_partialSum_pow 2
  have he (t : ℝ) : p.partialSum 2 t = t • deriv v 0 := by
    simp [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,hp.hasDerivAt.deriv]
    exact (hp.coeff_zero (fun _ => 1)).trans h0
  simp only [he,zero_add,← norm_pow] at ht
  exact ht.of_norm_right

theorem speed_compare {v b : ℝ → X} (hv : AnalyticAt ℝ v 0)
    (hb : DifferentiableAt ℝ b 0) (h0 : v 0 = 0) (h1 : deriv v 0 = (-8:ℝ) • b 0) :
    (fun t => v t + (8*t) • b t) =O[𝓝 0] (fun t : ℝ => t^2) := by
  have hv' := analytic_linear hv h0
  have hb' := ((isBigO_refl (fun t : ℝ => t) (𝓝 0)).const_mul_left 8).smul hb.isBigO_sub
  simp only [sub_zero,smul_eq_mul,← sq] at hb'
  refine (hv'.add hb').congr_left fun t => ?_
  rw [h1]
  module

theorem pairing_order {A : ℝ → X →L[ℝ] ℝ} {v : ℝ → X}
    (hA : DifferentiableAt ℝ A 0) (h0 : A 0 = 0)
    (hv : v =O[𝓝 0] (fun t : ℝ => t^2)) :
    (fun t => A t (v t)) =O[𝓝 0] (fun t : ℝ => t^3) := by
  have hA' : A =O[𝓝 0] (fun t : ℝ => t) := by simpa [h0] using hA.isBigO_sub
  have hh := hA'.norm_left.mul hv.norm_left
  have h : (fun t => A t (v t)) =O[𝓝 0] (fun t => ‖A t‖ * ‖v t‖) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [one_mul,Real.norm_of_nonneg (show 0 ≤ ‖A t‖*‖v t‖ by positivity)]
    exact (A t).le_opNorm _
  exact (h.trans hh).congr_right fun t => by ring

theorem normal_pair {F : ℝ → ℝ} {A W : ℝ → X →L[ℝ] ℝ} {v b : ℝ → X} {s c : ℝ}
    (hF : AnalyticAt ℝ F 0)
    (hf : (fun t => F t - s - c*t^2) =O[𝓝 0] (fun t : ℝ => t^3))
    (hv : AnalyticAt ℝ v 0) (hb : DifferentiableAt ℝ b 0)
    (h0 : v 0 = 0) (h1 : deriv v 0 = (-8:ℝ) • b 0)
    (hA : DifferentiableAt ℝ A 0) (hW : DifferentiableAt ℝ W 0)
    (hstat : ∃ k : ℝ, W 0 = k • A 0)
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), A t (b t) = 0 ∧ A t (v t) = 0 ∧ W t (b t) = deriv F t) :
    (fun t => -(W t (v t)) - 16*c*t^2) =O[𝓝 0] (fun t : ℝ => t^3) := by
  obtain ⟨k,hk⟩ := hstat
  have hD : DifferentiableAt ℝ (fun t => W t - k • A t) 0 :=
    hW.sub (hA.const_smul k)
  have hp' := pairing_order hD (sub_eq_zero.mpr hk) (speed_compare hv hb h0 h1)
  have he := ((isBigO_refl (fun t : ℝ => t) (𝓝 0)).const_mul_left 8).mul
    (analytic_second hF hf)
  have he' := he.congr_right (g₂ := fun t : ℝ => t^3) (fun t => by ring)
  refine (he'.sub hp').congr' ?_ EventuallyEq.rfl
  filter_upwards [hp] with t ht
  have ha (x : X) : (W t - k • A t) x = W t x - k * A t x := rfl
  simp only [ha,map_add,map_smul,smul_eq_mul,ht.1,ht.2.1,ht.2.2]
  ring

end DrumShape
