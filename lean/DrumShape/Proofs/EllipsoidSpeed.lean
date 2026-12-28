-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.ReturnTrace
public import DrumShape.Proofs.VelocityControl

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

theorem form_bound (W : WallSpeed d →L[ℝ] ℝ) (χ : WallSpeed d)
    (hχ : ∀ θ, 1/2 ≤ χ θ) (hw : ∀ f : WallSpeed d, (∀ θ, 0 ≤ f θ) → 0 ≤ W f) :
    ‖W‖ ≤ 2 * W χ := by
  have h0 : 0 ≤ W χ := hw _ (fun θ => by linarith [hχ θ])
  refine W.opNorm_le_bound (by positivity) fun f => ?_
  have h1 : ∀ θ, |f θ| ≤ 2*‖f‖ * χ θ := by
    intro θ
    have hh : |f θ| ≤ ‖f‖ := f.norm_coe_le_norm θ
    linarith [mul_le_mul_of_nonneg_left (hχ θ) (norm_nonneg f)]
  have hp := hw ((2*‖f‖) • χ + f) (fun θ => by
    change 0 ≤ (2*‖f‖)*χ θ + f θ
    linarith [(abs_le.mp (h1 θ)).1])
  have hn := hw ((2*‖f‖) • χ - f) (fun θ => by
    change 0 ≤ (2*‖f‖)*χ θ - f θ
    exact sub_nonneg.mpr (abs_le.mp (h1 θ)).2)
  rw [map_add,map_smul,smul_eq_mul] at hp
  rw [map_sub,map_smul,smul_eq_mul] at hn
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem axial_rate (hd : 3 ≤ d) [NeZero d] (h : AxialVariation d) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ E : ℝ, 0 < E → Regular (ellipsoid d t) E →
      DifferentiableAt ℝ (response d E) t ∧
      ∃ v, FlowRate (ellipsoid d t) 1 E v ∧
      v ≤ -((d:ℝ)+1)*(t*deriv (response d E) t) +
        D*t^2*sumEig (ellipsoid d t) (dirichletCount (ellipsoid d t) E) := by
  obtain ⟨lap,hlap,h⟩ := h
  obtain ⟨v,b,χ,hv,hb,hχ,h0,hb0,hχ0,hv0,hh⟩ := h _ (logAxis_sum hd 1)
  have hlin : deriv v 0 = -((d:ℝ)+1) • b 0 := by
    have he : ⇑(b 0) = quadSpeed (logAxis d 1) := funext hb0
    ext θ
    rw [hv0,he,hlap _ (logAxis_sum hd 1),smul_apply,smul_eq_mul,hb0]
    ring
  obtain ⟨D,hD,hr⟩ := controlled_rate hv hb h0 hlin
  have hU (t : ℝ) : diagonalDomain (t • logAxis d 1) = ellipsoid d t := by
    have he : t • logAxis d 1 = logAxis d t := by
      ext k
      simp only [Pi.smul_apply,smul_eq_mul,logAxis]
      split <;> ring
    rw [he]; rfl
  simp only [hU] at hh
  refine ⟨4*D,by positivity,?_⟩
  have hχ' := hχ (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hh,hr,hχ'] with t h ht hsmall E hE hreg
  obtain ⟨hf,W,hw,hdil,htan,hflow⟩ := h E hE hreg
  have hhalf (θ) : 1/2 ≤ χ t θ := by
    have hdist : ‖χ t - χ 0‖ < 1/2 := by rwa [← dist_eq_norm]
    have hθ := ((χ t - χ 0).norm_coe_le_norm θ).trans_lt hdist
    change ‖χ t θ - χ 0 θ‖ < 1/2 at hθ
    rw [Real.norm_eq_abs,hχ0] at hθ
    linarith [(abs_lt.mp hθ).1]
  refine ⟨hf,W (v t),hflow,?_⟩
  have hbd := ht W _ (form_bound W (χ t) hhalf hw)
  rw [htan,hdil] at hbd
  unfold response
  linarith only [hbd]

end DrumShape
