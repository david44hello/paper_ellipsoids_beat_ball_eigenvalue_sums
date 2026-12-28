-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Threshold
public import DrumShape.Proofs.PowerWeight
public import DrumShape.Proofs.UniformCount

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem excess_mix (hAL : LiftIdentity d) {U : Set (Euc d)} (hu : IsFiniteVolOpen U)
    {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t => weight p t * energyDeficit U 0 t) (Ioo 0 1) ∧
    excess p U = mix (energyDeficit U 0) p := by
  obtain ⟨hi,he⟩ := hAL U hu 0 p (by norm_num) hp
  have hf : betaFactor 0 p = p := by
    unfold betaFactor
    have hg := Real.Gamma_pos_of_pos hp
    rw [add_zero,Real.Gamma_one,one_mul,sub_zero,add_comm (1:ℝ) p, Real.Gamma_add_one hp.ne',
      mul_div_cancel_right₀ _ hg.ne']
  rw [hf] at he
  simpa only [weight,kernelWeight,sub_zero,mix] using And.intro hi he

/-- Uniformity in positive order. A direct bound on the difference
of two normalized power kernels avoids differentiating the spectral sum. -/
theorem order_control (hd : 2 ≤ d) (hAL : LiftIdentity d) (hs : SignedCount d) :
    OrderControl d := by
  obtain ⟨K,hK,hb⟩ := uniform_count hd hs
  intro p hp ε hε
  have hδ : 0 < p*ε/(2*K) := by positivity
  filter_upwards [Metric.ball_mem_nhds p hδ,lt_mem_nhds hp] with q hq hq0 U hu
  have hq' : 0 < q := hq0
  rw [Metric.mem_ball,Real.dist_eq,lt_div_iff₀ (by positivity : 0 < 2*K)] at hq
  obtain ⟨hi,he⟩ := excess_mix hAL hu hp
  obtain ⟨hj,hf⟩ := excess_mix hAL hu hq'
  rw [he,hf]
  apply le_of_mul_le_mul_left _ hp
  refine (mix_lipschitz hp hq' (hb U hu) hi hj).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hq.le (loss_nonneg U zero_le_one)]

end DrumShape
