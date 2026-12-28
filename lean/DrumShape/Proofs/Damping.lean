-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.OrderControl
public import DrumShape.Proofs.Density
public import DrumShape.Proofs.Heat

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem bounded_power_exp (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x^a * Real.exp (-x) ≤ C := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  have hc : Continuous (fun x : ℝ => x^a * Real.exp (-x)) :=
    (continuous_id.rpow_const fun _ => Or.inr ha.le).mul (Real.continuous_exp.comp continuous_id.neg)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).bddAbove_image hc.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro x hx
  rcases le_total x B with hle | hge
  · exact (hC (Set.mem_image_of_mem _ (show x ∈ Icc (0:ℝ) B from ⟨hx,hle⟩))).trans (le_max_right _ _)
  · have ht := hB x hge
    simp only [neg_mul,one_mul] at ht
    exact ht.le.trans (le_max_left _ _)

/-- Uniform bound on the entire half-line after exponential damping.
The loss controls the count near zero. At infinity the same estimate
costs a polynomial factor, absorbed by the exponential. -/
theorem damped_count (hd : 2 ≤ d) (hc : SignedCount d) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : Set (Euc d), IsFiniteVolOpen U →
      ∀ t ∈ Ioi (0:ℝ), |Real.exp (-t) * energyDeficit U 0 t| ≤ K * loss U 1 := by
  obtain ⟨K,hK,h⟩ := uniform_count hd hc
  have hd' : 0 < (d:ℝ) := by positivity
  obtain ⟨C,hC,hpow⟩ := bounded_power_exp ((d:ℝ)/2) (by positivity)
  let L := weylConst 0 d
  have hL : 0 < L := weylConst_pos le_rfl _
  let M := 616 * L * C * max 1 ((d:ℝ)/12)
  refine ⟨max K M,hK.trans_le (le_max_left _ _),?_⟩
  intro U hU t ht
  have ht0 : 0 < t := ht
  have hD := loss_nonneg U zero_le_one
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  rcases lt_or_ge t 1 with hlt | hge
  · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans
      ((h U hU t ⟨ht0,hlt⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))
  have ht1 : (d:ℝ)/(12*t) ≤ (d:ℝ)/12 := by
    apply div_le_div_of_nonneg_left hd'.le (by norm_num)
    linarith
  have hloc := (loss_mono U (by positivity) ht1).trans
    (loss_upper U (by positivity : (0:ℝ)<d/12))
  have hdef : energyDeficit U 0 t = L * t ^ ((d:ℝ)/2) * deficit U 0 t := by
    have hn : L * t ^ ((d:ℝ)/2) ≠ 0 := by positivity
    unfold energyDeficit deficit
    simp only [add_zero]
    rw [mul_sub,mul_div_cancel₀ _ hn]
    unfold L
    ring
  rw [hdef,abs_mul,abs_of_pos (show 0 < L*t^((d:ℝ)/2) by positivity)]
  have hs := (hc U hU t ht0).trans (mul_le_mul_of_nonneg_left hloc (by norm_num : (0:ℝ) ≤ 616))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)
  unfold M
  calc
    _ = L * (t ^ ((d:ℝ)/2) * Real.exp (-t)) * |deficit U 0 t| := by ring
    _ ≤ L * C * (616 * (max 1 ((d:ℝ)/12) * loss U 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hpow t ht0.le) hL.le) hs (abs_nonneg _)
        (mul_pos hL hC).le
    _ = _ := by ring

end DrumShape
