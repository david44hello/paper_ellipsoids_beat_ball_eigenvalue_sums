-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Profiles

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Unit-volume variables, with R = sqrt E. -/
def energyCost (Y : Set (Euc d) → ℝ) (E : ℝ) (U : Set (Euc d)) :=
  (Real.sqrt E) ^ (1 - (d:ℝ)) * Y (dilateSet (Real.sqrt E) U)

def normOpt (d : ℕ) (γ E : ℝ) := (mainTerm d γ E - optimum d γ E) / E ^ surfacePower d γ

theorem dilated_unit {U : Set (Euc d)} (hU : UnitDomain U) {r : ℝ} (hr : 0 < r) :
    IsOpen (dilateSet r U) ∧ volume (dilateSet r U) = ENNReal.ofReal (r^d) := by
  have ht : Continuous (fun x : Euc d => r⁻¹ • x) := by fun_prop
  refine ⟨hU.1.preimage ht,?_⟩
  have h := Measure.addHaar_preimage_smul (volume : Measure (Euc d)) (inv_ne_zero hr.ne') U
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr d),
    hU.2, mul_one] at h
  exact h

theorem relative_cost {X Y : Set (Euc d) → ℝ} {q E : ℝ} (h : Relative X Y q)
    (hE : 0 < E) {U : Set (Euc d)} (hU : UnitDomain U) :
    (1-q)*energyCost X E U ≤ energyCost Y E U ∧
    energyCost Y E U ≤ (1+q)*energyCost X E U := by
  obtain ⟨ho,hv⟩ := dilated_unit hU (Real.sqrt_pos.mpr hE)
  have hY := h _ ho (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have hp := Real.rpow_nonneg (Real.sqrt_nonneg E) (1-(d:ℝ))
  unfold energyCost
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hY.1 hp]
  · linarith only [mul_le_mul_of_nonneg_left hY.2 hp]

theorem norm_cost {U : Set (Euc d)} {γ E : ℝ} (hγ : 0 < γ) (hE : 0 < E)
    (hU : UnitDomain U) :
    energyCost (excess γ) E U = (mainTerm d γ E - riesz U γ E) / E ^ surfacePower d γ := by
  have hs := scaling_excess hE hγ U
  rw [show vol U = 1 by simp [vol,hU.2], mul_one] at hs
  unfold energyCost mainTerm
  rw [hs, mul_div_right_comm, Real.sqrt_eq_rpow, ← Real.rpow_mul hE.le,
    ← Real.rpow_sub hE]
  unfold surfacePower
  congr 2
  ring

/-- Two consequences for a signed heat sum, derived from the recovery
sequence and compactness respectively. -/
def CostBounds (Y : Set (Euc d) → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop,
    (∀ U, UnitDomain U → b * ballArea d - ε ≤ energyCost Y E U) ∧
    ∃ U, UnitDomain U ∧ energyCost Y E U ≤ b * ballArea d + ε

theorem transfer_bounds {γ q b : ℝ} (hγ : 0 < γ) (hq : q ∈ Ioo (0:ℝ) 1)
    {Y : Set (Euc d) → ℝ} (hrel : Relative (excess γ) Y q) (hY : CostBounds Y b)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ E in atTop,
      b * ballArea d - ε ≤ (1+q) * normOpt d γ E ∧
      (1-q) * normOpt d γ E ≤ b * ballArea d + ε := by
  filter_upwards [hY ε he,eventually_gt_atTop 0] with E hbd hE
  obtain ⟨hl,V,hV,hu⟩ := hbd
  have hp : 0 < E ^ surfacePower d γ := Real.rpow_pos_of_pos hE _
  have hqp : 0 < 1+q := by linarith [hq.1]
  have hqm : 0 < 1-q := by linarith [hq.2]
  let D := {x : ℝ | ∃ U : Set (Euc d), IsOpen U ∧ volume U = 1 ∧ x = riesz U γ E}
  have hm : riesz V γ E ∈ D := ⟨V,hV.1,hV.2,rfl⟩
  have hb : ∀ x ∈ D, x ≤ mainTerm d γ E - (b * ballArea d - ε) / (1+q) * E ^ surfacePower d γ := by
    rintro x ⟨U,ho,hv,rfl⟩
    have hd := (hl U ⟨ho,hv⟩).trans (relative_cost hrel hE ⟨ho,hv⟩).2
    rw [norm_cost hγ hE ⟨ho,hv⟩,mul_comm (1+q),← div_le_iff₀ hqp,le_div_iff₀ hp] at hd
    linarith only [hd]
  have hs : BddAbove D := ⟨_,hb⟩
  constructor
  · unfold normOpt
    rw [mul_comm (1+q), ← div_le_iff₀ hqp,le_div_iff₀ hp]
    have h := csSup_le (show D.Nonempty from ⟨_,hm⟩) hb
    change _ ≤ mainTerm d γ E - sSup D
    linarith only [h]
  · have h := (relative_cost hrel hE hV).1.trans hu
    rw [norm_cost hγ hE hV] at h
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub_left (le_csSup hs hm) _) hp.le) hqm.le) h

end DrumShape
