-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.CellLimit
public import DrumShape.Proofs.TraceIdentity
public import DrumShape.Proofs.Perforate
public import DrumShape.Proofs.LimitCubes
public import DrumShape.Proofs.Recovery

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Surface estimates for a fixed coercive signed heat sum.
The coefficient must work for both the lower and recovery estimates. -/
def CellEstimates (d : ℕ) : Prop :=
  ∀ J : HeatSum, ∀ a : ℝ, 0 < a →
    (∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → a * loss U 1 ≤ J.value U) →
    ∃ (b : ℝ) (i : Fin d) (C c : ℝ), 0 < C ∧ 0 < c ∧
      IsGLB (J.trialCosts i C c) b ∧ 0 < b ∧ ProfileLower (d := d) J.value b ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop, ∃ U : Set (Euc d), UnitDomain U ∧
        energyCost J.value E U ≤ b * ballArea d + ε

theorem cell_estimates (hd : 2 ≤ d) (hAL : LiftIdentity d) (hs : SignedCount d)
    (hS : SphereArea d) (hm : MeansUpperOne d) (hex : ProfileExtraction d)
    {D : ℝ} (hD : 0 < D) (hi : QuantitativeIso d D) (h2 : ShapesTwoLower d)
    (hB : BridgeLaw d) (hT : MeansTrace d) (hdiff : MeasureDifferentiation d)
    (hV : VagueSelection d) (hP : PerimeterStructure d) (hpoly : PolytopeArea d) :
    CellEstimates d := by
  intro J a ha hJ
  obtain ⟨i,C,c,hC,hc,hr⟩ := insertion_step hd hS hpoly hD hi hB J a ha hJ
  have hpos : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → 0 ≤ J.value U :=
    fun U ho hv => (mul_nonneg ha.le (loss_nonneg _ zero_le_one)).trans (hJ U ho hv)
  have hup := excess_control hd hAL hs (by norm_num : (0:ℝ) < 2)
  have hlow := uniform_positive_cost hd hS hm hex hD hi h2 ha hJ hup
  obtain ⟨hb,hf,hrec⟩ := HeatSum.surface_bounds (ballArea_pos (by omega) hS) hr hlow
  have hloc := HeatSum.local_estimate hd hB hdiff hV hP ha hJ
    (fun _ ho hv => (J.variation (by omega) hT ho hv).2) hb hC hc
    (J.half_lower hd hB hf) (J.const_lower hd hB hpos (J.full_model hd hB hpos))
  refine ⟨_,i,C,c,hC,hc,isGLB_csInf (J.trial_nonempty i C c) ⟨_,hf⟩,hb,HeatSum.separated_lower hd hB hpos hb hloc ?_,hrec⟩
  obtain ⟨K,hK,hK'⟩ := hup
  exact ⟨_, mul_pos (div_pos ha hK) (div_pos (weylConst_pos (by norm_num) _) (by norm_num)),
    profile_lower_of_two h2 ha hK hJ hK'⟩

def CellWitness (d : ℕ) (γ a q b : ℝ) : Prop :=
  ∃ (J : HeatSum) (i : Fin d) (C c : ℝ), 0 < C ∧ 0 < c ∧
    (∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
        |J.value U - excess γ U| ≤ q*a*loss U 1) ∧ IsGLB (J.trialCosts i C c) b

theorem with_cell_witness (hd : 2 ≤ d) (hAL : LiftIdentity d) (hs : SignedCount d)
    (hcell : CellEstimates d) (γ c : ℝ) (hγ : 0 < γ) (hc : 0 < c)
    (hX : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ excess γ U) :
    ∃ b, Approximants d γ c b ∧ ∀ q ∈ Ioo (0:ℝ) 1, CellWitness d γ c q (b q) := by
  classical
  have hget (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : ∃ b : ℝ, CellWitness d γ c q b ∧ 0 < b ∧
      ∃ Y : Set (Euc d) → ℝ, (∀ U, IsOpen U → volume U ≠ ⊤ →
        |Y U - excess γ U| ≤ q*c*loss U 1) ∧ ProfileLower Y b ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop, ∃ U, UnitDomain U ∧
        energyCost Y E U ≤ b * ballArea d + ε := by
    obtain ⟨J,hJ⟩ := lemma_8_1 hd hAL hs hγ (mul_pos hq.1 hc)
    have hy := relative_from_loss hq.1.le hX hJ
    have hp := sub_pos.mpr hq.2
    have hco (U : Set (Euc d)) (ho : IsOpen U) (hv : volume U ≠ ⊤) :
        (1-q)*c * loss U 1 ≤ J.value U := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hX U ho hv) hp.le).trans (hy U ho hv).1
    obtain ⟨b,i,C,c',hC,hc',hglb,hb,hl,hr⟩ := hcell J _ (mul_pos hp hc) hco
    exact ⟨b,⟨J,i,C,c',hC,hc',hJ,hglb⟩,hb,J.value,hJ,hl,hr⟩
  refine ⟨fun q => if hq : q ∈ Ioo (0:ℝ) 1 then (hget q hq).choose else 0,?_,?_⟩
  · intro q hq
    simp only [dite_eq_left hq]
    exact (hget q hq).choose_spec.2
  · intro q hq
    simp only [dite_eq_left hq]
    exact (hget q hq).choose_spec.1

theorem approximants_of_cells (hd : 2 ≤ d) (hAL : LiftIdentity d) (hs : SignedCount d)
    (hcell : CellEstimates d) (γ c : ℝ) (hγ : 0 < γ) (hc : 0 < c)
    (hX : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ excess γ U) :
    ∃ b, Approximants d γ c b := by
  obtain ⟨b,hb,_⟩ := with_cell_witness hd hAL hs hcell γ c hγ hc hX
  exact ⟨b,hb⟩

end DrumShape
