-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Endpoint

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- This uniform estimate is the continuity argument in Section 12,
to be obtained from the weighted beta kernels. -/
def OrderControl (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝 a,
    ∀ U : Set (Euc d), IsFiniteVolOpen U → |excess σ U - excess a U| ≤ ε * loss U 1

def LargeCubes (d : ℕ) : Prop :=
  ∀ family σ, 0 ≤ σ → 1 ≤ bestRatio d family σ

variable {family : Family} {a : ℝ}

/-- Strict coercivity at a positive order leaves room to lower the order. -/
theorem lower_order (hl : LargeCubes d) (hu : OrderControl d)
    (ha : 0 < a) {c : ℝ} (hc : 0 < c)
    (hco : ∀ U : Set (Euc d), Admissible family U → c * loss U 1 ≤ excess a U) :
    ∃ b : ℝ, 0 ≤ b ∧ b < a ∧ bestRatio d family b = 1 := by
  have ht := hu a ha c hc
  have hb : ∀ᶠ b in 𝓝[<] a, 0 < b ∧ b < a :=
    Ioo_mem_nhdsLT ha
  obtain ⟨b,⟨h0,h1⟩,h⟩ := (hb.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨b,h0.le,h1,ratio_eq_one h0.le (hl _ _ h0.le) ?_⟩
  intro U hU
  linarith only [(abs_le.mp (h U hU.1)).1,hco U hU]

theorem critical_mem (hd : 2 ≤ d) (hm : MeansBelow d) (hl : LargeCubes d)
    (hu : OrderControl d) (hAL : LiftIdentity d) (family : Family) :
    0 ≤ critical d family ∧ critical d family < 19/20 ∧
    (∀ σ : ℝ, 0 ≤ σ → (bestRatio d family σ = 1 ↔ critical d family ≤ σ)) := by
  let A := {σ : ℝ | 0 ≤ σ ∧ bestRatio d family σ = 1}
  have hb : BddBelow A := ⟨0,fun _ h => h.1⟩
  obtain ⟨hc,hx⟩ := coercive_below hd (γ := 19/20) ⟨le_rfl,by norm_num⟩ hm
  obtain ⟨b,hb0,hb1,hbe⟩ := lower_order (family := family) hl hu
    (by norm_num : (0:ℝ) < 19/20) hc (fun U h => hx U h.1.1 h.1.2.2.ne)
  have hne : A.Nonempty := ⟨b,hb0,hbe⟩
  have ha : 0 ≤ critical d family := le_csInf hne fun _ h => h.1
  have hi : critical d family ≤ b := csInf_le hb ⟨hb0,hbe⟩
  have hat : ∀ σ, critical d family < σ → bestRatio d family σ = 1 := by
    intro σ hσ
    obtain ⟨a,ha',hlt⟩ := exists_lt_of_csInf_lt hne hσ
    exact sharp_upward (by omega) ha'.1 hlt hAL (hl _ _ (ha.trans hσ.le)) ha'.2
  refine ⟨ha,hi.trans_lt hb1,?_⟩
  intro σ hσ
  constructor
  · exact fun h => csInf_le hb ⟨hσ,h⟩
  · intro h
    rcases h.eq_or_lt with he | hlt
    · subst σ
      exact sharp_closed (by omega) ha (hl _ _ ha) hat
    exact hat σ hlt

theorem zero_gap (hd : 2 ≤ d) (hl : LargeCubes d)
    (hu : OrderControl d) (ha : 0 < critical d family)
    (hc : bestRatio d family (critical d family) = 1) :
    sInf {x : ℝ | ∃ U : Set (Euc d), Admissible family U ∧
      x = excess (critical d family) U / loss U 1} = 0 := by
  let A := {x : ℝ | ∃ U : Set (Euc d), Admissible family U ∧
      x = excess (critical d family) U / loss U 1}
  have hne : A.Nonempty := ⟨_,ball d,family_nonempty d family,rfl⟩
  have hn : ∀ x ∈ A, 0 ≤ x := by
    rintro _ ⟨U,hU,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (sharp_one (by omega) ha.le hc hU))
      (loss_nonneg _ zero_le_one)
  have hb : BddBelow A := ⟨0,hn⟩
  apply le_antisymm _ (le_csInf hne hn)
  by_contra! hp
  have hco (U : Set (Euc d)) (hU : Admissible family U) :
      sInf A * loss U 1 ≤ excess (critical d family) U := by
    have hpos := loss_pos_of_poincare hU.1 (core_poincare (by omega) hU.1) one_pos
    exact (le_div_iff₀ hpos).mp (csInf_le hb ⟨_,hU,rfl⟩)
  obtain ⟨b,h0,h1,he⟩ := lower_order hl hu ha hp hco
  exact h1.not_ge (csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨h0,he⟩)

theorem sharp_threshold (hd : 2 ≤ d) (hm : MeansBelow d) (hl : LargeCubes d)
    (hu : OrderControl d) (hAL : LiftIdentity d) (family : Family) :
    SharpThreshold d family := by
  obtain ⟨ha,hb,h⟩ := critical_mem hd hm hl hu hAL family
  exact ⟨ha,hb,h,fun hp => zero_gap hd hl hu hp ((h _ ha).mpr le_rfl)⟩

/-- Theorem 12.1, using the same recovery and profile construction as
Section 11 at every positive order admitting a coercive lower bound. -/
theorem critical_of_compactness (hd : 2 ≤ d) (hm : MeansBelow d) (hm' : MeansAbove d)
    (hl : LargeCubes d) (hu : OrderControl d) (hAL : LiftIdentity d)
    (hP : 0 < ballArea d) (hFL : ∀ γ, 0 < γ → BallAsymptotic d γ)
    (hcomp : CompactnessStep d)
    (happ : ∀ γ c, 0 < γ → 0 < c →
      (∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ excess γ U) →
      ∃ b, Approximants d γ c b) :
    CriticalConclusion d := by
  refine ⟨sharp_threshold hd hm hl hu hAL,?_⟩
  intro γ hγ
  obtain ⟨ha,_,h⟩ := critical_mem hd hm hl hu hAL .unrestricted
  have hp := ha.trans_lt hγ
  have hco : CoerciveAt d γ := by
    rcases lt_or_ge γ 1 with hg | hg
    · exact coercive_lift hd hm ha hγ hg hAL fun _ hU _ ht =>
        sharp_all (by omega) ha ((h _ ha).mpr le_rfl) hU ht
    exact coercive_above hd hg hm'
  obtain ⟨c,hc,hX⟩ := hco
  obtain ⟨b,hb⟩ := happ γ c hp hc hX
  exact shape_pair hp hc hX hP (normalized_unit (by omega)) (hFL _ hp) hcomp b hb

end DrumShape
