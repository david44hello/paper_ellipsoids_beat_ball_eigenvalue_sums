-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Spread

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- The local contribution and the complementary contribution are
expressed in units of the semiclassical term on the full set. -/
def localized (family : Family) (σ R : ℝ) (U : Set (Euc d)) (x v M : ℝ) : Prop :=
  ∃ inner outer : ℝ, riesz U σ 1 / (weylConst σ d * R^d) ≤ inner + outer ∧
    inner ≤ v + M * shrinking R ∧
    outer ≤ bestRatio d family σ * (1-x) + M * shrinking R

def LocalizationStep (d : ℕ) (σ a : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d → ∀ z : Euc d,
    (Admissible .unrestricted U → localized .unrestricted σ R U
      (vol (scaled R U ∩ cubeAt z a)) (vol (cubeAt z a)) M) ∧
    (Admissible .stacks U → ∃ x, vol (scaled R U ∩ Metric.ball z a) ≤ x ∧
      localized .stacks σ R U x x M)

def RatioLaw (d : ℕ) (σ : ℝ) : Prop :=
  ∀ family, 1 ≤ bestRatio d family σ ∧
    (σ < critical d family → 1 < bestRatio d family σ)

theorem ratio_law {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ∀ family, 1 ≤ bestRatio d family σ) : RatioLaw d σ := by
  intro family
  refine ⟨h family,fun hl => lt_of_le_of_ne (h family) ?_⟩
  intro he
  apply hl.not_ge
  exact csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨hσ,he.symm⟩

def LocalBounds (d : ℕ) (σ a K : ℝ) : Prop :=
  ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d → ∀ z : Euc d,
    (Admissible .unrestricted U → bestRatio d .unrestricted σ *
      vol (scaled R U ∩ cubeAt z a) ≤ vol (cubeAt z a) + err .unrestricted σ R U +
        K * R ^ (-(2:ℝ)/3)) ∧
    (Admissible .stacks U → (bestRatio d .stacks σ - 1) *
      vol (scaled R U ∩ Metric.ball z a) ≤ err .stacks σ R U + K * R ^ (-(2:ℝ)/3))

theorem local_bounds {σ a : ℝ} (hr : RatioLaw d σ) (h : LocalizationStep d σ a) :
    ∃ K : ℝ, 0 < K ∧ LocalBounds d σ a K := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨2*M,by positivity,?_⟩
  intro R hR U hU z
  obtain ⟨hu,hs⟩ := h R hR U hU z
  constructor
  · intro ha
    obtain ⟨I,O,h1,h2,h3⟩ := hu ha
    unfold err
    unfold shrinking at h2 h3
    linarith only [h1,h2,h3]
  · intro ha
    obtain ⟨x,hx,I,O,h1,h2,h3⟩ := hs ha
    refine le_trans (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (hr .stacks).1)) ?_
    unfold err
    unfold shrinking at h2 h3
    linarith only [h1,h2,h3]

theorem spread_from_bounds (hd : 2 ≤ d) {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a)
    (hC : ∀ family, 1 ≤ bestRatio d family σ)
    (hDiff : CubeDifferentiation d)
    (hloc : ∀ b : ℝ, 0 < b → LocalizationStep d σ b) : SpreadConclusion d σ a := by
  have hr := ratio_law hσ hC
  obtain ⟨K,hK,hb⟩ := local_bounds hr (hloc a ha)
  refine ⟨⟨K,hK,hb⟩,?_,?_⟩
  · intro hsub R U hs y g hg
    have hgt := (hr .unrestricted).2 hsub
    have hp := zero_lt_one.trans hgt
    refine ⟨inv_lt_one_of_one_lt₀ hgt,hDiff g hg.1 _ ?_⟩
    intro r hR z
    obtain ⟨k,_,hbs⟩ := local_bounds hr (hloc r hR)
    rw [inv_mul_eq_div, le_div_iff₀ hp,mul_comm]
    exact unrestricted_cube_limit k (fun R hR U hU z => (hbs R hR U hU z).1) hs y hg z
  · intro hsub R U hs
    exact stacks_vanish ((hr .stacks).2 hsub) K (fun R hR U hU z => (hb R hR U hU z).2) hs

end DrumShape
