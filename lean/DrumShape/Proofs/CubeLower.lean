-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.ModelBounds
public import DrumShape.Proofs.LocalMass
public import DrumShape.Proofs.Singular

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

variable (J : HeatSum) {U O : Set (Euc d)} {a w : ℝ}

/-- Constant full model, obtained by repeating a perforated cube. -/
def FullModel (d : ℕ) : Prop :=
  ∀ w a : ℝ, 1 ≤ w → 10*w < a → ∀ O : Set (Euc d), matchesCell O univ a w →
    -(J.tail d w * gaussianDepthK d J.decay * faceArea d a) ≤ ∫ x in box d a, J.j O x

theorem empty_model (hd : 1 ≤ d)
    (hJ : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → 0 ≤ J.value V)
    (hw : 1 ≤ w) (hO : matchesCell O ∅ a w) : 0 ≤ ∫ x in box d a, J.j O x := by
  have hsub : O ⊆ box d a := by
    intro x hx
    have h : gauge x ≤ a-w := by
      by_contra hn
      have hs : x ∈ O \ {y | gauge y ≤ a-w} := ⟨hx, hn⟩
      rw [hO.2] at hs
      exact hs.1.elim
    change gauge x < a
    linarith
  have hf := measure_ne_top_of_subset hsub (box_finite d a)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => J.j_off (fun hy => hx (hsub hy))), J.total hd hO.1 hf]
  exact hJ _ hO.1 hf

def shellError (U H : Set (Euc d)) (a w : ℝ) :=
  2 * (∫ x in rim d a w, J.ell U x) + vol (rim d a w ∩ symmDiff U H) * J.size

def HalfBound (i : Fin d) (b C c : ℝ) : Prop :=
  ∀ w a : ℝ, 1 ≤ w → 10*w < a → ∀ U : Set (Euc d), IsOpen U →
    (b - C*Real.exp (-c*w^2) - J.joinError d w) * faceArea d a -
      J.edgeFactor d * w * (2*a)^(d-2) - J.shellError U (halfModel i) a w ≤
        ∫ x in box d a, J.j U x

def ConstantBound (d : ℕ) : Prop :=
  ∀ w a : ℝ, 1 ≤ w → 10*w < a → ∀ U H : Set (Euc d), IsOpen U → (H = ∅ ∨ H = univ) →
    -(J.tail d w * gaussianDepthK d J.decay + J.joinError d w) * faceArea d a -
      J.shellError U H a w ≤ ∫ x in box d a, J.j U x

theorem half_lower (hd : 2 ≤ d) (hb : BridgeLaw d) {i : Fin d} {C c : ℝ}
    (hf : J.surface i C c ∈ lowerBounds (J.trialCosts i C c)) :
    J.HalfBound i (J.surface i C c) C c := by
  intro w a hw ha U ho
  have hm : matchesCell (joinSet U (halfModel i) a w) (halfModel i) a w :=
    ⟨joinSet_open ho (halfModel_open i) _ _, joinSet_outside (by linarith)⟩
  have h1 := trial_lower hf hw ha hm
  have h2 := J.half_join hd hb ho i hw ha
  unfold shellError
  linarith only [h1,h2]

theorem const_lower (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hJ : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → 0 ≤ J.value V)
    (hf : J.FullModel d) : J.ConstantBound d := by
  intro w a hw ha U H ho hh
  have hop : IsOpen H := by rcases hh with rfl|rfl <;> simp
  have hm : matchesCell (joinSet U H a w) H a w :=
    ⟨joinSet_open ho hop _ _,joinSet_outside (by linarith)⟩
  have h1 : -(J.tail d w * gaussianDepthK d J.decay * faceArea d a) ≤
      ∫ x in box d a, J.j (joinSet U H a w) x := by
    rcases hh with rfl|rfl
    · have hpos : 0 < a := by linarith
      exact (neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (J.tail_pos _ _).le (gaussianDepthK_pos hd J.decay_pos).le)
        (by unfold faceArea; positivity))).trans (J.empty_model (by omega) hJ hw hm)
    exact hf _ _ hw ha _ hm
  have h2 := J.const_join hd hb ho hh hw ha
  unfold shellError
  linarith only [h1,h2]

end HeatSum

/-- The geometric step inserts one trial cell
along the boundary of a large near-spherical polytope. -/
def InsertionStep (d : ℕ) : Prop :=
  ∀ J : HeatSum, ∀ α : ℝ, 0 < α →
    (∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → α * loss U 1 ≤ J.value U) →
    ∃ (i : Fin d) (C c : ℝ), 0 < C ∧ 0 < c ∧ J.Repetition i C c

end DrumShape
