-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.SignedHeat
public import DrumShape.Proofs.Escape

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Rescaling and observing from the moving origin y. -/
def viewAt (R : ℝ) (y x : Euc d) := R⁻¹ • x - y

namespace HeatSum

variable (J : HeatSum)

def renormalized (R : ℝ) (U : Set (Euc d)) (x : Euc d) :=
  R ^ (1 - (d:ℝ)) * J.j U x

def posPart (R : ℝ) (U : Set (Euc d)) (x : Euc d) := max (J.renormalized R U x) 0

def negPart (R : ℝ) (U : Set (Euc d)) (x : Euc d) := max (-J.renormalized R U x) 0

theorem part_difference (R : ℝ) (U : Set (Euc d)) (x : Euc d) :
    J.posPart R U x - J.negPart R U x = J.renormalized R U x := by
  unfold posPart negPart
  rcases le_total 0 (J.renormalized R U x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

variable {U : Set (Euc d)} {R : ℝ}

theorem parts_integrable (ho : IsOpen U) (hv : volume U ≠ ⊤) (R : ℝ) :
    Integrable (J.posPart R U) ∧ Integrable (J.negPart R U) := by
  have hi : Integrable (J.renormalized R U) := (J.integrable_j ho hv).const_mul _
  exact ⟨hi.sup (integrable_zero _ _ _),hi.neg.sup (integrable_zero _ _ _)⟩

theorem parts_bound (ho : IsOpen U) (hv : volume U ≠ ⊤) (hR : 0 < R) :
    (∫ x, J.posPart R U x) ≤ R^(1-(d:ℝ)) * (∫ x, J.ell U x) ∧
    (∫ x, J.negPart R U x) ≤ R^(1-(d:ℝ)) * (∫ x, J.ell U x) := by
  have hp := Real.rpow_nonneg hR.le (1-(d:ℝ))
  have hi := (J.absolute.integrable_j ho hv).const_mul (R ^ (1-(d:ℝ)))
  have hh (x : Euc d) : |J.renormalized R U x| ≤ R^(1-(d:ℝ)) * J.ell U x := by
    rw [renormalized,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (J.abs_le_ell U x) hp
  obtain ⟨hf,hg⟩ := J.parts_integrable ho hv R
  rw [← integral_const_mul]
  refine ⟨integral_mono hf hi fun x => ?_,integral_mono hg hi fun x => ?_⟩
  · exact max_le ((le_abs_self _).trans (hh x)) (mul_nonneg hp (J.ell_nonneg U x))
  · exact max_le ((neg_le_abs _).trans (hh x)) (mul_nonneg hp (J.ell_nonneg U x))

def PairLimit (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) (y : ℕ → Euc d)
    (P N : Measure (Euc d)) : Prop :=
  Observations (fun i => viewAt (R i) (y i)) (fun i => J.posPart (R i) (U i)) P ∧
  Observations (fun i => viewAt (R i) (y i)) (fun i => J.negPart (R i) (U i)) N

theorem subsequence (hV : VagueSelection d) (R : ℕ → ℝ) (U : ℕ → Set (Euc d))
    (y : ℕ → Euc d) (hR : Tendsto R atTop atTop)
    (hU : ∀ i, IsOpen (U i) ∧ volume (U i) ≠ ⊤)
    (hbound : ∃ M : ℝ, ∀ᶠ i in atTop, R i^(1-(d:ℝ)) * (∫ x, J.ell (U i) x) ≤ M) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ P N : Measure (Euc d),
      J.PairLimit (R ∘ n) (U ∘ n) (y ∘ n) P N := by
  refine hV (fun i => viewAt (R i) (y i)) (fun i => J.posPart (R i) (U i))
    (fun i => J.negPart (R i) (U i)) (fun i => by unfold viewAt;fun_prop) ?_ ?_
  · intro i
    have hi := J.parts_integrable (hU i).1 (hU i).2 (R i)
    exact ⟨hi.1,hi.2,fun _ => le_max_right _ _,fun _ => le_max_right _ _⟩
  obtain ⟨M,hm⟩ := hbound
  refine ⟨M,?_⟩
  filter_upwards [hm,hR.eventually (eventually_gt_atTop 0)] with i hi hr
  have he := J.parts_bound (hU i).1 (hU i).2 hr
  exact ⟨he.1.trans hi,he.2.trans hi⟩

end HeatSum
end DrumShape
