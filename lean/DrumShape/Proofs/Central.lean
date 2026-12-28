-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.LocalLift

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {σ b : ℝ}

theorem central_estimate (hd : 2 ≤ d) (hsh : ShiftCount d) (hl : LiftIdentity d)
    (hs : 0 ≤ σ) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ R E : ℝ, 0 < R → 1 ≤ E →
    ∀ (G : Set (Euc d)) (z : Euc d), Admissible .stacks G ∨ G = ∅ →
    G ⊆ cubeAt z (b*R) →
    riesz G σ E ≤ weylConst σ d * E^((d:ℝ)/2+σ) * (vol G + D*R^d/R) := by
  obtain ⟨C,hC,hsh⟩ := hsh
  let A := 2*(2*(b+1))^d
  have hA : 0 < A := by unfold A; positivity
  have hW := weylConst_pos hs d
  refine ⟨C*A/weylConst σ d,by positivity,?_⟩
  intro R E hR hE G z hg hz
  have he := zero_lt_one.trans_le hE
  rcases hg with h|rfl
  · let M := C*E^((d:ℝ)/2)*(A*R^d/R)
    have hc : ∀ t : ℝ, 0 < t → t ≤ E → -M ≤ energyDeficit G 0 t := by
      intro t ht htE
      let B := A*R^d/R * t^(-(1:ℝ)/2)
      have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
      have hf : t^((d:ℝ)/2) * t^(-(1:ℝ)/2) ≤ E^((d:ℝ)/2) := by
        rw [← Real.rpow_add ht]
        exact (Real.rpow_le_rpow ht.le htE (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le hE (by linarith))
      refine le_trans ?_ (hsh G h.1 t ht B (fun q hq hq' =>
        (stack_shift hd h hR hb hz q hq).trans
          (mul_le_mul_of_nonneg_left hq' (by positivity))))
      unfold M B
      linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ C*(A*R^d/R) by positivity)]
    refine (local_lift hl h.1 hs he hc).trans_eq ?_
    unfold M
    rw [Real.rpow_add he]
    field_simp
  · rw [show riesz (∅ : Set (Euc d)) σ E = 0 by simp [riesz,rieszMean,dirichletCount],
      show vol (∅ : Set (Euc d)) = 0 by simp [vol]]
    positivity

end DrumShape
