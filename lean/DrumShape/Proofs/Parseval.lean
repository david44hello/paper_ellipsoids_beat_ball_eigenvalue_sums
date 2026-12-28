-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Transport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem expansion_from_basis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) (u : ℕ → H) (hu : Orthonormal ℝ u)
    (e E : ℕ → ℝ)
    (h : ∀ i, HasSum (fun j => (inner ℝ (b j) (u i))^2 * e j) (E i)) :
    Nonempty (ExpansionMatrix e E) := by
  refine ⟨{
    p := fun i j => (inner ℝ (b j) (u i)) ^ 2
    positive := fun i j => sq_nonneg _
    rows := ?_
    columns := ?_
    form := h
  }⟩
  · intro i
    have hui : ‖u i‖ = 1 := hu.norm_eq_one i
    have hii : inner ℝ (u i) (u i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hui]
      norm_num
    simpa [pow_two, real_inner_comm, hii, hui] using
      (b.hasSum_inner_mul_inner (u i) (u i))
  · intro s j
    have hbj : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    simpa [Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq,
      real_inner_comm, hbj, ← pow_two] using
      (hu.sum_inner_products_le (s := s) (b j))

end DrumShape
