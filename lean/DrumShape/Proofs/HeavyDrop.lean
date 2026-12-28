-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Energy

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem drop_light {J : Finset ℕ} {x : ℕ → ℝ} {L P b : ℝ}
    (hP : 0 < P) (hb : 0 < b)
    (hsize : ((J.image x).card:ℝ) ≤ 8*L)
    (hbig : b*L*P ≤ J.card) :
    ∃ K ⊆ J, b/2*L*P ≤ K.card ∧
      ∀ i ∈ K, b/16*P ≤ ((K.filter fun j => x j = x i).card:ℝ) := by
  classical
  let F := fun y : ℝ => J.filter fun j => x j = y
  let K := J.filter fun i => b/16*P ≤ ((F (x i)).card:ℝ)
  let light := (J.image x).filter fun y => ((F y).card:ℝ) < b/16*P
  have hK : K ⊆ J := Finset.filter_subset _ _
  refine ⟨K,hK,?_,?_⟩
  · have hcover : J ⊆ K ∪ light.biUnion F := by
      intro i hi
      apply Finset.mem_union.mpr
      rcases le_or_gt (b/16*P) ((F (x i)).card:ℝ) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨x i,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x hi,h⟩,
          Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
    have hcount : J.card ≤ K.card + ∑ y ∈ light, (F y).card :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add le_rfl Finset.card_biUnion_le))
    have hreal := (Nat.cast_le (α := ℝ)).mpr hcount
    rw [Nat.cast_add,Nat.cast_sum] at hreal
    have hlight : (light.card:ℝ) ≤ 8*L := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hsize
      exact Finset.filter_subset _ _
    have hsum : (∑ y ∈ light, ((F y).card:ℝ)) ≤ 8*L*(b/16*P) := by
      calc
        _ ≤ ∑ _y ∈ light, b/16*P := by
          apply Finset.sum_le_sum
          intro y hy
          exact (Finset.mem_filter.mp hy).2.le
        _ = (light.card:ℝ) * (b/16*P) := by
          rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlight (by positivity)
    linarith only [hbig,hreal,hsum]
  · intro i hi
    have hheavy : b/16*P ≤ ((F (x i)).card:ℝ) :=
      (Finset.mem_filter.mp hi).2
    have heq : (K.filter fun j => x j = x i) = F (x i) := by
      apply Finset.ext
      intro j
      constructor
      · intro hj
        obtain ⟨hjK,hji⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hK hjK,hji⟩
      · intro hj
        obtain ⟨hjJ,hji⟩ := Finset.mem_filter.mp hj
        have hjheavy : b/16*P ≤ ((F (x j)).card:ℝ) := by
          rw [hji]
          exact hheavy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjJ,hjheavy⟩,hji⟩
    rw [heq]
    exact hheavy

end DrumShape
