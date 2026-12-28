-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

/-- Each block has a pair of small indices, and only ranks near an endpoint count. -/
theorem count_near {s : Finset ℕ} {B w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (lo hi : ℕ → ℕ → ℕ)
    (h : ∀ n ∈ s, ∃ i j : ℕ, (i : ℝ) ≤ B ∧ (j : ℝ) ≤ B ∧
      lo i j ≤ n ∧ n ≤ hi i j ∧
      min ((n : ℝ) - lo i j) ((hi i j : ℝ) - n) ≤ w) :
    (s.card : ℝ) ≤ (B + 1)^2 * (2 * (w+1)) := by
  let box := Finset.range (⌊B⌋₊+1)
  let offsets := Finset.range (⌊w⌋₊+1)
  let cover : ℕ × ℕ → Finset ℕ := fun p =>
    offsets.image (fun k => lo p.1 p.2 + k) ∪ offsets.image (fun k => hi p.1 p.2 - k)
  have sub : s ⊆ (box ×ˢ box).biUnion cover := by
    intro n hn
    obtain ⟨i,j,hI,hJ,hlo,hhi,hm⟩ := h n hn
    refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hI))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hJ))
    apply Finset.mem_union.mpr
    rcases min_le_iff.mp hm with hm | hm
    · left
      refine Finset.mem_image.mpr ⟨n - lo i j, ?_, Nat.add_sub_of_le hlo⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (by rwa [Nat.cast_sub hlo])))
    · right
      refine Finset.mem_image.mpr ⟨hi i j - n, ?_, Nat.sub_sub_self hhi⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (by rwa [Nat.cast_sub hhi])))
  have card : s.card ≤ (⌊B⌋₊ + 1)^2 * (2 * (⌊w⌋₊ + 1)) := by
    refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _p ∈ box ×ˢ box, (offsets.card + offsets.card) := by
        apply Finset.sum_le_sum
        intro p _
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ = _ := by simp [box, offsets, Finset.card_product, sq, two_mul]
  refine le_trans (Nat.cast_le.mpr card) ?_
  push_cast
  gcongr <;> first | exact Nat.floor_le hB | exact Nat.floor_le hw

end DrumShape
