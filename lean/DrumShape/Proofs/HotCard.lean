-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Blocks

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace BallSpectrum
variable (S : BallSpectrum d)
theorem small_indices_card {J : Finset ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hJ : ∀ i ∈ J, dirichletEig0 (ball d) i ≤ 2*L) :
    ((J.image (dirichletEig0 (ball d))).card:ℝ) ≤ 8*L ∧
    ((J.filter (fun i => S.right (i+1) = i+1)).card:ℝ) ≤ 8*L := by
  let B := Real.sqrt (2*L)
  let box := Finset.range (⌊B⌋₊+1)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB2 : B^2 = 2*L := Real.sq_sqrt (by linarith)
  have hcard : ((box ×ˢ box).card : ℝ) ≤ 8*L := by
    rw [Finset.card_product, ← sq]
    simp only [box, Finset.card_range, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (B+1)^2 := by
        gcongr
        exact Nat.floor_le hB
      _ ≤ 8*L := by
        nlinarith only [sq_nonneg (B-1), hB2, hL]
  have hshift (i : ℕ) :
      dirichletEig (ball d) (i+1) = dirichletEig0 (ball d) i := by
    rw [dirichletEig, Nat.add_sub_cancel]
  have hbox (k : ℕ) (hk : (k:ℝ)^2 ≤ 2*L) : k ∈ box :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (Real.le_sqrt_of_sq_le hk)))
  have hmem (i : ℕ) (hi : i ∈ J) :
      (S.degree (i+1), S.radial (i+1)) ∈ box ×ˢ box := by
    have hb : dirichletEig (ball d) (i+1) ≤ 2*L := by
      rw [hshift]
      exact hJ i hi
    obtain ⟨ha,hr⟩ := S.indices (i+1) (by omega)
    exact Finset.mem_product.mpr ⟨hbox _ (ha.trans hb), hbox _ (hr.trans hb)⟩
  have cover {α : Type} [DecidableEq α] {s : Finset α} (f : ℕ × ℕ → α)
      (hs : s ⊆ (box ×ˢ box).image f) : (s.card : ℝ) ≤ 8*L := by
    have hc : s.card ≤ (box ×ˢ box).card :=
      (Finset.card_le_card hs).trans Finset.card_image_le
    exact le_trans (Nat.cast_le.mpr hc) hcard
  constructor
  · refine cover (fun p => dirichletEig0 (ball d) (S.start p.1 p.2)) ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨_, hmem i hi, ?_⟩
    have hn : 1 ≤ i+1 := by omega
    obtain ⟨hl,hr⟩ := S.contains (i+1) hn
    have hm : S.left (i+1) ∈ S.block (i+1) :=
      Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le hl hr⟩
    exact (S.eigen (i+1) hn (S.left (i+1)) hm).trans (hshift i)
  · refine cover (fun p => S.finish p.1 p.2 - 1) ?_
    intro i hi
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_image.mpr ⟨_, hmem i hi, ?_⟩
    change S.right (i+1) - 1 = i
    rw [hr, Nat.add_sub_cancel]
end BallSpectrum

end DrumShape
