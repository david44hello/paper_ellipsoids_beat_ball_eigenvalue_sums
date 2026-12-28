-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical

/-- Greedily take the first eligible start, crossing out exactly those
starts it covers. The resulting disjoint intervals still cover all starts. -/
theorem pack_starts (J : Finset ℕ) (w : ℕ) :
    ∃ K : Finset ℕ, K ⊆ J ∧ (∀ i ∈ K, ∀ j ∈ K, i < j → i+w < j) ∧
      J ⊆ K.biUnion (fun i => Finset.Icc i (i+w)) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hn : J.Nonempty
    · let i := J.min' hn
      have hi : i ∈ J := J.min'_mem hn
      let T := J.filter fun k => i+w < k
      have hsub : T ⊂ J := by
        refine ⟨Finset.filter_subset _ _,fun he => ?_⟩
        have := (Finset.mem_filter.mp (he hi)).2
        omega
      obtain ⟨K,hK,hsep,hcover⟩ := ih T hsub
      have hgt (j) (hj : j ∈ K) : i+w < j := (Finset.mem_filter.mp (hK hj)).2
      refine ⟨insert i K,Finset.insert_subset hi (hK.trans hsub.1),?_,?_⟩
      · intro a ha b hb hlt
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
          rcases Finset.mem_insert.mp hb with rfl | hb
        · omega
        · exact hgt _ hb
        · have := hgt _ ha; omega
        · exact hsep a ha b hb hlt
      · rw [Finset.biUnion_insert]
        intro j hj
        apply Finset.mem_union.mpr
        rcases le_or_gt j (i+w) with h | h
        · exact Or.inl (Finset.mem_Icc.mpr ⟨J.min'_le j hj,h⟩)
        · exact Or.inr (hcover (Finset.mem_filter.mpr ⟨hj,h⟩))
    · exact ⟨∅,by simp,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩

theorem blocks_of_starts {J : Finset ℕ} {w : ℕ} {lo hi width total : ℝ}
    {good : ℕ → Prop} (hw : width ≤ (w:ℝ)+1) (hcard : total ≤ J.card)
    (h : ∀ i ∈ J, lo ≤ i ∧ (↑(i+w : ℕ) : ℝ) ≤ hi ∧ ∀ j ∈ Finset.Icc i (i+w), good j) :
    Blocks lo hi width total good := by
  obtain ⟨K,hK,hsep,hcov⟩ := pack_starts J w
  let f := fun i : ℕ => Finset.Icc i (i+w)
  refine ⟨K.image f,?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hl,hu,hg⟩ := h i (hK hi')
    refine ⟨i,i+w,by omega,rfl,hl,hu,?_,hg⟩
    simpa [f,Nat.card_Icc,show i+w+1-i = w+1 by omega] using hw
  · intro A hA B hB hne
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hB
    have hh : i ≠ j := fun he => hne (congrArg f he)
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hki
    obtain ⟨h3,h4⟩ := Finset.mem_Icc.mp hkj
    rcases lt_or_gt_of_ne hh with he | he
    · exact (hsep i hi' j hj' he).not_ge (h3.trans h2)
    · exact (hsep j hj' i hi' he).not_ge (h1.trans h4)
  · refine hcard.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro j hj
    obtain ⟨i,hi',hji⟩ := Finset.mem_biUnion.mp (hcov hj)
    exact Finset.mem_biUnion.mpr ⟨f i, Finset.mem_image_of_mem _ hi',hji⟩

/-- A common ceiling of two left endpoints forces the two normalized
record locations to be within 2/N. The factor four pays for both sides. -/
theorem many_starts {R : Set ℝ} {N : ℝ} (hN : 0 < N) (p : ℝ → ℝ)
    (hp : ∀ x ∈ R, 0 ≤ p x ∧ p x + 1 ≤ N)
    (hs : ∀ x ∈ R, ∀ y ∈ R, x ≤ y → N/2*(y-x) ≤ p y - p x) :
    ∃ J : Finset ℕ, (∀ i ∈ J, ∃ x ∈ R, i = ⌈p x⌉₊) ∧
      N * volume.real R / 4 ≤ J.card := by
  let J := (Finset.range (⌊N⌋₊+1)).filter fun i => ∃ x ∈ R, i = ⌈p x⌉₊
  have hJ (i) (hi : i ∈ J) : ∃ x ∈ R, i = ⌈p x⌉₊ := (Finset.mem_filter.mp hi).2
  have hmem (x) (hx : x ∈ R) : ⌈p x⌉₊ ∈ J := by
    refine Finset.mem_filter.mpr ⟨?_,x,hx,rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((Nat.ceil_lt_add_one (hp x hx).1).le.trans (hp x hx).2)))
  have hdist (x) (hx : x ∈ R) (y) (hy : y ∈ R) (he : ⌈p x⌉₊ = ⌈p y⌉₊) :
      y - x ≤ 2/N := by
    rcases le_total x y with h | h
    · have hc := Nat.le_ceil (p y)
      rw [← he] at hc
      rw [le_div_iff₀ hN]
      linarith [hs x hx y hy h,Nat.ceil_lt_add_one (hp x hx).1]
    · exact (sub_nonpos.mpr h).trans (by positivity)
  let c (i : ℕ) := if hi : i ∈ J then (hJ i hi).choose else 0
  let S (i : ℕ) := Icc (c i - 2/N) (c i + 2/N)
  have hsub : R ⊆ ⋃ i ∈ J, S i := by
    intro x hx
    let i := ⌈p x⌉₊
    have hi : i ∈ J := hmem x hx
    have hh : c i ∈ R ∧ i = ⌈p (c i)⌉₊ := by
      simp only [c,dif_pos hi]
      exact (hJ i hi).choose_spec
    exact mem_iUnion₂.mpr ⟨i,hi,sub_le_comm.mp (hdist x hx _ hh.1 hh.2),
      (sub_le_iff_le_add'.mp (hdist _ hh.1 x hx hh.2.symm))⟩
  have hv : volume (⋃ i ∈ J, S i) ≠ ⊤ := by
    apply ne_of_lt
    refine (measure_biUnion_finset_le J S).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr (fun _ _ => measure_Icc_lt_top)
  have hm := (measureReal_mono hsub hv).trans (measureReal_biUnion_finset_le J S)
  have hs' (i : ℕ) : volume.real (S i) = 4/N := by
    unfold S
    rw [Real.volume_real_Icc, show c i + 2/N - (c i - 2/N) = 4/N by ring,
      max_eq_left (by positivity)]
  simp only [hs', Finset.sum_const,nsmul_eq_mul] at hm
  refine ⟨J,hJ,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hN] at hm
  linarith

/-- Convert a real family into the exact integer count and genuine disjoint
blocks. The starting point may depend on x. -/
theorem round_records {R : Set ℝ} {N ε W : ℝ} (hN : 0 < N) (hW : 0 ≤ W)
    (hR : ε^2/2^28 ≤ volume.real R) (p : ℝ → ℝ)
    (hp : ∀ x ∈ R, ε^2 * N / 2^21 ≤ p x ∧ p x + 1 + W ≤ N)
    (hs : ∀ x ∈ R, ∀ y ∈ R, x ≤ y → N/2*(y-x) ≤ p y - p x)
    {good : ℕ → Prop}
    (hg : ∀ x ∈ R, ∀ j : ℕ, p x ≤ j → (j:ℝ) ≤ p x + 1 + W → good j) :
    Blocks (ε^2 * N / 2^21) N W (ε^2 * N / 2^30) good := by
  have h0 (x) (hx : x ∈ R) : 0 ≤ p x := (show 0 ≤ ε^2 * N / 2^21 by positivity).trans (hp x hx).1
  obtain ⟨J,hJ,hcard⟩ := many_starts hN p (fun x hx =>
    ⟨h0 x hx,by linarith [(hp x hx).2]⟩) hs
  have hb : ε^2 * N / 2^30 ≤ J.card := by
    refine le_trans ?_ hcard
    linarith only [mul_le_mul_of_nonneg_left hR hN.le]
  apply blocks_of_starts (Nat.lt_floor_add_one W).le hb
  intro i hi
  obtain ⟨x,hx,rfl⟩ := hJ i hi
  have hl := Nat.le_ceil (p x)
  have hu : (↑(⌈p x⌉₊ + ⌊W⌋₊ : ℕ) : ℝ) ≤ p x + 1 + W := by
    rw [Nat.cast_add]
    exact add_le_add (Nat.ceil_lt_add_one (h0 x hx)).le (Nat.floor_le hW)
  refine ⟨(hp x hx).1.trans hl,hu.trans (hp x hx).2,?_⟩
  intro j hj
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  exact hg x hx j (hl.trans (Nat.cast_le.mpr h1)) ((Nat.cast_le.mpr h2).trans hu)

end DrumShape
