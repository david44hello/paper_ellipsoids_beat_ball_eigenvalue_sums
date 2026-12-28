-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Splice
public import DrumShape.Proofs.Slab

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {ι : Type} [Fintype ι] {u : ι → Site d} {V O : Set (Euc d)} {a w : ℝ} {i : Fin d}

def totalFace (d : ℕ) (a : ℝ) (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ) * faceArea d a

def shiftVolume (i : Fin d) (O : Set (Euc d)) (a : ℝ) :=
  vol (box d a ∩ O) - vol (box d a ∩ halfModel i)

theorem shift_bound (ha : 0 < a) (i : Fin d) (O : Set (Euc d)) :
    |shiftVolume i O a| ≤ faceArea d a * (2*a) := by
  have hu (S : Set (Euc d)) : vol (box d a ∩ S) ≤ faceArea d a * (2*a) := by
    refine (measureReal_mono inter_subset_left (box_finite d a)).trans_eq ?_
    change vol (box d a) = _
    have hd : 1 ≤ d := Nat.pos_of_ne_zero (by intro h;subst d;exact Fin.elim0 i)
    rw [box_volume d ha,faceArea,← pow_succ,Nat.sub_add_cancel hd]
  unfold shiftVolume
  have hn (S : Set (Euc d)) : 0 ≤ vol (box d a ∩ S) := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hn _)).trans (hu _),(sub_le_self _ (hn _)).trans (hu _)⟩

namespace Sites

variable (hu : Sites V i a u) (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)

omit [Fintype ι] in
include hu hw ha hO in
theorem outside : pasteCells u a w V O \ covered u a = V \ covered u a := by
  ext x
  by_cases h : x ∈ covered u a
  · simp [h]
  have hoff : x ∉ changes u a w := fun hx => h (changes_subset (by linarith : 0 < w) hx)
  exact and_congr (hu.off_cores hw ha hO hoff) Iff.rfl

include hu in
theorem piece_volume {W H : Set (Euc d)} (hm : MeasurableSet W)
    (h : ∀ j x, x ∈ (u j).cell a → (x ∈ W ↔ (u j).coords x ∈ H)) :
    vol (W ∩ covered u a) = (Fintype.card ι : ℝ) * vol (box d a ∩ H) := by
  have he (j : ι) : W ∩ (u j).cell a = (u j).coords ⁻¹' (box d a ∩ H) := by
    ext x
    change (x ∈ W ∧ x ∈ (u j).cell a) ↔ x ∈ (u j).cell a ∧ (u j).coords x ∈ H
    exact ⟨fun hx => ⟨hx.2,(h j x hx.2).mp hx.1⟩,fun hx => ⟨(h j x hx.1).mpr hx.2,hx.1⟩⟩
  have hv (j : ι) : volume.real (W ∩ (u j).cell a) = vol (box d a ∩ H) := by
    rw [he]
    exact congrArg ENNReal.toReal ((u j).measure_in _)
  have hd : Pairwise (fun j k => Disjoint (W ∩ (u j).cell a) (W ∩ (u k).cell a)) :=
    fun _ _ hjk => (hu.disjoint hjk).mono inter_subset_right inter_subset_right
  change volume.real (W ∩ ⋃ j, (u j).cell a) = _
  rw [inter_iUnion,measureReal_iUnion_fintype hd
    (fun j => hm.inter ((u j).cell_open _).measurableSet)
    (fun j => measure_ne_top_of_subset inter_subset_right ((u j).cell_finite _))]
  simp [hv]

theorem paste_finite (u : ι → Site d) (a w : ℝ) (O : Set (Euc d)) (hv : volume V ≠ ⊤) :
    volume (pasteCells u a w V O) ≠ ⊤ := by
  have hs : pasteCells u a w V O ⊆ V ∪ covered u a :=
    union_subset_union sdiff_subset (iUnion_mono fun _ => inter_subset_left)
  exact measure_ne_top_of_subset hs (measure_union_ne_top hv (covered_finite _ _))

include hu hw ha hO in
theorem volume_pasted (ho : IsOpen V) (hv : volume V ≠ ⊤) :
    vol (pasteCells u a w V O) = vol V + (Fintype.card ι : ℝ) * shiftVolume i O a := by
  let B := covered u a
  have hB : MeasurableSet B := (covered_open _ _).measurableSet
  have hsplit (W : Set (Euc d)) (hm : IsOpen W) (hf : volume W ≠ ⊤) :
      vol (W \ B) = vol W - vol (W ∩ B) := by
    have hs : W \ B = W \ (W ∩ B) := by ext; simp
    rw [hs]
    exact measureReal_sdiff inter_subset_left (hm.measurableSet.inter hB) hf
  have hp := paste_open u a w ho hO.1
  have h1 := hu.piece_volume (H := O) hp.measurableSet fun j _ hx => hu.inside_tile hw ha hO j hx
  have h2 := hu.piece_volume (H := halfModel i) ho.measurableSet fun j x hx =>
    hu.flat j x ((u j).cell_mono (by linarith : a ≤ 3*a) hx)
  have he := hsplit _ hp (paste_finite u a w O hv)
  unfold B at he
  rw [hu.outside hw ha hO,hsplit V ho hv,h1,h2] at he
  unfold shiftVolume
  linarith only [he]

end Sites
end DrumShape
