-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.InnerBand
public import DrumShape.Proofs.FaceCost

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {ι : Type} [Fintype ι] {u : ι → Site d} {V O : Set (Euc d)}
  {a w t P : ℝ} {i : Fin d}

def StripLaw (V : Set (Euc d)) (P : ℝ) :=
  ∀ t : ℝ, 0 < t → vol (innerBand V t) ≤ P * t

theorem slab_measurable (i : Fin d) (a t : ℝ) : MeasurableSet (slab i a t) :=
  (box_open d a).measurableSet.inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj i).continuous.measurable)

theorem inner_finite (hv : volume V ≠ ⊤) (t : ℝ) : volume (innerBand V t) ≠ ⊤ :=
  measure_ne_top_of_subset (show innerBand V t ⊆ V from fun _ hx => hx.1) hv

namespace Sites

variable (hu : Sites V i a u)

include hu in
omit [Fintype ι] in
theorem slab_inside (ht : 0 < t) (ha : t ≤ a) (j : ι) :
    (u j).coords ⁻¹' slab i a t ⊆ innerBand V t ∩ covered u a := by
  intro x hx
  have hx1 : x ∈ (u j).cell a := hx.1
  have hx2 : (u j).coords x i ∈ Ioo (-t) 0 := hx.2
  have hm := hu.flat j x ((u j).cell_mono (by linarith : a ≤ 3*a) hx1)
  refine ⟨⟨hm.mpr hx2.2,?_⟩,mem_iUnion.mpr ⟨j,hx1⟩⟩
  let v := (u j).coords x
  let y := (u j).world (v - EuclideanSpace.single i (v i))
  have he : (u j).coords y = v - EuclideanSpace.single i (v i) := (u j).coords_world _
  have hdist : dist y x < t := by
    have hh : dist ((u j).coords y) ((u j).coords x) = dist y x := by
      unfold Site.coords localCoord
      rw [(u j).A.isometry.dist_eq,dist_sub_right]
    rw [← hh,he]
    change dist (v - EuclideanSpace.single i (v i)) v < t
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
      PiLp.norm_single,Real.norm_eq_abs,abs_of_neg hx2.2]
    exact neg_lt.mpr hx2.1
  have hy : y ∈ (u j).cell (3*a) := by
    change (u j).radius y < _
    have h0 : (u j).radius x < a := hx1
    linarith only [ha,ht,h0,(abs_lt.mp (((u j).radius_bound y x).trans_lt hdist)).2]
  intro hball
  have hn := (hu.flat j y hy).mp (hball (Metric.mem_ball.mpr hdist))
  change (u j).coords y i < 0 at hn
  rw [he] at hn
  simp at hn

include hu in
theorem band_covered (hv : volume V ≠ ⊤) (ht : 0 < t) (ha : t ≤ a) :
    totalFace d a ι * t ≤ vol (innerBand V t ∩ covered u a) := by
  let S (j : ι) := (u j).coords ⁻¹' slab i a t
  have hsub (j : ι) : S j ⊆ (u j).cell a := fun _ hx => hx.1
  have hd : Pairwise (fun j k => Disjoint (S j) (S k)) :=
    fun j k hjk => (hu.disjoint hjk).mono (hsub j) (hsub k)
  have hmeas (j : ι) : MeasurableSet (S j) :=
    (slab_measurable i a t).preimage (u j).coords_cont.measurable
  have htotal : volume.real (⋃ j, S j) = totalFace d a ι * t := by
    rw [measureReal_iUnion_fintype hd hmeas
      (fun j => measure_ne_top_of_subset (hsub j) ((u j).cell_finite a))]
    have hm (j : ι) : volume.real (S j) = faceArea d a * t :=
      (congrArg ENNReal.toReal ((u j).measure_in _)).trans (volume_slab i ht ha)
    simp only [hm,totalFace,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_assoc]
  rw [← htotal]
  exact measureReal_mono (iUnion_subset (hu.slab_inside ht ha))
    (measure_ne_top_of_subset inter_subset_left (inner_finite hv _))

include hu in
theorem band_remaining (ho : IsOpen V) (hv : volume V ≠ ⊤) (hP : StripLaw V P)
    (ht : 0 < t) (ha : t ≤ a) :
    vol (innerBand V t \ covered u a) ≤ (P-totalFace d a ι)*t := by
  have hs := (innerBand_measurable ho t).inter (covered_open u a).measurableSet
  have he : vol (innerBand V t \ covered u a) =
      vol (innerBand V t) - vol (innerBand V t ∩ covered u a) := by
    rw [show innerBand V t \ covered u a = innerBand V t \ (innerBand V t ∩ covered u a)
      by ext; simp]
    exact measureReal_sdiff inter_subset_left hs (inner_finite hv _)
  rw [he,sub_mul]
  exact sub_le_sub (hP t ht) (hu.band_covered hv ht ha)

include hu in
theorem face_le (ho : IsOpen V) (hv : volume V ≠ ⊤) (hP : StripLaw V P) (ha : 0 < a) :
    totalFace d a ι ≤ P := by
  have h := hu.band_remaining ho hv hP ha le_rfl
  exact sub_nonneg.mp ((nonneg_of_mul_nonneg_left
    ((show (0:ℝ) ≤ vol _ from ENNReal.toReal_nonneg).trans h) ha))

end Sites
end DrumShape
