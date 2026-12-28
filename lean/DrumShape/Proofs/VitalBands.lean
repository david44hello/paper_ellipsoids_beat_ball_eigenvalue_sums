-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Energy

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def nearby (J : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) (r : ℝ) :=
  J.filter fun j => |x j - x i| ≤ r

def leftSpan (x r : ℝ) := Icc (x-2*r) (x-r)

theorem vital_bands (J : Finset ℕ) (x r : ℕ → ℝ) {B D : ℝ} (hD : 0 < D)
    (hr : ∀ i ∈ J, 0 < r i ∧ r i ≤ B)
    (hc : ∀ i ∈ J, ((nearby J x i (8*r i)).card:ℝ) ≤ D * r i) :
    (J.card:ℝ) ≤ D * volume.real (⋃ i ∈ J, leftSpan (x i) (r i)) := by
  classical
  obtain ⟨u,hu,hdisj,hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (↑J : Set ℕ) x (fun i => 2*r i) (2*B)
      (fun i hi => mul_le_mul_of_nonneg_left (hr i hi).2 (by norm_num))
      4 (by norm_num)
  have huf : u.Finite := J.finite_toSet.subset hu
  let K := huf.toFinset
  have hK (i : ℕ) : i ∈ K ↔ i ∈ u := by simp [K]
  have hKJ : K ⊆ J := by
    intro i hi
    exact hu ((hK i).mp hi)
  have hcover : J ⊆ K.biUnion (fun i => nearby J x i (8*r i)) := by
    intro j hj
    obtain ⟨i,hi,hji⟩ := hcov j hj
    refine Finset.mem_biUnion.mpr ⟨i,(hK i).mpr hi,Finset.mem_filter.mpr ⟨hj,?_⟩⟩
    have hb : x j ∈ Metric.closedBall (x i) (4*(2*r i)) :=
      hji (Metric.mem_closedBall_self (by linarith only [(hr j hj).1]))
    rw [Metric.mem_closedBall,Real.dist_eq] at hb
    linarith only [hb]
  have hcard : J.card ≤ ∑ i ∈ K, (nearby J x i (8*r i)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  let S (i : ℕ) := leftSpan (x i) (r i)
  have hinside (i : ℕ) (hi : i ∈ K) :
      S i ⊆ Metric.closedBall (x i) (2*r i) := by
    intro y hy
    change x i - 2*r i ≤ y ∧ y ≤ x i - r i at hy
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith only [hy.1,hy.2,(hr i (hKJ hi)).1]
  have hd : (K : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    exact (hdisj ((hK i).mp hi) ((hK j).mp hj) hij).mono
      (hinside i hi) (hinside j hj)
  have hmeas (i : ℕ) : MeasurableSet (S i) := measurableSet_Icc
  have hfin (i : ℕ) : volume (S i) ≠ ⊤ := ne_of_lt measure_Icc_lt_top
  have hvol : volume.real (⋃ i ∈ K, S i) = ∑ i ∈ K, volume.real (S i) := by
    exact measureReal_biUnion_finset hd (fun i _ => hmeas i) (fun i _ => hfin i)
  have hlen (i : ℕ) (hi : i ∈ K) : volume.real (S i) = r i := by
    unfold S leftSpan
    rw [Real.volume_real_Icc, show x i - r i - (x i - 2*r i) = r i by ring,
      max_eq_left (hr i (hKJ hi)).1.le]
  have hsub : (⋃ i ∈ K, S i) ⊆ ⋃ i ∈ J, S i :=
    iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (hKJ hi) Set.Subset.rfl
  have hv : volume (⋃ i ∈ J, S i) ≠ ⊤ := by
    apply ne_of_lt
    refine (measure_biUnion_finset_le J S).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr (fun _ _ => measure_Icc_lt_top)
  calc
    (J.card : ℝ) ≤ ∑ i ∈ K, ((nearby J x i (8*r i)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hcard
    _ ≤ ∑ i ∈ K, D * volume.real (S i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hlen i hi]
      exact hc i (hKJ hi)
    _ = D * volume.real (⋃ i ∈ K, S i) := by rw [hvol,Finset.mul_sum]
    _ ≤ D * volume.real (⋃ i ∈ J, S i) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub hv) hD.le

end DrumShape
