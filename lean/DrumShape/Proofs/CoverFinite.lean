-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped NNReal

private theorem finite_sum_approx {α : Type*} [Countable α]
    (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (A : α → Set (Euc d))
    (hA : (∑' i, μ (A i)) = μ univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset α, μ.real univ - δ < ∑ i ∈ F, μ.real (A i) := by
  classical
  by_cases hneg : μ.real univ - δ < 0
  · exact ⟨∅, by simpa using hneg⟩
  have hnonneg : 0 ≤ μ.real univ - δ := le_of_not_gt hneg
  have hlt :
      ENNReal.ofReal (μ.real univ - δ) < ∑' i, μ (A i) := by
    rw [hA]
    apply
      (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top μ univ)).mp
    rw [ENNReal.toReal_ofReal hnonneg]
    change μ.real univ - δ < μ.real univ
    exact sub_lt_self _ hδ
  rw [tsum_eq_iSup_sum] at hlt
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp hlt
  have htop : (∑ i ∈ F, μ (A i)) ≠ ⊤ := by
    clear hF
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
        rw [Finset.sum_insert hi]
        exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ (A i), ih⟩
  have hreal :
      (ENNReal.ofReal (μ.real univ - δ)).toReal <
        (∑ i ∈ F, μ (A i)).toReal :=
    (ENNReal.toReal_lt_toReal (by simp) htop).mpr hF
  have hsumreal :
      (∑ i ∈ F, μ (A i)).toReal = ∑ i ∈ F, μ.real (A i) := by
    exact ENNReal.toReal_sum (fun i _ => measure_ne_top μ (A i))
  refine ⟨F, ?_⟩
  rw [ENNReal.toReal_ofReal hnonneg, hsumreal] at hreal
  exact hreal

private theorem countable_vitali_full_measure {ι : Type}
    (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (s : Set (Euc d)) (hs : ∀ᵐ x ∂μ, x ∈ s) (t : Set ι)
    (C : Euc d → ℝ≥0) (r : ι → ℝ) (c : ι → Euc d)
    (B : ι → Set (Euc d))
    (hB : ∀ a ∈ t, B a ⊆ Metric.closedBall (c a) (r a))
    (μB : ∀ a ∈ t,
      μ (Metric.closedBall (c a) (3 * r a)) ≤ C (c a) * μ (B a))
    (ht : ∀ a ∈ t, (interior (B a)).Nonempty)
    (h't : ∀ a ∈ t, IsClosed (B a))
    (hf : ∀ x ∈ s, ∀ ε > (0 : ℝ), ∃ a ∈ t, r a ≤ ε ∧ c a = x) :
    ∃ u : Set ι, u ⊆ t ∧ u.Countable ∧ u.PairwiseDisjoint B ∧
      μ (⋃ a ∈ u, B a) = μ univ := by
  classical
  obtain ⟨u, hut, huc, hud, hcover⟩ :=
    Vitali.exists_disjoint_covering_ae μ s t C r c B hB μB ht h't hf
  refine ⟨u, hut, huc, hud, ?_⟩
  have hae : ∀ᵐ x ∂μ, x ∈ s → x ∈ ⋃ a ∈ u, B a := by
    apply ae_iff.mpr
    have hbad :
        {x | ¬ (x ∈ s → x ∈ ⋃ a ∈ u, B a)} =
          s \ ⋃ a ∈ u, B a := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_imp]
    rw [hbad]
    exact hcover
  apply measure_congr
  filter_upwards [hs, hae] with x hxs hx
  simp [hx hxs]

theorem finite_vitali {ι : Type} (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (s : Set (Euc d)) (hs : ∀ᵐ x ∂μ, x ∈ s) (t : Set ι)
    (C : Euc d → ℝ≥0) (r : ι → ℝ) (c : ι → Euc d) (B : ι → Set (Euc d))
    (hB : ∀ a ∈ t, B a ⊆ Metric.closedBall (c a) (r a))
    (μB : ∀ a ∈ t, μ (Metric.closedBall (c a) (3 * r a)) ≤ C (c a) * μ (B a))
    (ht : ∀ a ∈ t, (interior (B a)).Nonempty) (h't : ∀ a ∈ t, IsClosed (B a))
    (hf : ∀ x ∈ s, ∀ ε > (0 : ℝ), ∃ a ∈ t, r a ≤ ε ∧ c a = x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ι, (∀ j ∈ F, j ∈ t) ∧ (F : Set ι).PairwiseDisjoint B ∧
      μ.real univ - δ < ∑ j ∈ F, μ.real (B j) := by
  classical
  obtain ⟨u, hut, huc, hud, hfull⟩ :=
    countable_vitali_full_measure μ s hs t C r c B hB μB ht h't hf
  let : Countable u := huc.to_subtype
  have hpair :
      Pairwise (fun i j : u => Disjoint (B i.1) (B j.1)) := by
    intro i j hij
    apply hud i.property j.property
    intro heq
    exact hij (Subtype.ext heq)
  have hmeas : ∀ i : u, MeasurableSet (B i.1) := by
    intro i
    exact (h't i.1 (hut i.property)).measurableSet
  have hsum : (∑' i : u, μ (B i.1)) = μ univ := by
    calc
      (∑' i : u, μ (B i.1)) = μ (⋃ i : u, B i.1) := by
        symm
        apply measure_iUnion <;> assumption
      _ = μ (⋃ a ∈ u, B a) := by
        congr 1
        ext x
        simp
      _ = μ univ := hfull
  obtain ⟨F, hF⟩ :=
    finite_sum_approx μ (fun i : u => B i.1) hsum hδ
  let e : u ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have he (i : u) : e i = i.1 := rfl
  have hFsub : ∀ j ∈ F.map e, j ∈ u := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact i.property
  refine ⟨F.map e, ?_, ?_, ?_⟩
  · intro j hj
    exact hut (hFsub j hj)
  · intro i hi j hj hij
    exact hud (hFsub i hi) (hFsub j hj) hij
  · simpa only [Finset.sum_map, he] using hF

end DrumShape
