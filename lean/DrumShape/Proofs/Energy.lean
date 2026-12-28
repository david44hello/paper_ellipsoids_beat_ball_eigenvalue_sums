-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def offSpectra (d : ℕ) (t : ℝ) : Set ℝ :=
  Set.range (dirichletEig0 (ball d)) ∪ Set.range (dirichletEig0 (ellipsoid d t))

theorem spectra_countable (d : ℕ) (t : ℝ) : (offSpectra d t).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

theorem remove_spectra (d : ℕ) (t : ℝ) (I : Set ℝ) :
    volume.real (I \ offSpectra d t) = volume.real I := by
  have hz := (spectra_countable d t).measure_zero volume
  exact measureReal_diff_null (by simp [Measure.real,hz]) (by simp [hz])

/-- Scalar part of the trace comparison in Section 4. The error b is
chosen to dominate all three quadratic remainders after rescaling. -/
theorem band_arithmetic {r ρ m a b A P Δ v W : ℝ}
    (hr : 0 < ρ) (hr' : ρ ≤ r) (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 < P)
    (hA : 3*b+1 ≤ a*A) (hm : A*r*P ≤ m)
    (hg : a*r*m - b*r^2*P ≤ Δ) (ht : Δ - b*r^2*P ≤ W)
    (hv : v ≤ -((d:ℝ)+1)*W + b*r^2*P) :
    ρ^2 * P ≤ Δ ∧ v ≤ -(ρ^2 * P) := by
  have hr0 := hr.trans_le hr'
  have h1 : (3*b+1)*r^2*P ≤ a*r*m := by
    linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ r^2*P by positivity),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ a*r by positivity)]
  have h2 : ρ^2 * P ≤ r^2 * P := by gcongr
  have h3 : 0 ≤ b*r^2*P := by positivity
  have h4 : 0 < r^2*P := by positivity
  have h5 : 0 ≤ W := by linarith
  constructor
  · linarith
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h5]

/-- A finite grouping of measurable energy regions.
The hypotheses use measurable regions and allow energy-dependent radii. -/
structure Band (d : ℕ) (L a b A ρ c C : ℝ) where
  bins : Finset ℕ
  ne : bins.Nonempty
  size : (bins.card:ℝ) ≤ C * Real.log L
  regions : ℕ → Set ℝ
  measurable : ∀ i ∈ bins, MeasurableSet (regions i)
  inside : ∀ i ∈ bins, regions i ⊆ Icc L (2*L)
  length : c * L ≤ volume.real (⋃ i ∈ bins, regions i)
  param : ℕ → ℝ
  positive : ∀ i ∈ bins, 0 < param i
  small : ∀ i ∈ bins, param i ≤ C * L ^ (-(1:ℝ)/2)
  rad : ℕ → ℝ → ℝ
  mass : ℕ → ℝ → ℝ
  lower : ∀ i ∈ bins, ∀ E ∈ regions i, ρ ≤ rad i E
  heavy : ∀ i ∈ bins, ∀ E ∈ regions i, A * rad i E * L ^ ((d:ℝ)/2-1) ≤ mass i E
  modified : ∀ i ∈ bins, ∀ E ∈ regions i, E ∉ offSpectra d (param i) →
    a * rad i E * mass i E - b * (rad i E)^2 * L ^ ((d:ℝ)/2-1) ≤
    riesz (ellipsoid d (param i)) 1 E - riesz (ball d) 1 E
  reverseTaylor : ∀ i ∈ bins, ∀ E ∈ regions i, E ∉ offSpectra d (param i) →
    riesz (ellipsoid d (param i)) 1 E - riesz (ball d) 1 E -
    b * (rad i E)^2 * L ^ ((d:ℝ)/2-1) ≤
    param i * deriv (fun t => riesz (ellipsoid d t) 1 E) (param i)
  velocity : ∀ i ∈ bins, ∀ E ∈ regions i, E ∉ offSpectra d (param i) →
    ∃ v, FlowRate (ellipsoid d (param i)) 1 E v ∧
      v ≤ -((d:ℝ)+1) * (param i * deriv (fun t => riesz (ellipsoid d t) 1 E) (param i)) +
        b * (rad i E)^2 * L ^ ((d:ℝ)/2-1)

namespace Band
variable {L a b A ρ c C : ℝ} (B : Band d L a b A ρ c C)

def good (i : ℕ) := B.regions i \ offSpectra d (B.param i)

theorem good_meas (i : ℕ) (hi : i ∈ B.bins) : MeasurableSet (B.good i) :=
  (B.measurable i hi).diff (spectra_countable _ _).measurableSet

theorem total : c * L ≤ volume.real (⋃ i ∈ B.bins, B.good i) := by
  let D := ⋃ i ∈ B.bins, offSpectra d (B.param i)
  have hD : D.Countable := B.bins.countable_toSet.biUnion fun i _ => spectra_countable _ _
  have hz := hD.measure_zero volume
  have hsub : (⋃ i ∈ B.bins, B.regions i) \ D ⊆ ⋃ i ∈ B.bins, B.good i := by
    rintro E ⟨hE,hD'⟩
    obtain ⟨i,hi,hEi⟩ := mem_iUnion₂.mp hE
    exact mem_iUnion₂.mpr ⟨i,hi,hEi,fun he => hD' (mem_iUnion₂.mpr ⟨i,hi,he⟩)⟩
  have hf : volume (⋃ i ∈ B.bins, B.good i) ≠ ⊤ := by
    exact ne_of_lt ((measure_mono (show (⋃ i ∈ B.bins, B.good i) ⊆ Icc L (2*L) from
      iUnion₂_subset fun i hi => (Set.diff_subset.trans (B.inside i hi)))).trans_lt
        (measure_Icc_lt_top))
  have h := measureReal_mono hsub hf
  rw [measureReal_diff_null (by simp [Measure.real,hz]) (by simp [hz])] at h
  exact B.length.trans h

theorem choose (hL : 1 < L) (hc : 0 < c) (hC : 0 < C) :
    ∃ i ∈ B.bins, (c/C)*L / Real.log L ≤ volume.real (B.good i) := by
  have hp := Real.log_pos hL
  have hl : 0 < L := by linarith
  apply Finset.exists_le_of_sum_le B.ne
  rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans ?_ (B.total.trans (measureReal_biUnion_finset_le B.bins B.good))
  calc
    _ ≤ C * Real.log L * ((c/C)*L / Real.log L) :=
      mul_le_mul_of_nonneg_right B.size (by positivity)
    _ = c * L := by field_simp

theorem success (hL : 0 < L) (ha : 0 < a) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hA : 3*b+1 ≤ a*A) {k : ℝ} (hk : k ≤ ρ^2)
    (i : ℕ) (hi : i ∈ B.bins) (E : ℝ) (he : E ∈ B.good i) :
    EnergySuccess d k C L E (B.param i) := by
  obtain ⟨hE,hr⟩ := he
  obtain ⟨v,hv,hvel⟩ := B.velocity i hi E hE hr
  have hp : 0 < L ^ ((d:ℝ)/2-1) := Real.rpow_pos_of_pos hL _
  have hr1 : Regular (ball d) E := fun j h => hr (Or.inl ⟨j,h⟩)
  have hr2 : Regular (ellipsoid d (B.param i)) E := fun j h => hr (Or.inr ⟨j,h⟩)
  have h := band_arithmetic hρ (B.lower i hi E hE) ha hb hp hA (B.heavy i hi E hE)
    (B.modified i hi E hE hr) (B.reverseTaylor i hi E hE hr) hvel
  refine ⟨B.positive i hi,B.small i hi,hr1,hr2,
    (mul_le_mul_of_nonneg_right hk hp.le).trans h.1,v,hv,?_⟩
  rw [neg_mul]
  exact h.2.trans (neg_le_neg (mul_le_mul_of_nonneg_right hk hp.le))

end Band

theorem energy_of_band {a b A ρ c C : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 < C)
    (hA : 3*b+1 ≤ a*A)
    (h : ∀ᶠ L in atTop, Nonempty (Band d L a b A ρ c C)) :
    EnergyConclusion d := by
  let k := min (ρ^2) (min c (c/C))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,C,hk,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with L hB hL
  obtain ⟨B⟩ := hB
  have hl : 0 < L := by linarith
  have h1 : k ≤ ρ^2 := min_le_left _ _
  have h2 : k ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : k ≤ c/C := (min_le_right _ _).trans (min_le_right _ _)
  have hg := B.success hl ha hb hρ hA h1
  obtain ⟨i,hi,hw⟩ := B.choose hL hc hC
  refine ⟨⋃ j ∈ B.bins, B.good j, MeasurableSet.biUnion B.bins.countable_toSet B.good_meas,
    iUnion₂_subset fun j hj => Set.diff_subset.trans (B.inside j hj),
    (mul_le_mul_of_nonneg_right h2 hl.le).trans B.total,?_,B.param i,B.good i,
    B.good_meas i hi,subset_iUnion₂_of_subset i hi Set.Subset.rfl,?_,hg i hi⟩
  · intro E hE
    obtain ⟨j,hj,hE'⟩ := mem_iUnion₂.mp hE
    exact ⟨_,hg j hj E hE'⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hl.le)
      (Real.log_pos hL).le).trans hw

end DrumShape
