-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.BandCost

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real BallSpectrum

variable {L A B K ρ b C Z : ℝ} {S : BallSpectrum d}

namespace Selected
variable (s : Selected S L A ρ)

def region (n : ℕ) := ⋃ i ∈ s.J.filter (fun i => s.tag i = n), s.span i

theorem region_iff {E : ℝ} {n : ℕ} :
    E ∈ s.region n ↔ ∃ i ∈ s.J, s.tag i = n ∧ E ∈ s.span i := by
  simp [region,and_assoc]

theorem region_meas (n : ℕ) : MeasurableSet (s.region n) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurableSet_Icc)

theorem region_inside (hρ : 0 < ρ) (hL : 64 ≤ L) (n : ℕ) : s.region n ⊆ Icc L (2*L) := by
  intro E hE
  obtain ⟨i,hi,_,hEi⟩ := s.region_iff.mp hE
  have hlo := (s.mode i hi).1.1
  have hhi := (s.mode i hi).1.2
  have hs : sqrt L ≤ L/8 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  obtain ⟨h1,h2⟩ := hEi
  have hr := (s.size i hi).1
  have hr' := (s.size i hi).2.1
  unfold centerLo at hlo
  unfold centerHi at hhi
  constructor <;> linarith

theorem regions_cover (I : Finset ℕ) (hI : ∀ n, radiusBin ρ n < sqrt L → n ∈ I) :
    (⋃ n ∈ I, s.region n) = ⋃ i ∈ s.J, s.span i := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi,_,hxi⟩ := s.region_iff.mp hn
    exact mem_iUnion₂.mpr ⟨i,hi,hxi⟩
  · intro hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨s.tag i,hI _ (s.size i hi).2.1,s.region_iff.mpr ⟨i,hi,rfl,hxi⟩⟩

theorem build_band [NeZero d] (hd : 3 ≤ d) (hT : S.TransportLaw)
    (hρ : 0 < ρ) (hk : 0 < K) (hK : 12 ≤ K * variance d) (hB : 16*C*K^2 ≤ B)
    (hL : 64 ≤ L) (hw : WindowBounds d b C L)
    (hl : ρ*L ≤ volume.real (⋃ i ∈ s.J, s.span i))
    (hcost : ∀ r : ℝ, 0 < r → r < sqrt L →
      K*r/L ≤ K*L^(-(1:ℝ)/2) ∧ CostBound d K B (K*r/L))
    (I : Finset ℕ) (hne : I.Nonempty) (hsize : (I.card:ℝ) ≤ Z * log L)
    (hI : ∀ n, radiusBin ρ n < sqrt L → n ∈ I)
    (hsmall : ∀ n ∈ I, radiusBin ρ n < sqrt L) :
    Nonempty (Band d L 1 B A ρ ρ (K+Z)) := by
  have h0 : 0 < L := by linarith
  have hZ : 0 ≤ Z := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans hsize) (log_pos (by linarith))
  have hP : 0 < bandUnit d L := rpow_pos_of_pos h0 _
  let r := radiusBin ρ
  let t (n : ℕ) := K*r n/L
  have hr (n) : 0 < r n := by unfold r radiusBin; positivity
  have ht (n) : 0 < t n := div_pos (mul_pos hk (hr n)) h0
  have he (n) : t n*L = K*r n := div_mul_cancel₀ _ h0.ne'
  have hc (n) (hn : n ∈ I) := hcost _ (hr n) (hsmall n hn)
  have rev (n) (hn : n ∈ I) (E : ℝ) (hE : E ∈ s.region n)
      (hoff : E ∉ offSpectra d (t n)) :=
    (hc n hn).2.2.2 L h0 (r n) (he n) E (s.region_inside hρ hL n hE)
      (fun j h => hoff (Or.inr ⟨j,h⟩))
  refine ⟨⟨I,hne,?_,s.region,fun n _ => s.region_meas n,
    fun n _ => s.region_inside hρ hL n,?_,t,fun n _ => ht n,?_,fun n _ => r n,
    fun n _ => A*r n*bandUnit d L,?_,fun _ _ _ _ => le_rfl,?_,
    fun n hn E hE hoff => (rev n hn E hE hoff).1,
    fun n hn E hE hoff => (rev n hn E hE hoff).2⟩⟩
  · exact hsize.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk.le)
      (log_nonneg (by linarith)))
  · rw [s.regions_cover I hI]; exact hl
  · intro n hn
    exact (hc n hn).1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hZ)
      (by positivity))
  · intro n _ E hE
    obtain ⟨i,hi,rfl,_⟩ := s.region_iff.mp hE
    exact (s.size i hi).1
  intro n hn E hE hoff
  have hu := (s.region_inside hρ hL n hE).2
  obtain ⟨i,hi,hni,hEi⟩ := s.region_iff.mp hE
  have hg := S.insert_trace hd hT h0 hu hw (ht n) (hc n hn).2.1 hK (he n) (hr n)
    (hc n hn).2.2.1 s (i := i) (congrArg r hni.symm) hEi (fun j h => hoff (Or.inl ⟨j,h⟩))
  have hmass := (s.size i hi).2.2
  rw [hni] at hmass
  rw [one_mul]
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hmass (hr n).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg _)) hP.le)) hg

end Selected

end DrumShape
