-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.BandArea

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {ι : Type} [Fintype ι] {u : ι → Site d} {V O : Set (Euc d)}
  {a w t P : ℝ} {i : Fin d}

def shellFactor (d : ℕ) := 2*(d:ℝ)*2^(d-1)

def extra (u : ι → Site d) (a t : ℝ) := ⋃ j, (u j).cell (a+t) \ (u j).cell a

theorem extra_finite (u : ι → Site d) (a t : ℝ) : volume (extra u a t) ≠ ⊤ :=
  measure_ne_top_of_subset (iUnion_mono fun _ => sdiff_subset) (covered_finite u (a+t))

theorem extra_le (hd : 2 ≤ d) (ha : 1 ≤ a) (ht : 1 ≤ t) (u : ι → Site d) :
    vol (extra u a t) ≤ shellFactor d * t^d * totalFace d a ι := by
  let S := fun j => (u j).cell (a+t) \ (u j).cell a
  have hfin (j) : volume (S j) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset ((u j).cell_finite _)
  have hle (j) : vol (S j) ≤ shellFactor d * t^d * faceArea d a := by
    have h := (u j).measure_in (box d (a+t) \ box d a)
    rw [preimage_sdiff] at h
    exact (congrArg ENNReal.toReal h).trans_le (enlarged_shell hd ha ht)
  have h := measure_iUnion_le (μ := volume) S
  rw [tsum_fintype] at h
  have hu := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ => hfin j) h
  rw [ENNReal.toReal_sum (fun j _ => hfin j)] at hu
  refine hu.trans ((Finset.sum_le_sum fun j _ => hle j).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,totalFace]
  ring

omit [Fintype ι] in
theorem remainder_subset {x : Euc d} (hx : x ∈ V \ covered u a)
    (_ht : 0 < t) (hw : 0 < w)
    (h : x ∈ innerBand (pasteCells u a w V O) t) :
    x ∈ innerBand V t \ covered u a ∨ (w < t ∧ x ∈ extra u a t) := by
  by_cases he : Metric.ball x t ⊆ V
  · right
    by_contra hn
    apply h.2
    intro y hy
    refine Or.inl ⟨he hy,?_⟩
    intro hc
    obtain ⟨j,hj⟩ := mem_iUnion.mp hc
    have hy' : (u j).radius y ≤ a-w := hj
    have hx' : x ∉ (u j).cell a := fun hxj => hx.2 (mem_iUnion.mpr ⟨j,hxj⟩)
    have hxa : a ≤ (u j).radius x := le_of_not_gt hx'
    have hd := Metric.mem_ball.mp hy
    rw [dist_comm] at hd
    have hlt := (abs_lt.mp (((u j).radius_bound x y).trans_lt hd)).2
    exact hn ⟨by linarith,mem_iUnion.mpr ⟨j,show (u j).radius x < a+t by linarith,hx'⟩⟩
  exact Or.inl ⟨⟨hx.1,he⟩,hx.2⟩

def restBand (u : ι → Site d) (a w t : ℝ) (V O : Set (Euc d)) :=
  (V \ covered u a) ∩ innerBand (pasteCells u a w V O) t

omit [Fintype ι] in
theorem band_sub (t : ℝ) : innerBand V t \ covered u a ⊆ V := fun _ h => h.1.1

namespace Sites

theorem remainder_area (hu : Sites V i a u) (hd : 2 ≤ d) (ho : IsOpen V)
    (hv : volume V ≠ ⊤) (hP : StripLaw V P) (hw : 1 ≤ w) (ha : 10*w < a)
    (ht : 1 ≤ t) (O : Set (Euc d)) :
    vol (restBand u a w t V O) ≤
      t^d * ((P - totalFace d a ι) + if w < t then (1+shellFactor d)*P else 0) := by
  have ha' : 0 < a := by linarith
  have hl := hu.face_le ho hv hP ha'
  have hn : 0 ≤ totalFace d a ι := mul_nonneg (by positivity) (face_pos d ha').le
  have hp := hn.trans hl
  have ht' : 0 < t := by linarith
  have hpow : t ≤ t^d := by
    simpa using pow_le_pow_right₀ ht (by omega : 1 ≤ d)
  have hinc := fun x (hx : x ∈ restBand u a w t V O) =>
    remainder_subset hx.1 ht' (by linarith : 0 < w) hx.2
  by_cases hwt : w < t
  · rw [ite_eq_left hwt]
    have hsub : restBand u a w t V O ⊆ innerBand V t ∪ extra u a t := by
      intro x hx
      rcases hinc x hx with h|h
      · exact Or.inl h.1
      exact Or.inr h.2
    have he := (measureReal_mono hsub (measure_union_ne_top (inner_finite hv t)
      (extra_finite _ _ _))).trans (measureReal_union_le _ _)
    have hfactor : 0 ≤ shellFactor d := by unfold shellFactor; positivity
    refine he.trans ((add_le_add (hP t ht') (extra_le hd (by linarith : 1 ≤ a) ht u)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hpow hp,
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ t^d),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ shellFactor d*t^d)]
  rw [ite_eq_right hwt,add_zero,mul_comm]
  have hsub : restBand u a w t V O ⊆ innerBand V t \ covered u a :=
    fun x hx => (hinc x hx).resolve_right fun h => hwt h.1
  have he := measureReal_mono hsub (measure_ne_top_of_subset (band_sub t) hv)
  exact he.trans ((hu.band_remaining ho hv hP ht' (by linarith)).trans
    (mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hl)))

end Sites
end DrumShape
