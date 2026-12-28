-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def innerBand (V : Set (Euc d)) (t : ℝ) :=
  {x | x ∈ V ∧ ¬ Metric.ball x t ⊆ V}

theorem innerBand_measurable {V : Set (Euc d)} (ho : IsOpen V) (t : ℝ) :
    MeasurableSet (innerBand V t) := by
  classical
  have heq : innerBand V t = V ∩ ⋃ y ∈ Vᶜ, Metric.ball y t := by
    ext x
    constructor
    · intro hx
      have hex : ∃ y, y ∈ Metric.ball x t ∧ y ∉ V := by
        by_contra hn
        apply hx.2
        intro y hy
        by_contra hyV
        exact hn ⟨y, hy, hyV⟩
      rcases hex with ⟨y, hy, hyV⟩
      refine ⟨hx.1, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hyV, ?_⟩⟩⟩
      simpa only [Metric.mem_ball, dist_comm] using hy
    · rintro ⟨hxV, hx⟩
      rcases mem_iUnion.1 hx with ⟨y, hy⟩
      rcases mem_iUnion.1 hy with ⟨hyV, hy⟩
      refine ⟨hxV, ?_⟩
      intro hball
      apply hyV
      apply hball
      simpa only [Metric.mem_ball, dist_comm] using hy
  have hopen : IsOpen (⋃ y ∈ Vᶜ, Metric.ball y t) := by
    apply isOpen_iUnion
    intro y
    apply isOpen_iUnion
    intro hy
    exact Metric.isOpen_ball
  rw [heq]
  exact ho.measurableSet.inter hopen.measurableSet

theorem innerBand_volume (hd : 2 ≤ d) {V : Set (Euc d)}
    (ho : IsOpen V) (hc : Convex ℝ V) (hv : volume V ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) (hin : Metric.ball 0 ρ ⊆ V) {t : ℝ} (ht : 0 < t) :
    vol (innerBand V t) ≤ (d:ℝ) * t / ρ * vol V := by
  classical
  have hv0 : 0 ≤ vol V := ENNReal.toReal_nonneg
  have hband_sub : innerBand V t ⊆ V := fun _ hx => hx.1
  have hband_le : vol (innerBand V t) ≤ vol V :=
    ENNReal.toReal_mono hv (measure_mono hband_sub)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    have hd' : 1 ≤ d := by omega
    exact_mod_cast hd'
  by_cases htr : ρ ≤ t
  · have hcoef : (1 : ℝ) ≤ (d : ℝ) * t / ρ := by
      apply (le_div_iff₀ hρ).2
      have hdt := mul_le_mul_of_nonneg_right hd1 ht.le
      nlinarith only [htr, hdt]
    calc
      vol (innerBand V t) ≤ vol V := hband_le
      _ ≤ (d : ℝ) * t / ρ * vol V := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoef hv0
  · have htρ : t < ρ := lt_of_not_ge htr
    have hqpos : 0 < t / ρ := div_pos ht hρ
    have hqlt : t / ρ < 1 := by
      apply (div_lt_iff₀ hρ).2
      simpa only [one_mul] using htρ
    let s : ℝ := 1 - t / ρ
    have hspos : 0 < s := by
      dsimp [s]
      linarith
    have hball :
        ∀ ⦃x : Euc d⦄, x ∈ dilateSet s V → Metric.ball x t ⊆ V := by
      intro x hx y hy
      change s⁻¹ • x ∈ V at hx
      have hy' : ‖y - x‖ < t := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hz : (t / ρ)⁻¹ • (y - x) ∈ Metric.ball (0 : Euc d) ρ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hqpos)]
        calc
          (t / ρ)⁻¹ * ‖y - x‖ < (t / ρ)⁻¹ * t :=
            mul_lt_mul_of_pos_left hy' (inv_pos.mpr hqpos)
          _ = ρ := by
            field_simp [ht.ne', hρ.ne']
      have hid :
          s • (s⁻¹ • x) +
            (t / ρ) • ((t / ρ)⁻¹ • (y - x)) = y := by
        simp only [smul_smul, mul_inv_cancel₀ hspos.ne',
          mul_inv_cancel₀ hqpos.ne', one_smul]
        abel
      have hcomb := hc hx (hin hz) hspos.le hqpos.le
        (show s + t / ρ = 1 by dsimp [s]; ring)
      rw [hid] at hcomb
      exact hcomb
    have hWV : dilateSet s V ⊆ V := by
      intro x hx
      apply hball hx
      simpa only [Metric.mem_ball, dist_self] using ht
    have hWopen : IsOpen (dilateSet s V) := by
      change IsOpen ((fun x : Euc d => s⁻¹ • x) ⁻¹' V)
      exact ho.preimage (show Continuous (fun x : Euc d => s⁻¹ • x) by fun_prop)
    have hDfin := measure_ne_top_of_subset (show V \ dilateSet s V ⊆ V from sdiff_subset) hv
    have hsub : innerBand V t ⊆ V \ dilateSet s V :=
      fun _ hx => ⟨hx.1,fun hw => hx.2 (hball hw)⟩
    have hDvol : vol (V \ dilateSet s V) = (1 - s ^ d) * vol V := by
      have he : vol (V \ dilateSet s V) = vol V - vol (dilateSet s V) :=
        measureReal_sdiff hWV hWopen.measurableSet hv
      rw [he,vol_dilateSet hspos V]
      ring
    have hbern : ∀ n : ℕ, 1 - (n : ℝ) * (1 - s) ≤ s ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hm := mul_le_mul_of_nonneg_right ih hspos.le
        have hn : 0 ≤ (n : ℝ) * (1 - s) ^ 2 :=
          mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (1 - s))
        rw [pow_succ, Nat.cast_succ]
        nlinarith only [hm, hn]
    have hcoef : 1 - s ^ d ≤ (d : ℝ) * t / ρ := by
      calc
        1 - s ^ d ≤ (d : ℝ) * (1 - s) := by
          linarith only [hbern d]
        _ = (d : ℝ) * t / ρ := by
          dsimp [s]
          ring
    calc
      vol (innerBand V t) ≤ vol (V \ dilateSet s V) :=
        ENNReal.toReal_mono hDfin (measure_mono hsub)
      _ = (1 - s ^ d) * vol V := hDvol
      _ ≤ (d : ℝ) * t / ρ * vol V :=
        mul_le_mul_of_nonneg_right hcoef hv0

end DrumShape
