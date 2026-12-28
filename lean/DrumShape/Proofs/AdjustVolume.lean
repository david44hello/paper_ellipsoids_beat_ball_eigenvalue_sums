-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem adjust_volume (hd : 2 ≤ d) {R B Δ : ℝ}
    (hB : 0 < B) (hR : B < R) (hΔ : |Δ| ≤ B*R^(d-1)) :
    ∃ S ∈ Icc (R-B) (R+B), S^d + Δ = R^d := by
  have hRpos : 0 < R := lt_trans hB hR
  have hd' : d - 1 + 1 = d := by omega
  have hfactor (x : ℝ) : x ^ d = x * x ^ (d - 1) := by
    calc
      x ^ d = x ^ (d - 1 + 1) := by rw [hd']
      _ = x * x ^ (d - 1) := pow_succ' _ _
  have hpow_lo : (R - B) ^ (d - 1) ≤ R ^ (d - 1) := by
    gcongr
    linarith
  have hpow_hi : R ^ (d - 1) ≤ (R + B) ^ (d - 1) := by
    gcongr
    linarith
  have hlo : (R - B) ^ d ≤ R ^ d - B * R ^ (d - 1) := by
    calc
      (R - B) ^ d = (R - B) * (R - B) ^ (d - 1) := hfactor _
      _ ≤ (R - B) * R ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hpow_lo (by linarith)
      _ = R ^ d - B * R ^ (d - 1) := by
        rw [hfactor R]
        ring
  have hhi : R ^ d + B * R ^ (d - 1) ≤ (R + B) ^ d := by
    calc
      R ^ d + B * R ^ (d - 1) = (R + B) * R ^ (d - 1) := by
        rw [hfactor R]
        ring
      _ ≤ (R + B) * (R + B) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hpow_hi (by linarith)
      _ = (R + B) ^ d := (hfactor _).symm
  have hbounds :
      R ^ d ∈ Icc ((R - B) ^ d + Δ) ((R + B) ^ d + Δ) := by
    rcases abs_le.mp hΔ with ⟨hΔlo, hΔhi⟩
    constructor <;> linarith
  have hc : Continuous (fun S : ℝ => S ^ d + Δ) :=
    (continuous_id.pow d).add continuous_const
  exact intermediate_value_Icc (by linarith : R - B ≤ R + B)
    hc.continuousOn hbounds

theorem asymptotic_scale (d : ℕ) {S : ℝ → ℝ} (B : ℝ)
    (h : ∀ᶠ R in atTop, S R ∈ Icc (R-B) (R+B)) :
    Tendsto (fun R => (S R / R)^d) atTop (𝓝 1) := by
  have hratio : Tendsto (fun R => S R / R) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards
        [h, eventually_gt_atTop (max (0 : ℝ) (B / (1 - a)))] with R hSR hR
      have hRpos : 0 < R :=
        lt_of_le_of_lt (le_max_left _ _) hR
      have hBR : B < R * (1 - a) :=
        (div_lt_iff₀ (by linarith : 0 < 1 - a)).mp
          (lt_of_le_of_lt (le_max_right _ _) hR)
      apply (lt_div_iff₀ hRpos).2
      nlinarith [hSR.1]
    · intro b hb
      filter_upwards
        [h, eventually_gt_atTop (max (0 : ℝ) (B / (b - 1)))] with R hSR hR
      have hRpos : 0 < R :=
        lt_of_le_of_lt (le_max_left _ _) hR
      have hBR : B < R * (b - 1) :=
        (div_lt_iff₀ (by linarith : 0 < b - 1)).mp
          (lt_of_le_of_lt (le_max_right _ _) hR)
      apply (div_lt_iff₀ hRpos).2
      nlinarith [hSR.2]
  simpa only [one_pow] using hratio.pow d

end DrumShape
