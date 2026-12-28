-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Shape

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem loss_lower (U : Set (Euc d)) {t : ℝ} (ht : 0 < t) :
    min 1 t * loss U 1 ≤ loss U t := by
  rcases le_total t 1 with hh | hh
  · rw [min_eq_right hh]
    have h := mul_le_mul_of_nonneg_left (loss_ratio U ht hh) ht.le
    rwa [← mul_assoc, mul_one_div_cancel ht.ne', one_mul] at h
  · rw [min_eq_left hh,one_mul]
    exact loss_mono U zero_le_one hh

theorem loss_upper (U : Set (Euc d)) {t : ℝ} (ht : 0 < t) :
    loss U t ≤ max 1 t * loss U 1 := by
  rcases le_total t 1 with hh | hh
  · rw [max_eq_left hh,one_mul]
    exact loss_mono U ht.le hh
  rw [max_eq_right hh]
  simpa using loss_ratio U one_pos hh

def coercivity (d : ℕ) (γ : ℝ) := weylConst γ d * min 1 (timeScale d 1 1) / 100

theorem coercive_below (hd : 2 ≤ d) {γ : ℝ} (hγ : γ ∈ Icc (19/20:ℝ) 1)
    (h : MeansBelow d) :
    0 < coercivity d γ ∧ ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
      coercivity d γ * loss U 1 ≤ excess γ U := by
  have hw := weylConst_pos (show 0 ≤ γ by linarith [hγ.1]) d
  have ht := timeScale_pos (d := d) (by omega) (by norm_num : (0:ℝ) ≤ 1) one_pos
  constructor
  · exact div_pos (mul_pos hw (lt_min one_pos ht)) (by norm_num)
  intro U ho hv
  by_cases he : U = ∅
  · have hl := loss_le_vol U (by norm_num : (0:ℝ) ≤ 1)
    have hn := loss_nonneg U (by norm_num : (0:ℝ) ≤ 1)
    have hz : vol U = 0 := by simp [he,vol]
    have hh : loss U 1 = 0 := le_antisymm (hl.trans_eq hz) hn
    have hg : γ ≠ 0 := by linarith [hγ.1]
    rw [hh]
    simp [excess,riesz,hg,rieszMean,he,vol]
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp he
  have hU : IsFiniteVolOpen U := ⟨ho,ho.measure_pos volume ⟨x,hx⟩,lt_top_iff_ne_top.mpr hv⟩
  have heq : excess γ U = weylConst γ d * freq U γ 1 := by
    simp only [excess,freq,one_pow,Real.one_rpow,mul_one]
    field_simp
    <;> ring
  rw [heq]
  calc
    _ = weylConst γ d * (min 1 (timeScale d 1 1) * loss U 1 / 100) := by unfold coercivity; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (loss_lower U ht) (by norm_num : (0:ℝ) ≤ 100)).trans (h U hU _ hγ)) hw.le

/-- Theorems 7.1 and 7.2, conditional on the named geometric,
compactness, and approximation steps. The coefficient is shared. -/
theorem pair_of_compactness (hd : 2 ≤ d) {γ : ℝ} (hlo : 19/20 ≤ γ) (hhi : γ < 1)
    (hm : MeansBelow d) (hP : 0 < ballArea d) (hB : UnitDomain (normalizedBall d))
    (hFL : BallAsymptotic d γ) (hcomp : CompactnessStep d)
    (b : ℝ → ℝ) (happ : Approximants d γ (coercivity d γ) b) :
    ∃ s, Expansion d γ s ∧ Profiles d γ s := by
  obtain ⟨hc,hX⟩ := coercive_below hd (γ := γ) ⟨hlo,hhi.le⟩ hm
  exact shape_pair (by linarith) hc hX hP hB hFL hcomp b happ

end DrumShape
