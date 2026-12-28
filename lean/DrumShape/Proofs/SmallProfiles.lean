-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.BallLaw

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Bernoulli applied to r-1 for the radius ratio r. -/
theorem profile_power (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) :
    v * (1 + (1-v)/(d:ℝ)) ≤ v ^ (1-1/(d:ℝ)) := by
  let r := v ^ (1/(d:ℝ))
  have hd' : 0 < (d:ℝ) := by positivity
  have hr : 0 < r := Real.rpow_pos_of_pos hv _
  have hr1 : r ≤ 1 := Real.rpow_le_one hv.le hu (by positivity)
  have hpow : r ^ d = v := by
    unfold r
    rw [← Real.rpow_mul_natCast hv.le,div_mul_cancel₀ _ hd'.ne', Real.rpow_one]
  have h := one_add_mul_le_pow (by linarith : -2 ≤ r-1) d
  rw [show 1+(r-1)=r by ring,hpow] at h
  have h2 : (1-v)/(d:ℝ) ≤ 1-r := (div_le_iff₀ hd').mpr (by linarith)
  rw [Real.rpow_sub hv, Real.rpow_one, le_div_iff₀ hr]
  have h3 : (1+(1-v)/(d:ℝ))*r ≤ 1 := by nlinarith [sq_nonneg (1-r)]
  exact (mul_assoc _ _ _).le.trans (mul_le_of_le_one_right hv.le h3)

def isoGain (d : ℕ) (c : ℝ) := min (1/(8*(d:ℝ))) (c/4)

theorem isoGain_pos (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) : 0 < isoGain d c := by
  have : 0 < d := by omega
  unfold isoGain
  positivity

/-- Every profile either loses enough volume or inherits asymmetry.
The same quadratic factor therefore applies before summing over profiles. -/
theorem split_gain (hd : 2 ≤ d) {v δ α c : ℝ}
    (hv : 0 < v) (hu : v ≤ 1) (hδ : δ ∈ Icc (0:ℝ) 2) (hc : 0 < c)
    (ha : δ - 2*(1-v) ≤ v * α) :
    (1 + isoGain d c * δ^2) * v ≤ v ^ (1-1/(d:ℝ)) * (1+c*α^2) := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hp := profile_power (d := d) hd hv hu
  have hvp : v ≤ v ^ (1-1/(d:ℝ)) := by
    exact (le_mul_of_one_le_right hv.le
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu) hd'.le))).trans hp
  rcases le_or_gt v (1-δ/4) with h | h
  · have hsmall : isoGain d c * δ^2 ≤ (1-v)/(d:ℝ) := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
      field_simp
      nlinarith [hδ.1,hδ.2]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hv.le).trans
      (hp.trans (le_mul_of_one_le_right (hv.le.trans hvp)
        (le_add_of_nonneg_right (by positivity))))
  · have h1 : δ/2 ≤ v * α := by linarith
    have h2 : 0 ≤ α := nonneg_of_mul_nonneg_right
      ((div_nonneg hδ.1 (by norm_num : (0:ℝ) ≤ 2)).trans h1) hv
    have h3 := h1.trans (mul_le_of_le_one_left h2 hu)
    have h4 : isoGain d c * δ^2 ≤ c*α^2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [show c/4*δ^2 = c*(δ/2)^2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hδ.1 (by norm_num : (0:ℝ) ≤ 2)) h3 2) hc.le
    rw [mul_comm]
    exact mul_le_mul hvp (add_le_add le_rfl h4)
      (le_trans zero_le_one (le_add_of_nonneg_right (mul_nonneg (isoGain_pos hd hc).le
        (sq_nonneg _)))) (hv.le.trans hvp)

theorem profile_perimeter (hd : 2 ≤ d) {δ c : ℝ} (hc : 0 < c) (hiso : QuantitativeIso d c)
    (hδ : δ ∈ Icc (0:ℝ) 2) {A : Set (Euc d)} (hA : MeasurableSet A) (hv : volume A ≤ 1)
    (hp : perimeter A ≠ ⊤) (ha : δ - 2*(1-vol A) ≤ vol A * asymmetry A) :
    ballArea d * (1+isoGain d c*δ^2) * vol A ≤ (perimeter A).toReal := by
  by_cases h : volume A = 0
  · simp [vol,h]
  have hfin : volume A ≠ ⊤ := ne_of_lt (hv.trans_lt ENNReal.one_lt_top)
  have hv0 : 0 < vol A := ENNReal.toReal_pos h hfin
  have hv1 : vol A ≤ 1 := by simpa [vol] using ENNReal.toReal_mono ENNReal.one_ne_top hv
  have hs := split_gain hd hv0 hv1 hδ hc ha
  have hb : 0 ≤ ballArea d := ENNReal.toReal_nonneg
  refine le_trans ?_ (hiso A hA (pos_of_ne_zero h) hfin hp)
  rw [mul_assoc, mul_assoc (ballArea d) (vol A ^ _)]
  exact mul_le_mul_of_nonneg_left hs hb

end DrumShape
