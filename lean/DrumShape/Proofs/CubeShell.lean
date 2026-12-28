-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem gauge_nonneg (x : Euc d) : 0 ≤ gauge x :=
  norm_nonneg _

theorem gauge_le_dist (x y : Euc d) : |gauge x - gauge y| ≤ dist x y := by
  unfold gauge
  refine (abs_norm_sub_norm_le (WithLp.ofLp x) (WithLp.ofLp y)).trans ?_
  rw [← dist_eq_norm]
  simpa only [NNReal.coe_one, one_mul] using
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul x y

theorem box_open (d : ℕ) (a : ℝ) : IsOpen (box d a) := by
  have hc : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  exact isOpen_lt hc continuous_const

theorem box_measure_pi (d : ℕ) (a : ℝ) :
    volume (box d a) = volume (Metric.ball (0 : Fin d → ℝ) a) := by
  have he : box d a = WithLp.ofLp ⁻¹' Metric.ball (0 : Fin d → ℝ) a := by
    ext x
    simp only [box, gauge, mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet

theorem box_finite (d : ℕ) (a : ℝ) : volume (box d a) ≠ ⊤ := by
  rw [box_measure_pi]
  exact Metric.isBounded_ball.measure_lt_top.ne

theorem box_volume (d : ℕ) {a : ℝ} (ha : 0 < a) :
    vol (box d a) = (2 * a) ^ d := by
  have he : Metric.ball (0 : Fin d → ℝ) a =
      Set.univ.pi (fun _ : Fin d => Ioo (-a) a) := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff ha,
      Real.norm_eq_abs, abs_lt, Set.mem_univ_pi, Set.mem_Ioo]
  unfold vol
  rw [box_measure_pi, he, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * a by positivity)]

theorem box_shell_volume (hd : 2 ≤ d) {a h : ℝ} (hh : 0 ≤ h) (ha : h < a) :
    vol (box d a \ box d (a - h)) ≤ 2 * d * h * (2 * a) ^ (d - 1) := by
  have ha₀ : 0 < a := hh.trans_lt ha
  have hb₀ : 0 < a - h := sub_pos.mpr ha
  have hsub : box d (a - h) ⊆ box d a := by
    intro x hx
    exact lt_of_lt_of_le hx (sub_le_self a hh)
  have hpow (n : ℕ) : (2 * (a - h)) ^ n ≤ (2 * a) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  calc
    vol (box d a \ box d (a - h)) =
        vol (box d a) - vol (box d (a - h)) :=
      measureReal_sdiff hsub (box_open d (a - h)).measurableSet (box_finite d a)
    _ = (2 * a) ^ d - (2 * (a - h)) ^ d := by
      rw [box_volume d ha₀, box_volume d hb₀]
    _ ≤ ∑ _i ∈ Finset.range d, 2 * h * (2 * a) ^ (d - 1) := by
      rw [← geom_sum₂_mul, show 2 * a - 2 * (a - h) = 2 * h by ring,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < d := Finset.mem_range.mp hi
      have he : (2 * a) ^ (d - 1) =
          (2 * a) ^ i * (2 * a) ^ (d - 1 - i) := by
        rw [← pow_add, show i + (d - 1 - i) = d - 1 by omega]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hpow (d-1-i)) (by positivity : 0 ≤ (2*a)^i)) (by positivity : 0 ≤ 2*h)).trans_eq
        (by rw [← he,mul_comm])
    _ = 2 * d * h * (2 * a) ^ (d - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end DrumShape
