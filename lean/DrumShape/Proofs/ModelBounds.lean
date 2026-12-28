-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.ModelFace
public import DrumShape.Proofs.JoinIntegral

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

variable (J : HeatSum) {U : Set (Euc d)} {a w : ℝ}

theorem tail_zero (d : ℕ) : Tendsto (J.tail d) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)
  have h := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr J.decay_pos))
  have hh := h.const_mul (J.prefactor d)
  rw [mul_zero] at hh
  exact hh

theorem ell_full (hd : 1 ≤ d) (x : Euc d) : J.ell univ x = 0 := by
  refine le_antisymm (ge_of_tendsto (J.tail_zero d) ?_) (J.ell_nonneg _ _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact J.ell_interior hd isOpen_univ hr (subset_univ _)

theorem ell_empty (x : Euc d) : J.ell ∅ x = 0 := J.absolute.j_off (notMem_empty x)

theorem half_bound (hd : 1 ≤ d) (i : Fin d) (x : Euc d) :
    J.ell (halfModel i) x ≤ J.prefactor d * Real.exp (-J.decay * (x i)^2) := by
  by_cases hx : x ∈ halfModel i
  · change x i < 0 at hx
    have hsub : Metric.ball x (-x i) ⊆ halfModel i := by
      intro y hy
      have hdist := (PiLp.dist_apply_le y x i).trans_lt (Metric.mem_ball.mp hy)
      rw [Real.dist_eq] at hdist
      change y i < 0
      linarith only [(abs_lt.mp hdist).2]
    have h := J.ell_interior hd (halfModel_open i) (neg_pos.mpr hx) hsub
    simpa only [tail,neg_sq] using h
  rw [ell,J.absolute.j_off hx]
  exact mul_nonneg (J.prefactor_pos d).le (Real.exp_pos _).le

def edgeFactor (d : ℕ) := J.prefactor d * halfModelLayerK d J.decay * 5

theorem half_rim (hd : 2 ≤ d) (i : Fin d) (hw : 1 ≤ w) (ha : 10*w < a) :
    (∫ x in rim d a w, J.ell (halfModel i) x) ≤ J.edgeFactor d * w * (2*a)^(d-2) := by
  have hf := finite_rim d a w
  have : IsFiniteMeasure (volume.restrict (rim d a w)) := isFiniteMeasure_restrict.mpr hf
  have hi := integrable_gaussian_comp (μ := volume.restrict (rim d a w))
    (g := fun x => x i) (EuclideanSpace.proj i).continuous.measurable J.decay_pos
  refine (integral_mono (J.absolute.integrable_j_on (halfModel_open i) hf)
    (hi.const_mul (J.prefactor d)) (J.half_bound (by omega) i)).trans ?_
  rw [integral_const_mul]
  have hh := halfModel_layer_le hd i J.decay_pos (show 0 < 5*w by linarith)
    (by linarith : 2*(5*w)<a)
  exact (mul_le_mul_of_nonneg_left hh (J.prefactor_pos d).le).trans_eq (by unfold edgeFactor;ring)

def joinError (d : ℕ) (w : ℝ) :=
  J.tail d w * (gaussianDepthK d J.decay + 10*d*w)

/-- A half-space join with the exponentially decaying error retained explicitly. -/
theorem half_join (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U) (i : Fin d)
    (hw : 1 ≤ w) (ha : 10*w < a) :
    (∫ x in box d a, J.j (joinSet U (halfModel i) a w) x) - (∫ x in box d a, J.j U x) ≤
      2 * (∫ x in rim d a w, J.ell U x) + J.edgeFactor d * w * (2*a)^(d-2) +
        J.joinError d w * faceArea d a + vol (rim d a w ∩ symmDiff U (halfModel i)) * J.size := by
  refine (J.join_integral hd hb ho (halfModel_open i) hw ha).trans ?_
  unfold joinError
  linarith only [J.half_rim hd i hw ha]

theorem const_join (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U) {H : Set (Euc d)}
    (hh : H = ∅ ∨ H = univ) (hw : 1 ≤ w) (ha : 10*w < a) :
    (∫ x in box d a, J.j (joinSet U H a w) x) - (∫ x in box d a, J.j U x) ≤
      2 * (∫ x in rim d a w, J.ell U x) + J.joinError d w * faceArea d a +
        vol (rim d a w ∩ symmDiff U H) * J.size := by
  have h0 : ∀ x, J.ell H x = 0 := by
    rcases hh with rfl|rfl
    · exact J.ell_empty
    exact J.ell_full (by omega)
  have hop : IsOpen H := by rcases hh with rfl|rfl <;> simp
  simpa only [h0,integral_zero,add_zero,joinError] using J.join_integral hd hb ho hop hw ha

end HeatSum
end DrumShape
