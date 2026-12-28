-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.ModelBounds

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

private lemma affine_gaussian_absorb {r A B w : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 1 ≤ w) :
    Real.exp (-r * w ^ 2) * (A + B * w) ≤
      (A + B / (r / 2)) * Real.exp (-(r / 2) * w ^ 2) := by
  have hs : 0 < r / 2 := by linarith
  have hw2 : w ≤ w ^ 2 := by
    nlinarith [sq_nonneg (w - 1)]
  have ht : 0 ≤ (r / 2) * w ^ 2 :=
    mul_nonneg hs.le (sq_nonneg w)
  have hE : 1 ≤ Real.exp ((r / 2) * w ^ 2) := by
    have hexp := Real.add_one_le_exp ((r / 2) * w ^ 2)
    linarith
  have hwE : w ≤ Real.exp ((r / 2) * w ^ 2) / (r / 2) := by
    apply (le_div_iff₀ hs).2
    have hmul := mul_le_mul_of_nonneg_left hw2 hs.le
    have hexp := Real.add_one_le_exp ((r / 2) * w ^ 2)
    nlinarith only [hmul, hexp]
  have hab :
      A + B * w ≤
        (A + B / (r / 2)) * Real.exp ((r / 2) * w ^ 2) := by
    calc
      A + B * w ≤
          A * Real.exp ((r / 2) * w ^ 2) +
            B * (Real.exp ((r / 2) * w ^ 2) / (r / 2)) := by
        exact add_le_add
          (by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hE hA)
          (mul_le_mul_of_nonneg_left hwE hB)
      _ = (A + B / (r / 2)) * Real.exp ((r / 2) * w ^ 2) := by
        ring
  have hexp :
      Real.exp (-r * w ^ 2) * Real.exp ((r / 2) * w ^ 2) =
        Real.exp (-(r / 2) * w ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-r * w ^ 2) * (A + B * w) ≤
        Real.exp (-r * w ^ 2) *
          ((A + B / (r / 2)) * Real.exp ((r / 2) * w ^ 2)) :=
      mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
    _ = (A + B / (r / 2)) *
        (Real.exp (-r * w ^ 2) * Real.exp ((r / 2) * w ^ 2)) := by
      ring
    _ = (A + B / (r / 2)) * Real.exp (-(r / 2) * w ^ 2) := by
      rw [hexp]

theorem HeatSum.common_decay (J : HeatSum) (hd : 2 ≤ d) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ ∀ w : ℝ, 1 ≤ w →
      C * Real.exp (-c*w^2) + J.joinError d w ≤ D * Real.exp (-q*w^2) ∧
      J.tail d w * gaussianDepthK d J.decay + J.joinError d w ≤ D * Real.exp (-q*w^2) := by
  have hdec : 0 < J.decay := J.decay_pos
  have hhalf : 0 < J.decay / 2 := by linarith
  have hK : 0 < gaussianDepthK d J.decay :=
    gaussianDepthK_pos hd hdec
  have hP : 0 < J.prefactor d := J.prefactor_pos d
  have hB : 0 ≤ 10 * (d : ℝ) := by positivity
  let M : ℝ :=
    J.prefactor d *
      (2 * gaussianDepthK d J.decay +
        (10 * (d : ℝ)) / (J.decay / 2))
  have hM : 0 < M := by
    dsimp only [M]
    exact mul_pos hP
      (add_pos_of_pos_of_nonneg
        (mul_pos (by norm_num) hK)
        (div_nonneg hB hhalf.le))
  refine ⟨C + M, min c (J.decay / 2), add_pos hC hM,
    lt_min hc hhalf, ?_⟩
  intro w hw
  have hraw := affine_gaussian_absorb
    (r := J.decay) (A := 2 * gaussianDepthK d J.decay)
    (B := 10 * (d : ℝ)) (w := w)
    hdec (by positivity) hB hw
  have hboth :
      J.tail d w * gaussianDepthK d J.decay + J.joinError d w ≤
        M * Real.exp (-(J.decay / 2) * w ^ 2) := by
    calc
      J.tail d w * gaussianDepthK d J.decay + J.joinError d w =
          J.prefactor d *
            (Real.exp (-J.decay * w ^ 2) *
              (2 * gaussianDepthK d J.decay + (10 * (d : ℝ)) * w)) := by
        unfold HeatSum.joinError HeatSum.tail
        ring
      _ ≤ J.prefactor d *
          ((2 * gaussianDepthK d J.decay +
              (10 * (d : ℝ)) / (J.decay / 2)) *
            Real.exp (-(J.decay / 2) * w ^ 2)) :=
        mul_le_mul_of_nonneg_left hraw hP.le
      _ = M * Real.exp (-(J.decay / 2) * w ^ 2) := by
        dsimp only [M]
        ring
  have hcmpc :
      Real.exp (-c * w ^ 2) ≤
        Real.exp (-(min c (J.decay / 2)) * w ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left c (J.decay / 2))) (sq_nonneg w)
  have hcmph :
      Real.exp (-(J.decay / 2) * w ^ 2) ≤
        Real.exp (-(min c (J.decay / 2)) * w ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right c (J.decay / 2))) (sq_nonneg w)
  have hboth' :
      J.tail d w * gaussianDepthK d J.decay + J.joinError d w ≤
        M * Real.exp (-(min c (J.decay / 2)) * w ^ 2) :=
    hboth.trans (mul_le_mul_of_nonneg_left hcmph hM.le)
  have hjoin :
      J.joinError d w ≤
        M * Real.exp (-(min c (J.decay / 2)) * w ^ 2) := by
    have hnonneg : 0 ≤ J.tail d w * gaussianDepthK d J.decay :=
      mul_nonneg (J.tail_pos d w).le hK.le
    linarith only [hboth', hnonneg]
  constructor
  · calc
      C * Real.exp (-c * w ^ 2) + J.joinError d w ≤
          C * Real.exp (-(min c (J.decay / 2)) * w ^ 2) +
            M * Real.exp (-(min c (J.decay / 2)) * w ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hcmpc hC.le) hjoin
      _ = (C + M) * Real.exp (-(min c (J.decay / 2)) * w ^ 2) := by
        ring
  · calc
      J.tail d w * gaussianDepthK d J.decay + J.joinError d w ≤
          M * Real.exp (-(min c (J.decay / 2)) * w ^ 2) := hboth'
      _ ≤ (C + M) * Real.exp (-(min c (J.decay / 2)) * w ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end DrumShape
