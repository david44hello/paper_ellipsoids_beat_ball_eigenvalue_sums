-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CubeShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {n : ℕ} {a : ℝ}

def cellCenter (a : ℝ) (j : Fin d → Fin n) : Euc d :=
  WithLp.toLp 2 (fun i => a * (2 * ((j i).val : ℝ) + 1 - n))

theorem center_inner (ha : 0 < a) (hn : 1 ≤ n) (j : Fin d → Fin n) :
    gauge (cellCenter a j) ≤ ((n:ℝ) - 1) * a := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  change ‖(fun i : Fin d => a * (2 * ((j i).val : ℝ) + 1 - (n : ℝ)))‖ ≤
    ((n : ℝ) - 1) * a
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (sub_nonneg.mpr hn') ha.le)).2
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hi0 : (0 : ℝ) ≤ ((j i).val : ℝ) := Nat.cast_nonneg _
  have hi : ((j i).val : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (j i).isLt)
  have hmul0 := mul_nonneg ha.le hi0
  have hmul1 := mul_nonneg ha.le (sub_nonneg.mpr hi)
  constructor <;> nlinarith

theorem center_apart (ha : 0 < a) (j k : Fin d → Fin n) (hj : j ≠ k) :
    2*a ≤ gauge (cellCenter a j - cellCenter a k) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
    by_contra h
    apply hj
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  have hval : (j i).val ≠ (k i).val := by
    intro h
    exact hi (Fin.val_injective h)
  have hsep :
      (1 : ℝ) ≤ |((j i).val : ℝ) - ((k i).val : ℝ)| := by
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h : ((j i).val : ℝ) + 1 ≤ ((k i).val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos
        (by linarith : ((j i).val : ℝ) - ((k i).val : ℝ) ≤ 0)]
      linarith
    · have h : ((k i).val : ℝ) + 1 ≤ ((j i).val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg
        (by linarith : 0 ≤ ((j i).val : ℝ) - ((k i).val : ℝ))]
      linarith
  have hcoord :
      ‖a * (2 * ((j i).val : ℝ) + 1 - (n : ℝ)) -
        a * (2 * ((k i).val : ℝ) + 1 - (n : ℝ))‖ ≤
        gauge (cellCenter a j - cellCenter a k) :=
    norm_le_pi_norm (WithLp.ofLp (cellCenter a j - cellCenter a k)) i
  rw [Real.norm_eq_abs] at hcoord
  have hident :
      a * (2 * ((j i).val : ℝ) + 1 - (n : ℝ)) -
        a * (2 * ((k i).val : ℝ) + 1 - (n : ℝ)) =
      (2 * a) * (((j i).val : ℝ) - ((k i).val : ℝ)) := by
    ring
  rw [hident, abs_mul, abs_of_pos (by positivity : 0 < 2 * a)] at hcoord
  calc
    2 * a = (2 * a) * 1 := (mul_one _).symm
    _ ≤ (2 * a) * |((j i).val : ℝ) - ((k i).val : ℝ)| :=
      mul_le_mul_of_nonneg_left hsep (by positivity)
    _ ≤ gauge (cellCenter a j - cellCenter a k) := hcoord

end DrumShape
