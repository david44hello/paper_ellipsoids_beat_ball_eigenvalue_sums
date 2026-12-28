-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

private theorem choose_mono_top {a b k : ℕ} (h : a ≤ b) :
    a.choose k ≤ b.choose k := by
  exact Nat.choose_le_choose k h

theorem branch_mono (d : ℕ) : Monotone (branchMultiplicity d) := by
  intro a b hab
  unfold branchMultiplicity
  apply Nat.add_le_add
  · apply choose_mono_top
    omega
  · by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      rw [ite_eq_right ha, ite_eq_right hb]
      apply choose_mono_top
      omega

private theorem sum_choose_add (k l : ℕ) :
    (∑ j ∈ Finset.range (l + 1), (j + k).choose k) =
      (l + k + 1).choose (k + 1) := by
  induction l with
  | zero =>
      simp
  | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using
        (Nat.choose_succ_succ (l + k + 1) k).symm

private theorem sum_previous_choose (k l : ℕ) :
    (∑ j ∈ Finset.range (l + 1),
      if j = 0 then 0 else (j - 1 + k).choose k) =
      ∑ j ∈ Finset.range l, (j + k).choose k := by
  induction l with
  | zero =>
      simp
  | succ l ih =>
      calc
        (∑ j ∈ Finset.range (l + 1 + 1),
            if j = 0 then 0 else (j - 1 + k).choose k) =
            (∑ j ∈ Finset.range (l + 1),
              if j = 0 then 0 else (j - 1 + k).choose k) +
                (l + k).choose k := by
                  rw [Finset.sum_range_succ]
                  simp
        _ = (∑ j ∈ Finset.range l, (j + k).choose k) +
              (l + k).choose k := by
                rw [ih]
        _ = ∑ j ∈ Finset.range (l + 1), (j + k).choose k := by
              rw [Finset.sum_range_succ]

private theorem sum_multiplicity (k l : ℕ) :
    (∑ j ∈ Finset.range (l + 1),
      ((j + k).choose k +
        if j = 0 then 0 else (j - 1 + k).choose k)) =
      (l + (k + 1)).choose (k + 1) +
        if l = 0 then 0 else (l - 1 + (k + 1)).choose (k + 1) := by
  rw [Finset.sum_add_distrib, sum_choose_add, sum_previous_choose]
  cases l with
  | zero =>
      simp
  | succ l =>
      rw [sum_choose_add]
      simp [Nat.add_assoc]

theorem sum_branch (hd : 3 ≤ d) (l : ℕ) :
    (∑ j ∈ Finset.range (l+1), branchMultiplicity d j) =
      branchMultiplicity (d+1) l := by
  have hk : d + 1 - 3 = (d - 3) + 1 := by omega
  simpa only [branchMultiplicity, hk] using
    (sum_multiplicity (d - 3) l)

private theorem branch_increment (hd : 3 ≤ d) (l : ℕ) :
    branchMultiplicity (d + 1) (l + 1) =
      branchMultiplicity (d + 1) l + branchMultiplicity d (l + 1) := by
  rw [← sum_branch hd (l + 1)]
  rw [Finset.sum_range_succ, sum_branch hd l]

private theorem branch_three (j : ℕ) :
    branchMultiplicity 3 j = if j = 0 then 1 else 2 := by
  by_cases hj : j = 0 <;> simp [branchMultiplicity, hj]

end DrumShape
