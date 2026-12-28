-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Angular

@[expose] public noncomputable section
namespace DrumShape

/-- A multiplication recurrence for functions with algebraic coefficient functionals. -/
structure Recurrence (α : ℝ) where
  P : ℕ → ℝ → ℝ
  dual : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ
  orthogonal : ∀ k l, dual k (P l) = if k = l then 1 else 0
  mul : ∀ k, (fun x => x * P k x) = P (k+1) + betaG α k • P (k-1)

def timesX : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := x * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

theorem twiceX {α : ℝ} (R : Recurrence α) (k : ℕ) :
    R.dual k (timesX (timesX (R.P k))) = betaG α (k+1) + betaG α k := by
  have hx (l : ℕ) : timesX (R.P l) = R.P (l+1) + betaG α l • R.P (l-1) := R.mul l
  rw [hx k, map_add, map_smul, hx (k+1), hx (k-1)]
  simp only [map_add, map_smul, R.orthogonal, smul_eq_mul]
  cases k with
  | zero => simp [betaG]
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.succ_sub_one]
    simp [show k+1 ≠ k-1 by omega, show k+1 ≠ k+1+1+1 by omega]

theorem gegenbauer_value {d l j : ℕ} (hj : j ≤ l) :
    betaG ((j:ℝ) + ((d:ℝ) - 2)/2) (l-j+1) +
    betaG ((j:ℝ) + ((d:ℝ) - 2)/2) (l-j) = directional d l j := by
  unfold betaG directional
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hj]
  congr 1 <;> congr 1 <;> ring

/-- The squared directional fraction follows from the classical
three-term recurrence, without any hypothesis on the block variance. -/
theorem second_moment {d l j : ℕ} (hj : j ≤ l)
    (R : Recurrence ((j:ℝ) + ((d:ℝ) - 2)/2)) :
    R.dual (l-j) (fun x => x^2 * R.P (l-j) x) = directional d l j := by
  rw [show (fun x => x^2 * R.P (l-j) x) = timesX (timesX (R.P (l-j))) by
    ext x
    change x^2 * R.P (l-j) x = x * (x * R.P (l-j) x)
    ring]
  exact (twiceX R _).trans (gegenbauer_value hj)

end DrumShape
