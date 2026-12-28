-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Transport
public import DrumShape.Proofs.Angular
public import DrumShape.Proofs.Counting

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- A list of angular blocks in spectral order. The list of modes is
zero based. For positive rank n, the mode index n−1 belongs to [left n,right n).
Different blocks may have the same eigenvalue. -/
structure BallSpectrum (d : ℕ) where
  degree : ℕ → ℕ
  radial : ℕ → ℕ
  start : ℕ → ℕ → ℕ
  finish : ℕ → ℕ → ℕ
  slope : ℕ → ℝ
  mult : ℕ → ℕ
  mult_mono : Monotone mult
  contains : ∀ n, 1 ≤ n →
    start (degree n) (radial n) < n ∧ n ≤ finish (degree n) (radial n)
  previous : ∀ n, 1 ≤ n → ∀ k, k = start (degree n) (radial n) →
    1 ≤ k → finish (degree k) (radial k) = k
  eigen : ∀ n, 1 ≤ n → ∀ i ∈ Finset.Ico (start (degree n) (radial n))
      (finish (degree n) (radial n)), dirichletEig0 (ball d) i = dirichletEig (ball d) n
  simple_radial : ∀ n, 1 ≤ n → degree n = 0 →
    finish (degree n) (radial n) = start (degree n) (radial n) + 1
  indices : ∀ n, 1 ≤ n → (degree n : ℝ)^2 ≤ dirichletEig (ball d) n ∧
    (radial n : ℝ)^2 ≤ dirichletEig (ball d) n
  fraction : ∀ i, axisFraction d (slope i) ∈ Icc (0 : ℝ) 1
  isotropy : ∀ n, 1 ≤ n → ∑ i ∈ Finset.Ico (start (degree n) (radial n))
      (finish (degree n) (radial n)), slope i = 0
  branching : ∀ n, 1 ≤ n → 1 ≤ degree n → ∀ f : ℝ → ℝ,
    ∑ i ∈ Finset.Ico (start (degree n) (radial n)) (finish (degree n) (radial n)),
        f (axisFraction d (slope i)) =
      ∑ j ∈ Finset.range (degree n + 1), (mult j : ℝ) * f (directional d (degree n) j)

/-- Classical two-sided bounds from the leading Weyl asymptotic on the unit ball. -/
def BallWeyl (d : ℕ) : Prop :=
  ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    b * scale d N ≤ dirichletEig (ball d) N ∧ dirichletEig (ball d) N ≤ K * scale d N

namespace BallSpectrum
variable (S : BallSpectrum d)

def left (n : ℕ) := S.start (S.degree n) (S.radial n)
def right (n : ℕ) := S.finish (S.degree n) (S.radial n)
def block (n : ℕ) := Finset.Ico (S.left n) (S.right n)
def depth (n : ℕ) := margin (S.left n) (S.right n) n

theorem abs_slope (hd : 3 ≤ d) (i : ℕ) : |S.slope i| ≤ 1 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have ⟨hl,hr⟩ := S.fraction i
  unfold axisFraction at hl hr
  rw [le_div_iff₀ hp, zero_mul] at hl
  rw [div_le_iff₀ hp, one_mul] at hr
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)-1 by linarith)
    linarith
  · apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)-1 by linarith)
    linarith

def variance (d : ℕ) := (1 / (4 * (d : ℝ)^2))^2 / (16 * (d:ℝ))

theorem variance_pos (hd : 3 ≤ d) : 0 < variance d := by
  have : 0 < d := by omega
  unfold variance
  positivity

theorem square_mass (hd : 3 ≤ d) (n : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ S.degree n) :
    variance d * (S.block n).card ≤ ∑ i ∈ S.block n, (S.slope i)^2 := by
  let f := fun p : ℝ => (((d:ℝ) * p - 1) / ((d:ℝ)-1))^2
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hp' : 0 < (d:ℝ)-1 := by linarith
  have h1 (a : ℝ) : f (axisFraction d a) = a^2 := by
    unfold f axisFraction
    field_simp
    <;> ring
  have h2 (j : ℕ) : f (directional d (S.degree n) j) = (angular d (S.degree n) j)^2 := by
    rw [angular_eq hd' (by exact_mod_cast hl)]
  have hsize : ((S.block n).card : ℝ) =
      ∑ j ∈ Finset.range (S.degree n+1), (S.mult j:ℝ) := by
    simpa [block,left,right] using S.branching n hn hl (fun _ => 1)
  have heq := S.branching n hn hl f
  simp only [h1,h2] at heq
  rw [hsize, show (∑ i ∈ S.block n, (S.slope i)^2) = _ from heq]
  refine le_trans (le_of_eq ?_) (angular_mass hd hl S.mult S.mult_mono)
  unfold variance
  ring

theorem full_trace_zero (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (S.left n), dirichletEig0 (ball d) i * S.slope i = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : S.left n = 0
    · simp [hp]
    let k := S.left n
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hp
    have hkn : k < n := (S.contains n hn).1
    have he : S.right k = S.left n := S.previous n hn k rfl hk
    have hl : S.left k ≤ S.left n := (S.contains k hk).1.le
    rw [sum_split hl, ih k hkn hk, zero_add]
    rw [← he]
    calc
      _ = ∑ i ∈ S.block k, dirichletEig (ball d) k * S.slope i :=
        Finset.sum_congr rfl fun i hi => by rw [S.eigen k hk i hi]
      _ = 0 := by
        rw [← Finset.mul_sum, show ∑ i ∈ S.block k, S.slope i = 0 from S.isotropy k hk, mul_zero]

end BallSpectrum
end DrumShape
