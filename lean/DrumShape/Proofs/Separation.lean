-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Rank
public import DrumShape.Proofs.Gegenbauer

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Real separated modes. The input table gives the indicated eigenvalue identities and root bounds. The coordinate moments satisfy the stated numerical identities and inequalities. -/
structure Separation (d : ℕ) [NeZero d] where
  degree : ℕ → ℕ
  radial : ℕ → ℕ
  start : ℕ → ℕ → ℕ
  finish : ℕ → ℕ → ℕ
  mult : ℕ → ℕ
  mult_mono : Monotone mult
  contains : ∀ n, 1 ≤ n →
    start (degree n) (radial n) < n ∧ n ≤ finish (degree n) (radial n)
  previous : ∀ n, 1 ≤ n → ∀ k, k = start (degree n) (radial n) →
    1 ≤ k → finish (degree k) (radial k) = k
  simple_radial : ∀ n, 1 ≤ n → degree n = 0 →
    finish (degree n) (radial n) = start (degree n) (radial n) + 1
  root : ℝ → ℕ → ℝ
  first : ∀ ν : ℝ, 1/2 ≤ ν → ν < root ν 0
  spacing : ∀ ν : ℝ, 1/2 ≤ ν → ∀ q, Real.pi ≤ root ν (q+1) - root ν q
  eigen : ∀ n, 1 ≤ n → ∀ i ∈ Finset.Ico (start (degree n) (radial n))
      (finish (degree n) (radial n)),
    dirichletEig0 (ball d) i = root (degree n + ((d:ℝ)-2)/2) (radial n) ^ 2
  moment : ℕ → Fin d → ℝ
  nonneg : ∀ i k, 0 ≤ moment i k
  unit : ∀ i, ∑ k, moment i k = 1
  symmetry : ∀ n, 1 ≤ n → ∀ k : Fin d,
    ∑ i ∈ Finset.Ico (start (degree n) (radial n)) (finish (degree n) (radial n)),
      moment i k =
    ∑ i ∈ Finset.Ico (start (degree n) (radial n)) (finish (degree n) (radial n)),
      moment i 0
  ultraspherical : ∀ j : ℕ, Recurrence ((j:ℝ) + ((d:ℝ)-2)/2)
  decomposition : ∀ n, 1 ≤ n → 1 ≤ degree n → ∀ f : ℝ → ℝ,
    ∑ i ∈ Finset.Ico (start (degree n) (radial n)) (finish (degree n) (radial n)),
        f (moment i 0) =
      ∑ j ∈ Finset.range (degree n + 1), (mult j : ℝ) *
        f ((ultraspherical j).dual (degree n-j) (fun x => x^2 * (ultraspherical j).P (degree n-j) x))

namespace Separation
variable [NeZero d] (S : Separation d)

def interval (n : ℕ) := Finset.Ico (S.start (S.degree n) (S.radial n))
  (S.finish (S.degree n) (S.radial n))

def anisotropy (i : ℕ) := ((d:ℝ) * S.moment i 0 - 1) / ((d:ℝ)-1)

theorem fraction_identity (hd : 3 ≤ d) (i : ℕ) :
    axisFraction d (S.anisotropy i) = S.moment i 0 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h : 0 < (d:ℝ)-1 := by linarith
  have h' : 0 < (d:ℝ) := by linarith
  unfold axisFraction anisotropy
  field_simp
  <;> ring

theorem root_bound {ν : ℝ} (hν : 1/2 ≤ ν) (q : ℕ) :
    ν + q ≤ S.root ν q := by
  induction q with
  | zero => simpa using (S.first ν hν).le
  | succ q ih =>
    push_cast
    linarith [S.spacing ν hν q,Real.pi_gt_three]

theorem level (n : ℕ) (hn : 1 ≤ n) :
    dirichletEig (ball d) n = S.root (S.degree n + ((d:ℝ)-2)/2) (S.radial n) ^ 2 := by
  obtain ⟨hl,hu⟩ := S.contains n hn
  exact S.eigen n hn (n-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

theorem moment_trace (n : ℕ) (hn : 1 ≤ n) :
    (d:ℝ) * (∑ i ∈ S.interval n, S.moment i 0) = (S.interval n).card := by
  calc
    _ = ∑ _k : Fin d, ∑ i ∈ S.interval n, S.moment i 0 := by simp
    _ = ∑ k : Fin d, ∑ i ∈ S.interval n, S.moment i k :=
      Finset.sum_congr rfl fun k _ => (S.symmetry n hn k).symm
    _ = _ := by rw [Finset.sum_comm]; simp [S.unit]

def toSpectrum (hd : 3 ≤ d) : BallSpectrum d where
  degree := S.degree
  radial := S.radial
  start := S.start
  finish := S.finish
  mult := S.mult
  mult_mono := S.mult_mono
  contains := S.contains
  previous := S.previous
  simple_radial := S.simple_radial
  eigen n hn i hi := (S.eigen n hn i hi).trans (S.level n hn).symm
  slope := S.anisotropy
  indices := by
    intro n hn
    rw [S.level n hn]
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hν : (1:ℝ)/2 ≤ S.degree n + ((d:ℝ)-2)/2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (S.degree n)]
    have hb := S.root_bound hν (S.radial n)
    constructor
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (S.radial n)]) 2
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  fraction := by
    intro i
    rw [S.fraction_identity hd i]
    exact ⟨S.nonneg i 0, (Finset.single_le_sum
      (fun k _ => S.nonneg i k) (Finset.mem_univ 0)).trans_eq (S.unit i)⟩
  isotropy := by
    intro n hn
    change ∑ i ∈ S.interval n, S.anisotropy i = 0
    unfold anisotropy
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, S.moment_trace n hn]
    simp
  branching := by
    intro n hn hl f
    simp only [S.fraction_identity hd]
    rw [S.decomposition n hn hl f]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [second_moment (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

end Separation
end DrumShape
