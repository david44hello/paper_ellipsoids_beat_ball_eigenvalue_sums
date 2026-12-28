-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Separation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Logarithms of the diagonal entries of the inverse deformation. -/
def logAxis (d : ℕ) (t : ℝ) (k : Fin d) : ℝ :=
  if k.val = 0 then -t else t / ((d:ℝ)-1)

theorem isOpen_diagonal (a : Fin d → ℝ) : IsOpen (diagonalDomain a) := by
  apply isOpen_lt _ continuous_const
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (EuclideanSpace.proj k).continuous).pow 2

theorem origin_diagonal (a : Fin d → ℝ) : (0:Euc d) ∈ diagonalDomain a := by
  simp [diagonalDomain]

variable [NeZero d]

theorem logAxis_formula (t : ℝ) (k : Fin d) :
    logAxis d t k = if k = 0 then -t else t / ((d:ℝ)-1) := by
  have he : k.val = 0 ↔ k = 0 := by
    constructor
    · intro h
      exact Fin.ext (h.trans (Fin.val_zero (n := d)).symm)
    · rintro rfl; simp
  simp only [logAxis,he]

theorem logAxis_sum (hd : 3 ≤ d) (t : ℝ) : ∑ k, logAxis d t k = 0 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h : 0 < (d:ℝ)-1 := by linarith
  let b := t / ((d:ℝ)-1)
  have hx (k : Fin d) : logAxis d t k = b + (if k = 0 then -t-b else 0) := by
    rw [logAxis_formula]
    split_ifs <;> unfold b <;> ring
  simp only [hx, Finset.sum_add_distrib]
  simp [b]
  <;> field_simp
  <;> ring

theorem logAxis_det (hd : 3 ≤ d) (t : ℝ) : ∏ k, Real.exp (logAxis d t k) = 1 := by
  rw [← Real.exp_sum, logAxis_sum hd, Real.exp_zero]

namespace Separation
variable (S : Separation d)

/-- For any `Separation`, the ball eigenvalue at `i` times `S.moment i k`. For `SeparatedData.data`,
`dirichlet_share` under `Rellich` identifies this with the Dirichlet energy of mode `i` in direction `k`. -/
def component (i : ℕ) (k : Fin d) : ℝ := dirichletEig0 (ball d) i * S.moment i k

theorem diagonal_energy (hd : 3 ≤ d) (t : ℝ) (i : ℕ) :
    ∑ k, Real.exp (2 * logAxis d t k) * S.component i k =
    dirichletEig0 (ball d) i * energyFactor d ((S.toSpectrum hd).slope i) t := by
  let b := Real.exp (2*t/((d:ℝ)-1))
  let a := Real.exp (-2*t)
  have hx (k : Fin d) :
      Real.exp (2 * logAxis d t k) * S.component i k =
        dirichletEig0 (ball d) i * (b * S.moment i k +
          if k = 0 then (a-b) * S.moment i 0 else 0) := by
    rw [logAxis_formula]
    by_cases hk : k = 0
    · subst k
      simp [a,b,component, mul_neg,neg_mul]
      <;> ring
    · simp [b,component,hk,← mul_div_assoc]
      <;> ring
  simp only [hx, ← Finset.mul_sum, Finset.sum_add_distrib, S.unit]
  change _ = _ * energyFactor d (S.anisotropy i) t
  unfold energyFactor
  rw [S.fraction_identity hd i]
  congr 1
  simp [a,b]
  <;> ring

/-- Form spectral theorem in linear coordinates. For the diagonal
coordinate change, the quadratic form is the sum of the coordinate
energies with their squared inverse lengths as multipliers. -/
def DiagonalExpansion : Prop :=
  ∀ a : Fin d → ℝ, ∏ k, Real.exp (a k) = 1 →
    Nonempty (ExpansionMatrix (dirichletEig0 (diagonalDomain a))
      (fun i => ∑ k, Real.exp (2 * a k) * S.component i k))

theorem transport (hd : 3 ≤ d) (h : S.DiagonalExpansion) :
    (S.toSpectrum hd).TransportLaw := by
  intro t _ _
  constructor
  · exact dirichletEig0_mono (by omega) (isOpen_diagonal (logAxis d t))
      ⟨0,origin_diagonal _⟩
  · have hM := h (logAxis d t) (logAxis_det hd t)
    simp_rw [S.diagonal_energy hd] at hM
    exact hM

theorem rank (hd : 3 ≤ d) (h : S.DiagonalExpansion) (hW : BallWeyl d) :
    RankConclusion d :=
  (S.toSpectrum hd).theorem_1_1 hd (S.transport hd h) hW

end Separation
end DrumShape
