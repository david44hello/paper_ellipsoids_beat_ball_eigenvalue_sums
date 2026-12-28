-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Core
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ}

/-- The strict count used only for the lower count bound. -/
def strictCount (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {j : ℕ | dirichletEig0 U j < E}

def countGap (U : Set (Euc d)) (E : ℝ) : ℝ :=
  weylConst 0 d * vol U * E ^ ((d : ℝ) / 2) - dirichletCount U E

/-- Total mass, support and positive-parameter resolvent identities.
For a finite-volume open set the intended measure comes from the constant one vector. -/
def Resolves (U : Set (Euc d)) (μ : Measure ℝ) : Prop :=
  μ Set.univ = volume U ∧ μ (Set.Iio 0) = 0 ∧
  ∀ s : ℝ, 0 < s → vol U - loss U s = ∫ z, (1 + s * z)⁻¹ ∂μ

/-- Heat-content loss from the scalar spectral measure of the constant vector.
Here the spectral theorem and uniqueness of the Stieltjes transform identify the measure. -/
def contentLoss (U : Set (Euc d)) (t : ℝ) : ℝ :=
  vol U - ∫ z, Real.exp (-t * z) ∂(Classical.epsilon (Resolves U))

def countConstant (d : ℕ) : ℝ :=
  12 + 32 * Real.sqrt (2 * (d : ℝ) / (d + 2))

def shiftGap (U : Set (Euc d)) (q : Euc d) : ℝ :=
  vol ((U \ translateSet U q) ∪ (translateSet U q \ U))

def transverseGap (U : Set (Euc d)) (e : Euc d) (E : ℝ) : ℝ :=
  sSup (shiftGap U '' {q | ⟪q, e⟫ = 0 ∧ ‖q‖ ≤ (Real.sqrt E)⁻¹})

/-- The dimension-free chord integral, with x = 2√u. -/
def chord (u : ℝ) : ℝ :=
  let x := 2 * Real.sqrt u
  3 / 4 * ∫ r in (0 : ℝ)..min 2 x,
    (r * (x - r) / x) * (2 - r * (x - r) / (2 + x - 2 * r))

def betaWeight (a w : ℝ) : ℝ :=
  w ^ ((3 : ℝ) / 2) * (1 - w) ^ ((a - 3) / 2)

def multiplier (a δ : ℝ) : ℝ :=
  1 - if a = 1 then chord (δ ^ 2 / 4)
  else (∫ w in (0 : ℝ)..1, chord (δ ^ 2 / (4 * w)) * betaWeight a w) /
    (∫ w in (0 : ℝ)..1, betaWeight a w)

def eta (U : Set (Euc d)) (N : ℝ) : ℝ :=
  loss U (((d : ℝ) + 2) / (12 * predict U (16 * N))) / (64 * vol U)

def Gain (U : Set (Euc d)) (η : ℝ) (j : ℕ) : Prop :=
  predict U (j * (1 + η)) < dirichletEig U j ∧
  ∀ E ∈ Set.Icc (predict U j) (predict U (j * (1 + η))), ∀ σ : ℝ, 0 ≤ σ →
    0 < freq U 1 (Real.sqrt E) / 17 ∧
    freq U 1 (Real.sqrt E) / 17 ≤ freq U σ (Real.sqrt E) ∧
    riesz U σ E < discrete U σ E

end Drum
end
