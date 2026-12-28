-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Dirichlet eigenvalue sums and optimal shapes

Eight comparison statements cover nine results of version 2.
All outside results are explicit hypotheses. The definitions below specify the
functionals, analytic inputs and conclusions. The solutions are in the library.
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Classical Real Asymptotics
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace Drum
variable {d : ℕ}
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤
def volRadius {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (vol U / unitBallVol d) ^ (1 / (d : ℝ))
def equalVolBall {d : ℕ} (U : Set (Euc d)) : Set (Euc d) :=
  Metric.ball (0 : Euc d) (volRadius U)
def weylConst (γ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + γ + (m : ℝ) / 2))
def translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) : Set (Euc d) :=
  {x : Euc d | x - y ∈ U}
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}
def pd {d : ℕ} (i : Fin d) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)
def gradSq {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2
def mass {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, (u x) ^ 2
def energy {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, gradSq u x
def testFunctions {d : ℕ} (U : Set (Euc d)) : Submodule ℝ (Euc d → ℝ) where
  carrier := {u | ContDiff ℝ (∞ : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero,
    Eq.substr (p := fun s => s ⊆ U) (tsupport_zero (X := Euc d) (α := ℝ)) (Set.empty_subset U)⟩
  add_mem' := fun ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩ =>
    ⟨hu1.add hv1, hu2.add hv2, (tsupport_add _ _).trans (Set.union_subset hu3 hv3)⟩
  smul_mem' := fun c _ ⟨hu1, hu2, hu3⟩ =>
    ⟨contDiff_const.smul hu1, hu2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hu3⟩
def dirichletEig0 {d : ℕ} (U : Set (Euc d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}
def dirichletEig {d : ℕ} (U : Set (Euc d)) (n : ℕ) : ℝ :=
  dirichletEig0 U (n - 1)
def dirichletCount {d : ℕ} (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k : ℕ | dirichletEig0 U k ≤ E}
def rieszMean {d : ℕ} (γ : ℝ) (U : Set (Euc d)) (z : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, (max (z - dirichletEig0 U k) 0) ^ γ
def heatTrace {d : ℕ} (U : Set (Euc d)) (t : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, Real.exp (-t * dirichletEig0 U k)
def riesz (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  if σ = 0 then dirichletCount U E else rieszMean σ U E
def predict (U : Set (Euc d)) (x : ℝ) : ℝ :=
  (x / (weylConst 0 d * vol U)) ^ ((2 : ℝ) / d)
def discrete (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  if σ = 0 then (Set.ncard {j : ℕ | 1 ≤ j ∧ predict U j ≤ E} : ℝ)
  else ∑' j : ℕ, (max (E - predict U ((j : ℝ) + 1)) 0) ^ σ
def deficit (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  vol U - riesz U σ E / (weylConst σ d * E ^ ((d : ℝ) / 2 + σ))
def freq (U : Set (Euc d)) (σ k : ℝ) : ℝ :=
  vol U - riesz U σ (k ^ 2) / (weylConst σ d * k ^ ((d : ℝ) + 2 * σ))
def timeScale (d : ℕ) (σ k : ℝ) : ℝ := ((d : ℝ) + 2 * σ) / (12 * k ^ 2)
def cost (U : Set (Euc d)) (s : ℝ) (v : Euc d → ℝ) : ℝ :=
  (∫ x in U, (1 - v x) ^ 2) + s * energy v
def loss (U : Set (Euc d)) (s : ℝ) : ℝ :=
  sInf (cost U s '' (testFunctions U : Set (Euc d → ℝ)))
def traceLoss (U : Set (Euc d)) (t : ℝ) : ℝ :=
  vol U - (4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t
def Blocks (lo hi width total : ℝ) (good : ℕ → Prop) : Prop :=
  ∃ family : Finset (Finset ℕ),
    (∀ block ∈ family, ∃ a b : ℕ, a ≤ b ∧ block = Finset.Icc a b ∧
      lo ≤ a ∧ (b : ℝ) ≤ hi ∧ width ≤ block.card ∧ ∀ j ∈ block, good j) ∧
    (∀ s ∈ family, ∀ t ∈ family, s ≠ t → Disjoint s t) ∧
    total ≤ (family.biUnion id).card
end Drum
open Drum
namespace DrumShape
variable {d : ℕ}
def ball (d : ℕ) := Metric.ball (0 : Euc d) 1
def ellipsoid (d : ℕ) (t : ℝ) : Set (Euc d) :=
  {x | ∑ i : Fin d, (Real.exp (if i.val = 0 then -t else t / ((d : ℝ) - 1)) * x i)^2 < 1}
def sumEig (U : Set (Euc d)) (n : ℕ) := ∑ k ∈ Finset.range n, dirichletEig0 U k
def Regular (U : Set (Euc d)) (E : ℝ) : Prop := ∀ k, dirichletEig0 U k ≠ E
def normalizedBall (d : ℕ) : Set (Euc d) :=
  Metric.ball 0 (unitBallVol d ^ (-(1 : ℝ) / d))
def divergence (φ : Euc d → Euc d) (x : Euc d) : ℝ :=
  ∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) i
def perimeter (U : Set (Euc d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : Euc d → Euc d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in U, divergence φ.val x)
def distanceToBall (U B : Set (Euc d)) : ℝ≥0∞ :=
  ⨅ y, volume (symmDiff U (translateSet B y))
def asymmetry (U : Set (Euc d)) : ℝ :=
  (distanceToBall U (equalVolBall U)).toReal / vol U
def scaled (R : ℝ) (U : Set (Euc d)) := dilateSet R⁻¹ U
def localLimit (F : ℕ → Set (Euc d)) (A : Set (Euc d)) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun i => volume (symmDiff (F i) A ∩ Metric.ball 0 r)) atTop (𝓝 0)
def surfacePower (d : ℕ) (γ : ℝ) := (d : ℝ) / 2 + γ - 1 / 2
def excess (γ : ℝ) (U : Set (Euc d)) := weylConst γ d * vol U - riesz U γ 1
def optimum (d : ℕ) (γ E : ℝ) : ℝ :=
  sSup {x | ∃ U : Set (Euc d), IsOpen U ∧ volume U = 1 ∧ x = riesz U γ E}
def normalizedRiesz (U : Set (Euc d)) (σ : ℝ) := riesz U σ 1 / (weylConst σ d * vol U)
inductive Family where
  | unrestricted
  | stacks
def Admissible (family : Family) (U : Set (Euc d)) : Prop :=
  IsFiniteVolOpen U ∧ match family with
  | .unrestricted => True
  | .stacks => Bornology.IsBounded U ∧
      ∀ᵐ h : ℝ ∂volume, Convex ℝ {x ∈ U | ∀ i : Fin d, i.val = 0 → x i = h}
def bestRatio (d : ℕ) (family : Family) (σ : ℝ) : ℝ :=
  sSup {z | ∃ U : Set (Euc d), Admissible family U ∧ z = normalizedRiesz U σ}
def critical (d : ℕ) (family : Family) : ℝ :=
  sInf {σ | 0 ≤ σ ∧ bestRatio d family σ = 1}
def cubeAt (z : Euc d) (a : ℝ) : Set (Euc d) := {x | ∀ i, |x i - z i| < a}
def surfaceRatio (σ : ℝ) (d : ℕ) : ℝ := weylConst σ (d - 1) / (4 * weylConst σ d)
def boundaryShift (U : Set (Euc d)) (y : ℝ) : ℝ :=
  surfaceRatio 0 d * (perimeter (equalVolBall U)).toReal / (vol U * Real.sqrt (predict U y))
def improved (ε : ℝ) (U : Set (Euc d)) (j : ℕ) : ℝ :=
  predict U (j * (1 + (1 - ε) * boundaryShift U j))
def improvedRank (ε : ℝ) (U : Set (Euc d)) (j : ℕ) : Prop :=
  improved ε U j < dirichletEig U j ∧
  ∀ t ∈ Icc (predict U j) (improved ε U j),
    (∀ σ : ℝ, 0 ≤ σ → riesz U σ t < discrete U σ t) ∧
    ∀ σ ∈ Icc (0 : ℝ) 1, (ε / 8) * surfaceRatio σ d *
      (perimeter (equalVolBall U)).toReal / Real.sqrt t ≤ deficit U σ t
def signedDistance (U : Set (Euc d)) (x : Euc d) : ℝ :=
  Metric.infDist x U - Metric.infDist x Uᶜ
def normal (U : Set (Euc d)) : Euc d → Euc d := gradient (signedDistance U)
def curvature (U : Set (Euc d)) : Euc d → ℝ := divergence (normal U)
def averageCurvature (U : Set (Euc d)) : ℝ :=
  let μ : Measure (Euc d) := Measure.hausdorffMeasure ((d : ℝ) - 1)
  (∫ x in frontier U, curvature U x ∂μ) / μ.real (frontier U)
def Velocity (U : Set (Euc d)) (X : Euc d → Euc d) : Prop :=
  ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
    ∀ x ∈ frontier U, ⟪X x, normal U x⟫ = averageCurvature U - curvature U x
def FlowRate (U : Set (Euc d)) (γ E rate : ℝ) : Prop :=
  (∃ X, Velocity U X) ∧ ∀ X, Velocity U X →
    HasDerivAt (fun s : ℝ => riesz ((fun x => x + s • X x) '' U) γ E) rate 0
def radius (t θ : ℝ) : ℝ :=
  (1 + t * Real.cos (3 * θ)) / Real.sqrt (1 + t ^ 2 / 2)
def disk (t : ℝ) : Set (Euc 2) :=
  {x | ∃ θ r : ℝ, 0 ≤ r ∧ r < radius t θ ∧
    x 0 = r * Real.cos θ ∧ x 1 = r * Real.sin θ}
def AnalyticStrictlyCurved (t : ℝ) : Prop :=
  ∀ θ : ℝ, AnalyticAt ℝ (radius t) θ ∧ 0 < radius t θ ∧
    0 < radius t θ ^ 2 + 2 * deriv (radius t) θ ^ 2 -
      radius t θ * deriv (deriv (radius t)) θ
def TenthGap (U : Set (Euc 2)) (E : ℝ) : Prop :=
  dirichletEig U 10 < E ∧ E < dirichletEig U 11
def CurveFlow (U : Set (Euc 2)) (T : ℝ) (D : ℝ → Set (Euc 2)) : Prop :=
  D 0 = U ∧ ∃ f : ℝ × Euc 2 → ℝ, ∀ s ∈ Icc (0 : ℝ) T,
    D s = {x | f (s,x) < 0} ∧ Convex ℝ (D s) ∧ Bornology.IsBounded (D s) ∧
    volume (D s) = volume U ∧ ∀ x ∈ frontier (D s),
      ContDiffAt ℝ ∞ f (s,x) ∧ gradient (fun y => f (s,y)) x ≠ 0 ∧
      deriv (fun u => f (u,x)) s =
        (curvature (D s) x - averageCurvature (D s)) * ‖gradient (fun y => f (s,y)) x‖
def misses (lo hi : ℕ) (test : ℕ → Prop) : ℝ :=
  ((Finset.Icc lo hi).filter (fun n => ¬ test n)).card
def gain (d n : ℕ) (t : ℝ) := sumEig (ball d) n - sumEig (ellipsoid d t) n
def RankConclusion (d : ℕ) : Prop :=
  (∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    misses 1 N (fun n => c * dirichletEig (ball d) n / N ≤ gain d n (a / N)) ≤
      C * (N : ℝ) ^ ((2 : ℝ) / d)) ∧
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    misses N (2 * N) (fun n => c * (N : ℝ) ^ (1 - 2 / (d : ℝ)) ≤
      gain d n (a * (N : ℝ) ^ (-(2 : ℝ) / d))) ≤ ε * N
def EnergySuccess (d : ℕ) (c C L E t : ℝ) : Prop :=
  0 < t ∧ t ≤ C * L ^ (-(1 : ℝ) / 2) ∧ Regular (ball d) E ∧
    Regular (ellipsoid d t) E ∧
    c * L ^ ((d : ℝ) / 2 - 1) ≤ riesz (ellipsoid d t) 1 E - riesz (ball d) 1 E ∧
    ∃ v, FlowRate (ellipsoid d t) 1 E v ∧ v ≤ -c * L ^ ((d : ℝ) / 2 - 1)
def EnergyConclusion (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc L (2 * L) ∧ c * L ≤ volume.real S ∧
      (∀ E ∈ S, ∃ t, EnergySuccess d c C L E t) ∧
      ∃ t : ℝ, ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ S ∧ c * L / Real.log L ≤ volume.real A ∧
        ∀ E ∈ A, EnergySuccess d c C L E t
def DiskConclusion : Prop :=
  (∀ t : ℝ, |t| < 1 → volume (disk t) = ENNReal.ofReal Real.pi) ∧
  (∀ᶠ t in 𝓝 0, AnalyticStrictlyCurved t) ∧
  (∃ C : ℝ, C < -81 ∧ (fun t => sumEig (disk t) 10 - sumEig (ball 2) 10 - C * t^2)
    =O[𝓝 0] (fun t : ℝ => t^3)) ∧
  TenthGap (ball 2) 50 ∧
  ∀ γ ∈ Ioc (0 : ℝ) 1, ∀ E, TenthGap (ball 2) E → ∀ᶠ t in 𝓝[≠] (0 : ℝ),
    riesz (ball 2) γ E < riesz (disk t) γ E ∧ (∃ v, FlowRate (disk t) γ E v ∧ v < 0) ∧
    TenthGap (disk t) E ∧ ∀ T : ℝ, 0 < T → ∀ D, CurveFlow (disk t) T D →
      ∀ u ∈ Icc (0 : ℝ) T, TenthGap (D u) E

/-- The high-energy expansion of the supremum over open sets of volume one. An
eventually open unit-volume family with shortfall little-o of the surface scale
converges in measure to a ball modulo translations. -/
def Expansion (d : ℕ) (γ s : ℝ) : Prop :=
  0 < s ∧ s ≤ weylConst γ (d - 1) / 4 ∧
  ((fun E : ℝ => optimum d γ E - (weylConst γ d * E ^ ((d : ℝ) / 2 + γ) -
      s * (perimeter (normalizedBall d)).toReal * E ^ surfacePower d γ))
    =o[atTop] (fun E : ℝ => E ^ surfacePower d γ)) ∧
  ∀ U : ℝ → Set (Euc d), (∀ᶠ E in atTop, IsOpen (U E) ∧ volume (U E) = 1) →
    ((fun E => optimum d γ E - riesz (U E) γ E) =o[atTop] (fun E : ℝ => E ^ surfacePower d γ)) →
    Tendsto (fun E => distanceToBall (U E) (normalizedBall d)) atTop (𝓝 0)

/-- Lower bound for open sets of volume O(R^d) as R tends to infinity. The nonempty
finite family consists of measurable local limits in measure after rescaling by 1/R and
translating with pairwise diverging centers. Infinite perimeters are allowed. -/
def Profiles (d : ℕ) (γ s : ℝ) : Prop :=
  ∀ (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) (C : ℝ), Tendsto R atTop atTop →
    (∀ i, IsOpen (U i) ∧ volume (U i) ≤ ENNReal.ofReal (C * R i ^ d)) →
    ∀ (k : ℕ), 1 ≤ k → ∀ (y : ℕ → Fin k → Euc d) (A : Fin k → Set (Euc d)),
    (∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop) →
    (∀ j, MeasurableSet (A j) ∧
      localLimit (fun i => translateSet (scaled (R i) (U i)) (-y i j)) (A j)) →
    (s : EReal) * (∑ j, (perimeter (A j) : EReal)) ≤
      liminf (fun i => ((R i ^ (1 - (d : ℝ)) * excess γ (U i) : ℝ) : EReal)) atTop
def SharpThreshold (d : ℕ) (family : Family) : Prop :=
  let a := critical d family
  0 ≤ a ∧ a < 19 / 20 ∧
  (∀ σ : ℝ, 0 ≤ σ → (bestRatio d family σ = 1 ↔ a ≤ σ)) ∧
  (0 < a → sInf {x : ℝ | ∃ U : Set (Euc d), Admissible family U ∧
      x = excess a U / loss U 1} = 0)
def CriticalConclusion (d : ℕ) : Prop :=
  (∀ family, SharpThreshold d family) ∧
  ∀ γ : ℝ, critical d .unrestricted < γ → ∃ s, Expansion d γ s ∧ Profiles d γ s
def err (family : Family) (σ R : ℝ) (U : Set (Euc d)) :=
  bestRatio d family σ - riesz U σ 1 / (weylConst σ d * R ^ d)
def AdmissibleSequence (family : Family) (σ : ℝ) (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) : Prop :=
  Tendsto R atTop atTop ∧ Tendsto (fun i => err family σ (R i) (U i)) atTop (𝓝 0) ∧
  ∀ i, Admissible family (U i) ∧ vol (U i) = R i ^ d
def WeakStarLimit (F : ℕ → Set (Euc d)) (g : Euc d → ℝ) : Prop :=
  MemLp g ⊤ volume ∧ ∀ φ : Euc d → ℝ, Integrable φ →
    Tendsto (fun i => ∫ x in F i, φ x) atTop (𝓝 (∫ x, φ x * g x))

/-- Local estimates at volume R^d, R ≥ 8, for open sets of positive finite volume and
for bounded stacks with convex sections almost everywhere. The limiting consequences
require subcritical order, R tending to infinity and shortfall tending to zero.
AllCubes treats rotations. -/
def SpreadConclusion (d : ℕ) (σ a : ℝ) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d →
    ∀ z : Euc d,
    (Admissible .unrestricted U → bestRatio d .unrestricted σ *
      vol (scaled R U ∩ cubeAt z a) ≤ vol (cubeAt z a) + err .unrestricted σ R U +
        K * R ^ (-(2 : ℝ) / 3)) ∧
    (Admissible .stacks U → (bestRatio d .stacks σ - 1) *
      vol (scaled R U ∩ Metric.ball z a) ≤ err .stacks σ R U + K * R ^ (-(2 : ℝ) / 3))) ∧
  (σ < critical d .unrestricted → ∀ R U, AdmissibleSequence (d := d) .unrestricted σ R U →
    ∀ (y : ℕ → Euc d) (g : Euc d → ℝ),
      WeakStarLimit (fun i => translateSet (scaled (R i) (U i)) (y i)) g →
      (bestRatio d .unrestricted σ)⁻¹ < 1 ∧
      ∀ᵐ x ∂volume, g x ≤ (bestRatio d .unrestricted σ)⁻¹) ∧
  (σ < critical d .stacks → ∀ R U, AdmissibleSequence (d := d) .stacks σ R U →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z : Euc d,
       vol (scaled (R i) (U i) ∩ Metric.ball z a) < ε)
def BlocksConclusion (d : ℕ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop, ∀ U : Set (Euc d), IsFiniteVolOpen U →
    Blocks (ε^2 * N / 2^21) N (c * N ^ (1 - 1 / (d : ℝ))) (ε^2 * N / 2^30) (improvedRank ε U)
def StableConclusion (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ ∈ Ioc (0 : ℝ) 2, ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop,
    ∀ U : Set (Euc d), IsFiniteVolOpen U → δ ≤ asymmetry U →
      Blocks 1 N (b * N ^ (1 - 1 / (d : ℝ))) (c * δ^4 * N)
        (fun j => dirichletEig (equalVolBall U) (j + ⌊c * δ^2 * (j : ℝ) ^ (1 - 1 / (d : ℝ))⌋₊)
          < dirichletEig U j)
def stays (x : Euc d) (A : Euc d ≃ₗᵢ[ℝ] Euc d) (U : Set (Euc d)) :
    Set C(unitInterval, Euc d) := {path | ∀ s, x + A (path s) ∈ U}

/-- For U assumed open separately, the interior positive-time kernel conditions and the
initial-data test on the smooth compact core. -/
def Fundamental (U : Set (Euc d)) (P : Euc d → Euc d → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : (Euc d × Euc d) × ℝ => P p.1.1 p.1.2 p.2) ((U ×ˢ U) ×ˢ Ioi 0) ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t → 0 ≤ P x y t ∧ P x y t = P y x t ∧
    deriv (P x y) t = Laplacian.laplacian (fun z => P z y t) x) ∧
  ∀ x ∈ U, ∀ f ∈ testFunctions U,
    Tendsto (fun t => ∫ y in U, P x y t * f y) (𝓝[>] (0:ℝ)) (𝓝 (f x))
def bridgeValue (μ : Measure C(unitInterval, Euc d)) (t : ℝ) (A : Euc d ≃ₗᵢ[ℝ] Euc d)
    (U : Set (Euc d)) (x : Euc d) :=
  (4*Real.pi*t)^(-(d:ℝ)/2) * μ.real (stays x A U)

/-- For each positive time, a path probability giving a continuous interior density on each bounded open set, with the prescribed trace and diagonal minimality. -/
def Brownian (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ μ : Measure C(unitInterval, Euc d), IsProbabilityMeasure μ ∧
    ∀ (A : Euc d ≃ₗᵢ[ℝ] Euc d) (U : Set (Euc d)), IsOpen U → Bornology.IsBounded U →
      (∀ x, MeasurableSet (stays x A U)) ∧ ContinuousOn (bridgeValue μ t A U) U ∧
      IntegrableOn (bridgeValue μ t A U) U ∧ (∫ x in U, bridgeValue μ t A U x) = Drum.heatTrace U t ∧
      ∀ P, Fundamental U P → ∀ x ∈ U, bridgeValue μ t A U x ≤ P x x t
def ProfileLower (Y : Set (Euc d) → ℝ) (b : ℝ) : Prop :=
  ∀ (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) (C : ℝ), Tendsto R atTop atTop →
    (∀ i, IsOpen (U i) ∧ volume (U i) ≤ ENNReal.ofReal (C * R i ^ d)) →
    ∀ (k : ℕ), 1 ≤ k → ∀ (y : ℕ → Fin k → Euc d) (A : Fin k → Set (Euc d)),
    (∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop) →
    (∀ j, MeasurableSet (A j) ∧
      localLimit (fun i => translateSet (scaled (R i) (U i)) (-y i j)) (A j)) →
    (b : EReal) * (∑ j, (perimeter (A j) : EReal)) ≤
      liminf (fun i => ((R i ^ (1 - (d : ℝ)) * Y (U i) : ℝ) : EReal)) atTop
def UnitDomain (U : Set (Euc d)) := IsOpen U ∧ volume U = 1
def ballArea (d : ℕ) := (perimeter (normalizedBall d)).toReal
def mainTerm (d : ℕ) (γ E : ℝ) := weylConst γ d * E ^ ((d:ℝ)/2 + γ)
def BallAsymptotic (d : ℕ) (γ : ℝ) : Prop :=
  Tendsto (fun E => (mainTerm d γ E - riesz (normalizedBall d) γ E) / E ^ surfacePower d γ)
    atTop (𝓝 (weylConst γ (d-1) / 4 * ballArea d))
def MeansBelow (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ γ ∈ Icc (19/20:ℝ) 1,
    loss U (timeScale d 1 1) / 100 ≤ freq U γ 1
def scale (d N : ℕ) := (N : ℝ) ^ ((2 : ℝ) / d)
def betaG (α : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ) * (k + 2*α-1) / (4 * (k + α) * (k + α-1))
def diagonalDomain (a : Fin d → ℝ) : Set (Euc d) :=
  {x | ∑ k, (Real.exp (a k) * x k)^2 < 1}
def kernelWeight (a σ t : ℝ) := (1-t) ^ (σ-a-1)
def betaFactor (a σ : ℝ) := Real.Gamma (1+σ) / (Real.Gamma (1+a) * Real.Gamma (σ-a))
def energyDeficit (U : Set (Euc d)) (a t : ℝ) :=
  weylConst a d * vol U * t ^ ((d:ℝ)/2+a) - riesz U a t
def LiftIdentity (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ a σ : ℝ, 0 ≤ a → a < σ →
    IntegrableOn (fun t => kernelWeight a σ t * energyDeficit U a t) (Ioo 0 1) ∧
    excess σ U = betaFactor a σ * ∫ t in Ioo (0:ℝ) 1, kernelWeight a σ t * energyDeficit U a t
def MeansAbove (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ γ : ℝ, 1 ≤ γ →
    loss U (timeScale d γ 1) ≤ freq U γ 1
namespace Records
def H (U : Set (Euc d)) (t : ℝ) : ℝ :=
  weylConst 1 d * t ^ ((d : ℝ) / 2 + 1) * deficit U 1 t
def x0 (ε : ℝ) : ℝ := ((ε / 8) / 112) ^ 2
def MeansOrderOneBound (N : ℝ) (U : Set (Euc d)) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1,
    0 < H U (predict U (N * x)) ∧
    H U (predict U (N * x)) ≤ 7 * x * H U (predict U N)
def MeansCountBound (ε N : ℝ) (U : Set (Euc d)) : Prop :=
  ∀ x ∈ Ioo (x0 ε) 1,
    deficit U 0 (predict U (N * x)) ≤
      32 * loss U (((d : ℝ) + 2) / (12 * predict U (N * x)))
def MeansLossBound (N : ℝ) (U : Set (Euc d)) : Prop :=
  loss U (((d : ℝ) + 2) / (12 * predict U N)) ≤ deficit U 1 (predict U N)
end Records
open Records
def SignedCount (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ t : ℝ, 0 < t →
    |deficit U 0 t| ≤ 616 * loss U ((d:ℝ)/(12*t))

/-- The indices are the positive sampling times minus one. -/
structure HeatSum where
  indices : Finset ℝ
  coeff : ℝ → ℝ
  positive : ∀ a ∈ indices, 0 < a+1
def HeatSum.value (J : HeatSum) (U : Set (Euc d)) :=
  ∑ a ∈ J.indices, J.coeff a * traceLoss U (a+1)
def MeansTrace (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ t : ℝ, 0 < t → traceLoss U t ≤ 7*loss U (t/6)
def gauge (x : Euc d) : ℝ := ‖WithLp.ofLp x‖
def box (d : ℕ) (a : ℝ) : Set (Euc d) := {x | gauge x < a}
def rankPower (d : ℕ) (N : ℝ) := N ^ (1-1/(d:ℝ))
def shiftConstant (d : ℕ) := surfaceRatio 0 d * ballArea d * weylConst 0 d ^ (1 / (d:ℝ))
def RecordBounds (d : ℕ) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ N : ℝ, 0 < N → ∀ U : Set (Euc d), IsFiniteVolOpen U →
    MeansOrderOneBound N U ∧ MeansCountBound ε N U ∧ MeansLossBound N U
def cutoff (d : ℕ) (N : ℝ) := (N / weylConst 0 d) ^ ((2:ℝ)/d)
def ShapesTwo (d : ℕ) : Prop :=
  (fun E : ℝ => optimum d 2 E - (weylConst 2 d * E ^ ((d:ℝ)/2+2) -
    weylConst 2 (d-1) / 4 * ballArea d * E ^ surfacePower d 2))
      =o[atTop] (fun E : ℝ => E ^ surfacePower d 2)
def SphereArea (d : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r →
    perimeter (Metric.ball (0:Euc d) r) = ENNReal.ofReal ((d:ℝ) * unitBallVol d * r^(d-1))
def UnitBallCounting (d : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ y : ℝ in atTop,
    y - (1+η) * (shiftConstant d * rankPower d y) ≤
      (dirichletCount (normalizedBall d) (cutoff d y) : ℝ)
def QuantitativeIso (d : ℕ) (c : ℝ) : Prop :=
  ∀ A : Set (Euc d), MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
    perimeter A ≠ ⊤ →
    ballArea d * vol A ^ (1-1/(d:ℝ)) * (1 + c * asymmetry A ^ 2) ≤
      (perimeter A).toReal
def MeansUpperOne (d : ℕ) : Prop :=
  ∀ V : Set (Euc d), IsFiniteVolOpen V →
    freq V 1 1 ≤ (1+6*timeScale d 1 1)*loss V 1
def ShapesTwoLower (d : ℕ) := ProfileLower (d := d) (excess 2) (weylConst 2 (d-1)/4)
def halfModel (i : Fin d) := {x : Euc d | x i < 0}
def faceArea (d : ℕ) (a : ℝ) := (2*a)^(d-1)
def matchesCell (O H : Set (Euc d)) (a w : ℝ) : Prop :=
  IsOpen O ∧ O \ {x | gauge x ≤ a-w} = H \ {x | gauge x ≤ a-w}
abbrev HeatField (d : ℕ) := Set (Euc d) → Euc d → Euc d → ℝ → ℝ
def HeatDiagonal (P : HeatField d) : Prop :=
  (∀ U : Set (Euc d), IsOpen U → Bornology.IsBounded U → U.Nonempty →
    Fundamental U (P U) ∧ ∀ t : ℝ, 0 < t →
    (∫ x in U, P U x x t) = heatTrace U t) ∧
  (∀ U : Set (Euc d), IsOpen U → ∀ t : ℝ, 0 < t → ∀ x, x ∉ U → P U x x t = 0) ∧
  ∀ U : Set (Euc d), IsOpen U → ∀ t : ℝ, 0 < t → ∀ x,
    Tendsto (fun n : ℕ => P (U ∩ Metric.ball 0 n) x x t) atTop (𝓝 (P U x x t))
def correctedCosts (P : HeatField d) (J : HeatSum) (i : Fin d) (C c : ℝ) : Set ℝ :=
  {b | ∃ (w a : ℝ) (O : Set (Euc d)), 1 ≤ w ∧ 10*w < a ∧
    matchesCell O (halfModel i) a w ∧
    b = (∫ x in box d a, ∑ k ∈ J.indices, J.coeff k *
      (O.indicator (fun _ => (1:ℝ)) x -
        (4*Real.pi*(k+1))^((d:ℝ)/2)*P O x x (k+1))) / faceArea d a + C*Real.exp (-c*w^2)}

/-- A limit of corrected single-cell infima. No equality with the intermediate iterated limits is asserted. -/
def CellLimit (d : ℕ) (γ s : ℝ) : Prop :=
  ∃ (P : HeatField d) (a : ℝ) (b : ℝ → ℝ), HeatDiagonal P ∧ 0 < a ∧
    Tendsto b (𝓝[>] 0) (𝓝 s) ∧ ∀ q ∈ Ioo (0:ℝ) 1,
    ∃ (J : HeatSum) (i : Fin d) (C c : ℝ), 0 < C ∧ 0 < c ∧
      (∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
        |J.value U - excess γ U| ≤ q*a*loss U 1) ∧
      IsGLB (correctedCosts P J i C c) (b q)
abbrev Frame (d : ℕ) := Euc d ≃ₗᵢ[ℝ] Euc d
def localCoord (z : Euc d) (A : Frame d) (x : Euc d) := A (x-z)
def localCube (z : Euc d) (A : Frame d) (r : ℝ) :=
  localCoord z A ⁻¹' box d r
def plane (z : Euc d) (A : Frame d) (i : Fin d) :=
  localCoord z A ⁻¹' halfModel i
def plain (z : Euc d) := localCube z (LinearIsometryEquiv.refl ℝ (Euc d))
def miss (E H Q : Set (Euc d)) := vol (Q ∩ symmDiff E H)
def Tangent (E : Set (Euc d)) (p : Measure (Euc d)) (i : Fin d) (z : Euc d) : Prop :=
  ∃ A : Frame d,
    Tendsto (fun r => miss E (plane z A i) (localCube z A r) / r^d) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => p.real (localCube z A r) / faceArea d r) (𝓝[>] 0) (𝓝 1) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      p.real (Metric.closedBall z ((d:ℝ)*r)) ≤ K * faceArea d r
def PerimeterStructure (d : ℕ) : Prop :=
  ∀ E : Set (Euc d), MeasurableSet E → perimeter E ≠ ⊤ → ∀ i : Fin d,
    ∃ p : Measure (Euc d), IsFiniteMeasure p ∧ p univ = perimeter E ∧
      (∀ᵐ z ∂p, Tangent E p i z) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ z : Euc d, ∀ r : ℝ, 0 < r →
        ∃ H : Set (Euc d), (H = ∅ ∨ H = univ) ∧
          miss E H (plain z r) ≤ K * r * p.real (plain z r) ∧
          miss E H (plain z r) ≤ K * (p.real (plain z r)) ^ ((d:ℝ) / ((d-1:ℕ):ℝ))
def derivAt (ν μ : Measure (Euc d)) (z : Euc d) := (ν.rnDeriv μ z).toReal
def MeasureDifferentiation (d : ℕ) : Prop :=
  ∀ (ν μ : Measure (Euc d)), IsLocallyFiniteMeasure ν → IsFiniteMeasure μ →
    ∀ᵐ z ∂μ, (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < μ.real (plain z r)) ∧
      Tendsto (fun r => ν.real (plain z r) / μ.real (plain z r)) (𝓝[>] 0)
        (𝓝 (derivAt ν μ z)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ),
        ∀ S : Set (Euc d), MeasurableSet S → S ⊆ Metric.closedBall z r →
          |ν.real S - derivAt ν μ z * μ.real S| ≤ ε * μ.real (Metric.closedBall z r)
structure Observations (Z : ℕ → Euc d → Euc d) (f : ℕ → Euc d → ℝ)
    (P : Measure (Euc d)) : Prop where
  finite : IsFiniteMeasure P
  compact : ∀ S : Set (Euc d), IsCompact S → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∫ x in (Z n ⁻¹' S), f n x) ≤ P.real S + ε
  lower : ∀ S : Set (Euc d), IsOpen S → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    P.real S - ε ≤ (∫ x in (Z n ⁻¹' S), f n x)
  test : ∀ φ : Euc d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ x, φ (Z n x) * f n x) atTop (𝓝 (∫ x, φ x ∂P))
def VagueSelection (d : ℕ) : Prop :=
  ∀ (Z : ℕ → Euc d → Euc d) (F G : ℕ → Euc d → ℝ),
    (∀ i, Measurable (Z i)) →
    (∀ i, Integrable (F i) ∧ Integrable (G i) ∧ (∀ x, 0 ≤ F i x) ∧ (∀ x, 0 ≤ G i x)) →
    (∃ M : ℝ, ∀ᶠ i in atTop, (∫ x, F i x) ≤ M ∧ (∫ x, G i x) ≤ M) →
    ∃ (n : ℕ → ℕ), StrictMono n ∧ ∃ P N : Measure (Euc d),
      Observations (Z ∘ n) (F ∘ n) P ∧ Observations (Z ∘ n) (G ∘ n) N
def facets (F : Finset (Euc d)) (t : ℝ) := {x : Euc d | ∀ v ∈ F, inner ℝ v x < t}
structure Site (d : ℕ) where
  z : Euc d
  A : Frame d
namespace Site
variable (u : Site d)
def coords := localCoord u.z u.A
def cell (a : ℝ) := localCube u.z u.A a
end Site
def flatOn (V : Set (Euc d)) (σ : Measure (Euc d)) (i : Fin d) (u : Site d) (q : ℝ) :=
  σ.real (closure (u.cell q)) = faceArea d q ∧
    ∀ x ∈ u.cell q, (x ∈ V ↔ u.coords x ∈ halfModel i)
def FacetMeasure (V : Set (Euc d)) (σ : Measure (Euc d)) (i : Fin d) : Prop :=
  ∀ᵐ z ∂σ, ∃ A : Frame d, ∀ᶠ q in 𝓝[>] (0:ℝ), flatOn V σ i ⟨z,A⟩ q
def PolytopeArea (d : ℕ) : Prop :=
  ∀ (F : Finset (Euc d)) (t : ℝ), 0 < t → (∀ v ∈ F, ‖v‖ = 1) →
    Bornology.IsBounded (facets F t) → ∀ i : Fin d,
    ∃ σ : Measure (Euc d), IsFiniteMeasure σ ∧ σ univ = perimeter (facets F t) ∧
      FacetMeasure (facets F t) σ i
def branchMultiplicity (d j : ℕ) :=
  (j+(d-3)).choose (d-3) + if j = 0 then 0 else (j-1+(d-3)).choose (d-3)

/-- The form expansion on each diagonal ellipsoid for ambient C¹ functions vanishing on its boundary. -/
def FormSpectrum (d : ℕ) : Prop :=
  ∀ a : Fin d → ℝ, ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (diagonalDomain a))),
    ∀ f : Euc d → ℝ, ContDiff ℝ 1 f →
    (∀ x : Euc d, (∑ k, (Real.exp (a k)*x k)^2) = 1 → f x = 0) →
    ∀ h : MemLp f 2 (volume.restrict (diagonalDomain a)),
      HasSum (fun j => (inner ℝ (b j) (h.toLp f))^2 * dirichletEig0 (diagonalDomain a) j)
        (∫ x in diagonalDomain a, gradSq f x)
structure BallModes (d : ℕ) where
  fn : ℕ → Euc d → ℝ
  diff : ∀ k, ContDiff ℝ 1 (fn k)
  wall : ∀ k x, ‖x‖ = 1 → fn k x = 0
  square : ∀ k, MemLp (fn k) 2 (volume.restrict (ball d))
  orth : ∀ k l, (∫ x in ball d, fn k x * fn l x) = if k=l then 1 else 0
def WeylEigenvalue (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => dirichletEig (ball d) n / scale d n) atTop (𝓝 c)
structure MonicFamily (α : ℝ) where
  P : ℕ → ℝ → ℝ
  μ : Measure ℝ
  normSq : ℕ → ℝ
  pos : ∀ k, 0 < normSq k
  independent : LinearIndependent ℝ P
  product : ∀ k l, Integrable (fun t => P k t * P l t) μ
  orth : ∀ k l, (∫ t, P k t * P l t ∂μ) = if k = l then normSq k else 0
  recurrence : ∀ k, (fun t => t * P k t) = P (k+1) + betaG α k • P (k-1)
def normalSq (f : Euc d → ℝ) (x : Euc d) := (fderiv ℝ f x x)^2
def BallMode (f : Euc d → ℝ) (lam : ℝ) :=
  ContDiff ℝ 2 f ∧ (∀ x, ‖x‖ = 1 → f x = 0) ∧ (∫ x in ball d, f x ^ 2) = 1 ∧
    ∀ x ∈ ball d, -(∑ k, pd k (pd k f) x) = lam * f x
def Rellich (σ : Measure (Euc d)) : Prop :=
  ∀ (f : Euc d → ℝ) (lam : ℝ), BallMode f lam →
    (∫ x, normalSq f x ∂σ) = 2*lam ∧ ∀ k : Fin d,
    (∫ x, (x k)^2 * normalSq f x ∂σ) = 2 * (∫ x in ball d, (pd k f x)^2)
structure SeparatedData (d : ℕ) [NeZero d] where
  degree : ℕ → ℕ
  radial : ℕ → ℕ
  start : ℕ → ℕ → ℕ
  finish : ℕ → ℕ → ℕ
  contains : ∀ n, 1 ≤ n →
    start (degree n) (radial n) < n ∧ n ≤ finish (degree n) (radial n)
  previous : ∀ n, 1 ≤ n → ∀ k, k = start (degree n) (radial n) →
    1 ≤ k → finish (degree k) (radial k) = k
  root : ℝ → ℕ → ℝ
  eigen : ∀ n, 1 ≤ n → ∀ i ∈ Finset.Ico (start (degree n) (radial n))
      (finish (degree n) (radial n)),
    dirichletEig0 (ball d) i = root (degree n + ((d:ℝ)-2)/2) (radial n) ^ 2
  modes : BallModes d
  smooth : ∀ i, ContDiff ℝ 2 (modes.fn i)
  pde : ∀ i, ∀ x ∈ ball d,
    -(∑ k, pd k (pd k (modes.fn i)) x) = dirichletEig0 (ball d) i * modes.fn i x
  σ : Measure (Euc d)
  ρ : ℕ → Measure (Euc d)
  probability : ∀ i, IsProbabilityMeasure (ρ i)
  onSphere : ∀ i, ∀ᵐ x ∂ρ i, ‖x‖ = 1
  normal : ∀ i, ∃ c : ℝ, ∀ φ : Euc d → ℝ, Continuous φ →
    (∫ x, φ x * normalSq (modes.fn i) x ∂σ) = c * ∫ x, φ x ∂ρ i
  invariant : ∀ k : Fin d, ∀ φ : ℝ → ℝ, Continuous φ →
    (∫ x, φ (x k) ∂σ) = ∫ x, φ (x 0) ∂σ
  addition : ∀ n, 1 ≤ n → ∃ c : ℝ, ∀ φ : Euc d → ℝ, Continuous φ →
    (∑ i ∈ Finset.Ico (start (degree n) (radial n)) (finish (degree n) (radial n)),
      ∫ x, φ x ∂ρ i) = c * ∫ x, φ x ∂σ
  family : ∀ j : ℕ, MonicFamily ((j:ℝ) + ((d:ℝ)-2)/2)
  branch : ∀ n, 1 ≤ n →
    ∃ e : (Σ j : Fin (degree n + 1), Fin (branchMultiplicity d j.val)) ≃
        ↥(Finset.Ico (start (degree n) (radial n)) (finish (degree n) (radial n))),
    ∀ (j : Fin (degree n+1)) (m : Fin (branchMultiplicity d j.val))
      (φ : ℝ → ℝ), Continuous φ →
      (∫ x, φ (x 0) ∂ρ (e ⟨j,m⟩).val) =
        (∫ t, φ t * ((family j.val).P (degree n-j.val) t)^2 ∂(family j.val).μ) /
          (family j.val).normSq (degree n-j.val)

/-- First-root and spacing bounds for orders at least one half, with zero-based radial index. -/
def RootBounds (root : ℝ → ℕ → ℝ) : Prop :=
  (∀ ν : ℝ, 1/2 ≤ ν → ν < root ν 0) ∧
  ∀ ν : ℝ, 1/2 ≤ ν → ∀ q, Real.pi ≤ root ν (q+1) - root ν q
def bandUnit (d : ℕ) (L : ℝ) := L^((d:ℝ)/2-1)
def ballCount (d : ℕ) (E : ℝ) := dirichletCount (ball d) E

/-- For all sufficiently large L the ball count has a positive leading coefficient and
a uniform boundary-order remainder on [L,2L]. -/
def WeylRemainder (d : ℕ) : Prop :=
  ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop, ∀ u ∈ Icc (1:ℝ) 2,
    |(ballCount d (u*L):ℝ) - A*u^((d:ℝ)/2)*L*bandUnit d L| ≤
      D*sqrt L*bandUnit d L

/-- On each diagonal ellipsoid, ambient C¹ functions vanishing on its boundary, orthonormal inside and having the specified eigenvalue energies. -/
def SmoothEigenfunctions (d : ℕ) : Prop :=
  ∀ a : Fin d → ℝ, ∃ f : ℕ → Euc d → ℝ, (∀ i, ContDiff ℝ 1 (f i)) ∧
    (∀ i x, (∑ k, (Real.exp (a k)*x k)^2) = 1 → f i x = 0) ∧
    (∀ i, MemLp (f i) 2 (volume.restrict (diagonalDomain a))) ∧
    (∀ i j, (∫ x in diagonalDomain a, f i x * f j x) = if i=j then 1 else 0) ∧
    ∀ i, (∫ x in diagonalDomain a, gradSq (f i) x) = dirichletEig0 (diagonalDomain a) i
abbrev Wall (d : ℕ) := ↥(Metric.sphere (0:Euc d) 1)
abbrev WallSpeed (d : ℕ) := C(Wall d,ℝ)
def quadSpeed (a : Fin d → ℝ) (θ : Wall d) := -(∑ k, a k * (θ.val k)^2)
def SphereLinearization (d : ℕ) (lap : (Wall d → ℝ) → Wall d → ℝ) : Prop :=
  ∀ a : Fin d → ℝ, ∑ k, a k = 0 →
    ∀ θ, lap (quadSpeed a) θ = -2*(d:ℝ)*quadSpeed a θ

/-- Sphere linearization on traceless diagonal quadratics and the order-one shape
differential near the sphere at positive regular energies, with the dilation identity.
-/
def AxialVariation (d : ℕ) : Prop :=
  ∃ lap : (Wall d → ℝ) → Wall d → ℝ, SphereLinearization d lap ∧
    ∀ a : Fin d → ℝ, ∑ k, a k = 0 →
    let U := fun t : ℝ => diagonalDomain (t • a)
    ∃ v b χ : ℝ → WallSpeed d,
      AnalyticAt ℝ v 0 ∧ DifferentiableAt ℝ b 0 ∧ ContinuousAt χ 0 ∧
      v 0 = 0 ∧ (∀ θ, b 0 θ = quadSpeed a θ) ∧ (∀ θ, χ 0 θ = 1) ∧
      (∀ θ, deriv v 0 θ = lap (b 0) θ + ((d:ℝ)-1)*b 0 θ) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ E : ℝ, 0 < E → Regular (U t) E →
        let F := fun u => riesz (U u) 1 E
        DifferentiableAt ℝ F t ∧ ∃ W : WallSpeed d →L[ℝ] ℝ,
          (∀ f : WallSpeed d, (∀ θ, 0 ≤ f θ) → 0 ≤ W f) ∧
          W (χ t) = 2 * sumEig (U t) (dirichletCount (U t) E) ∧
          W (b t) = deriv F t ∧ FlowRate (U t) 1 E (W (v t))
def PolarFormula : Prop :=
  ∀ r : ℝ → ℝ, Continuous r → (∀ θ, 0 < r θ) → Function.Periodic r (2*π) →
    volume {x : Euc 2 | ∃ θ s : ℝ, 0 ≤ s ∧ s < r θ ∧
      x 0 = s * cos θ ∧ x 1 = s * sin θ} =
      ENNReal.ofReal ((∫ θ in (0:ℝ)..(2*π), r θ ^ 2)/2)
structure DiskZeroLaws (z f : ℕ → ℕ → ℝ) : Prop where
  radial : ∀ l, StrictMono (z l)
  first_mono : StrictMono (fun l => z l 0)
  interlace : ∀ n, z 0 n < z 1 n ∧ z 1 n < z 0 (n+1)
  gap : ∀ l, 1 ≤ l → ∀ n, Real.sqrt (z l n) + 3 < Real.sqrt (z l (n+1))
  one_lt : 1 < z 1 0
  pos_iff : ∀ l x : ℕ, (x : ℝ) < z l 2 →
    (0 < f l x ↔ (x : ℝ) < z l 0 ∨ z l 1 < (x : ℝ) ∧ (x : ℝ) < z l 2)
  neg_iff : ∀ l x : ℕ, (x : ℝ) < z l 2 →
    (f l x < 0 ↔ z l 0 < (x : ℝ) ∧ (x : ℝ) < z l 1)
  at_root : ∀ l x n : ℕ, (x : ℝ) = z l n → f l x = 0
  neg_after_third : ∀ l x : ℕ, z l 2 < (x : ℝ) → (x : ℝ) < z l 3 → f l x < 0
def besselTerm (l x k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (x : ℝ) ^ k * (l.factorial : ℝ) /
    ((4 : ℝ) ^ k * (k.factorial : ℝ) * ((l + k).factorial : ℝ))
def BesselSeries (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ l x : ℕ, HasSum (besselTerm l x) (f l x)
def diskIndices (z : ℕ → ℕ → ℝ) (E : ℝ) : Set (ℤ × ℕ) :=
  {k | z k.1.natAbs k.2 ≤ E}
def DiskSeparation (z : ℕ → ℕ → ℝ) : Prop :=
  ∀ E : ℝ, ∀ n : ℕ, dirichletEig (ball 2) (n+1) ≤ E ↔ n < (diskIndices z E).ncard
def RadialLength : Prop :=
  ∀ r : ℝ → ℝ, ContDiff ℝ 1 r → (∀ θ, 0 < r θ) → Function.Periodic r (2*π) →
    perimeter {x : Euc 2 | ∃ θ s : ℝ, 0 ≤ s ∧ s < r θ ∧
      x 0 = s * cos θ ∧ x 1 = s * sin θ} =
      ENNReal.ofReal (∫ θ in (0:ℝ)..(2*π), sqrt (r θ ^ 2 + deriv r θ ^ 2))
/-- First variation along CurveFlow. For empty slices the average has value zero
by convention, both boundary integrals vanish and the perimeter stays zero. -/
def FirstLength : Prop :=
  ∀ (U : Set (Euc 2)) (T : ℝ), 0 < T → ∀ D, CurveFlow U T D →
    (∀ u ∈ Icc (0:ℝ) T, perimeter (D u) ≠ ⊤) ∧
    ContinuousOn (fun u => (perimeter (D u)).toReal) (Icc (0:ℝ) T) ∧
    ∀ u ∈ Ioo (0:ℝ) T,
      let μ := (Measure.hausdorffMeasure 1).restrict (frontier (D u))
      let κ := curvature (D u)
      let a := averageCurvature (D u)
      Integrable (fun x => κ x * (a - κ x)) μ ∧ Integrable (fun x => a - κ x) μ ∧
      (∫ x, a - κ x ∂μ) = 0 ∧
      HasDerivAt (fun s => (perimeter (D s)).toReal) (∫ x, κ x * (a - κ x) ∂μ) u
def Bonnesen : Prop :=
  ∀ U : Set (Euc 2), IsOpen U → Convex ℝ U → Bornology.IsBounded U →
    volume U = ENNReal.ofReal π →
    ∃ (r R : ℝ) (y z : Euc 2), 0 < r ∧ r ≤ 1 ∧ 1 ≤ R ∧
      Metric.ball y r ⊆ U ∧ U ⊆ Metric.ball z R ∧
      π^2*(R-r)^2 ≤ (perimeter U).toReal^2 - 4*π^2
def slopeQuot (J : ℤ → ℝ) (j : ℝ) (l : ℤ) := j * J (l-1) / J l - l

/-- A table at positive squared radii with prescribed zeros, noncoincidence, recurrence and reflection of the slope quotient away from zeros. -/
structure BesselTable (z : ℕ → ℕ → ℝ) where
  J : ℕ → ℕ → ℤ → ℝ
  pos : ∀ m n, 0 < z m n
  zero : ∀ m n (k : ℤ), k.natAbs = m → J m n k = 0
  distinct : ∀ m n (k : ℤ), k.natAbs ≠ m → J m n k ≠ 0
  recurrence : ∀ m n k, J m n (k+1) = 2*k/sqrt (z m n) * J m n k - J m n (k-1)
  reflection : ∀ m n (k : ℤ), k.natAbs ≠ m →
    slopeQuot (J m n) (sqrt (z m n)) (-k) = slopeQuot (J m n) (sqrt (z m n)) k
def quadJet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (fun t => f t - a - b*t^2) =O[𝓝 0] (fun t : ℝ => t^3)
def trigDomain (S : Finset ℤ) (c : ℤ → ℝ) (t : ℝ) : Set (Euc 2) :=
  {x | ∃ θ r : ℝ, 0 ≤ r ∧
    r < (1 + t * ∑ k ∈ S, c k * cos (k * θ)) / sqrt (1 + t^2 * ∑ k ∈ S, (c k)^2) ∧
    x 0 = r * cos θ ∧ x 1 = r * sin θ}
namespace BesselTable
variable {z : ℕ → ℕ → ℝ} (B : BesselTable z)
def q (m n : ℕ) := slopeQuot (B.J m n) (sqrt (z m n))
def diagonal (m n : ℕ) (S : Finset ℤ) (c : ℤ → ℝ) :=
  2*z m n * ∑ k ∈ S, (1 + B.q m n (m-k)) * (c k)^2
def coupling (m n : ℕ) (S : Finset ℤ) (c : ℤ → ℝ) :=
  2*z m n * ∑ k ∈ S, (1/2 + B.q m n (m-k)) * c k * c (2*m-k)
def branchCoeff (k : ℤ × ℕ) (S : Finset ℤ) (c : ℤ → ℝ) :=
  B.diagonal k.1.natAbs k.2 S c + (k.1.sign:ℝ) * B.coupling k.1.natAbs k.2 S c

/-- Berger, Lemmas 1 and 2, (17) and (18). Use finitely supported even real Fourier
data of mean zero with area normalization and a complete spectral gap. The quadratic
formula requires zero coefficient at twice the angular order. -/
def BergerLaw : Prop :=
  ∀ (S : Finset ℤ) (c : ℤ → ℝ), (∀ k ∉ S, c k = 0) → (∀ k, c (-k) = c k) → c 0 = 0 →
    ∀ (E : ℝ) (K : Finset (ℤ × ℕ)), diskIndices z E = (K : Set (ℤ × ℕ)) →
    (∀ k ∈ K, z k.1.natAbs k.2 < E) →
    ∃ branch : (ℤ × ℕ) → ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ F : ℝ → ℝ,
        (∑ i ∈ Finset.range K.card, F (dirichletEig0 (trigDomain S c t) i)) =
        ∑ k ∈ K, F (branch k t)) ∧
      ∀ k ∈ K, c (2*(k.1.natAbs:ℤ)) = 0 →
        quadJet (branch k) (z k.1.natAbs k.2) (B.branchCoeff k S c)
end BesselTable
abbrev CircleSpeed := C(↥(Icc (0:ℝ) (2*π)), ℝ)
def wave (m : ℕ) (θ : ℝ) := cos (m*θ)
def radialWave (m : ℕ) (t : ℝ) : Set (Euc 2) :=
  {x | ∃ θ r : ℝ, 0 ≤ r ∧ r < (1+t*wave m θ)/sqrt (1+t^2/2) ∧
    x 0 = r * cos θ ∧ x 1 = r * sin θ}
def spectralGap (U : Set (Euc 2)) (n : ℕ) (E : ℝ) :=
  dirichletEig U n < E ∧ E < dirichletEig U (n+1)

/-- Polar and shape identities for positive cosine harmonics, positive orders and
positive-rank disk gaps, with stationarity under the area constraint at the circle. -/
def CircularVariation : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ γ E : ℝ, 0 < γ → spectralGap (ball 2) n E →
    let F := fun t => riesz (radialWave m t) γ E
    AnalyticAt ℝ F 0 ∧
    ∃ (v b : ℝ → CircleSpeed) (A W : ℝ → CircleSpeed →L[ℝ] ℝ),
      AnalyticAt ℝ v 0 ∧ DifferentiableAt ℝ b 0 ∧ v 0 = 0 ∧
      (∀ θ, b 0 θ = wave m θ) ∧
      (∀ θ, deriv v 0 θ = deriv (deriv (wave m)) θ + wave m θ) ∧
      DifferentiableAt ℝ A 0 ∧ DifferentiableAt ℝ W 0 ∧ (∃ k : ℝ, W 0 = k • A 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), A t (b t) = 0 ∧ A t (v t) = 0 ∧ W t (b t) = deriv F t ∧
        FlowRate (radialWave m t) γ E (W t (v t))
def shrinking (R : ℝ) := R ^ (-(2:ℝ)/3)
def CubeDifferentiation (d : ℕ) : Prop :=
  ∀ g : Euc d → ℝ, MemLp g ⊤ volume → ∀ b : ℝ,
    (∀ a : ℝ, 0 < a → ∀ z : Euc d, (∫ x in cubeAt z a, g x) ≤ b * vol (cubeAt z a)) →
      ∀ᵐ x ∂volume, g x ≤ b
def MeansLowerOne (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ E : ℝ, 0 < E →
    loss U (((d:ℝ)+2)/(12*E)) ≤ deficit U 1 E
def layer (u : Euc d → ℝ) := {x | u x ∈ Ioo (1/4:ℝ) (1/2)}
def SmoothCoarea (d : ℕ) : Prop :=
  ∀ u : Euc d → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∃ t ∈ Ioo (1/4:ℝ) (1/2), perimeter {x | t < u x} ≤
      ENNReal.ofReal (4 * ∫ x in layer u, Real.sqrt (gradSq u x))
def EuclideanArea (d : ℕ) : Prop :=
  ∀ y : Euc d, ∀ r : ℝ, 0 < r →
    perimeter (Metric.ball y r) = ENNReal.ofReal ((d:ℝ) * unitBallVol d * r^(d-1))
def BVConcentration (d : ℕ) : Prop :=
  ∀ V : ℕ → Set (Euc d), (∀ i, UnitDomain (V i)) →
    (∃ p : ℝ, ∀ i, perimeter (V i) ≤ ENNReal.ofReal p) →
    ∀ η : ℝ, 0 < η → ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∃ (y : ℕ → Fin k → Euc d) (A : Fin k → Set (Euc d)),
        (∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop) ∧
        (∀ j, MeasurableSet (A j) ∧ volume (A j) ≤ 1 ∧ perimeter (A j) ≠ ⊤ ∧
          localLimit (fun i => translateSet (V (n i)) (-y i j)) (A j)) ∧
        1 - η ≤ ∑ j, vol (A j)
def LeadingBall (d : ℕ) : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → Tendsto
    (fun r : ℝ => normalizedRiesz (dilateSet r (ball d)) σ) atTop (𝓝 1)
def SpectralProjection (d : ℕ) : Prop :=
  ∀ W : Set (Euc d), IsOpen W → volume W ≠ ⊤ → ∀ T : ℝ, 0 < T →
    ∀ (χ : Euc d → ℝ) (K : ℝ≥0), LipschitzWith K χ →
      ∃ p : (Euc d → ℝ) →ₗ[ℝ] (Fin (dirichletCount W T) → ℝ),
        ∀ f ∈ testFunctions (univ : Set (Euc d)), tsupport (χ*f) ⊆ W → p f = 0 →
          T * mass (χ*f) ≤ energy (χ*f)
def IMS (d : ℕ) : Prop :=
  ∀ χ ψ : Euc d → ℝ, ∀ K : ℝ≥0, LipschitzWith K χ → LipschitzWith K ψ →
    (∀ x, (χ x)^2 + (ψ x)^2 = 1) →
    ∀ f ∈ testFunctions (univ : Set (Euc d)),
      mass (χ*f) + mass (ψ*f) = mass f ∧
      energy (χ*f) + energy (ψ*f) ≤ energy f + 2*(K:ℝ)^2*mass f
def transverse (q : Euc d) := ∀ k : Fin d, k.val = 0 → q k = 0

/-- Means, Lemma 4.1, at positive energy on open sets of positive finite volume, using
translations perpendicular to the first coordinate axis. -/
def ShiftCount (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ G : Set (Euc d), IsFiniteVolOpen G → ∀ t : ℝ, 0 < t →
    ∀ B : ℝ, (∀ q : Euc d, transverse q → ‖q‖ ≤ t^(-(1:ℝ)/2) →
      vol (symmDiff G (translateSet G q)) ≤ B) →
        -(C * t^((d:ℝ)/2) * B) ≤ energyDeficit G 0 t
def turned (A : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) (a : ℝ) := A ⁻¹' cubeAt z a
def CubePolya (d : ℕ) : Prop :=
  ∀ (A : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d), ∀ a : ℝ, 0 < a → ∀ E : ℝ, 0 < E →
    0 ≤ energyDeficit (turned A z a) 0 E
def layers (U : Set (Euc d)) (σ E t : ℝ) :=
  σ * t^(σ-1) * (dirichletCount U (E-t) : ℝ)
def SpectralLayers (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → ∀ σ E : ℝ, 0 < σ → 0 < E →
    IntegrableOn (layers U σ E) (Ioo 0 E) ∧
    riesz U σ E = (∫ t in Ioo (0:ℝ) E, layers U σ E t)
def AllCubes (d : ℕ) (σ a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R^d →
    Admissible .unrestricted U → ∀ (z : Euc d) (A : Euc d ≃ₗᵢ[ℝ] Euc d),
      bestRatio d .unrestricted σ * vol (scaled R U ∩ turned A z a) ≤
        vol (turned A z a) + err .unrestricted σ R U + K * shrinking R
def MeansHighOrderDiscreteBound (U : Set (Euc d)) : Prop :=
  ∀ E : ℝ, predict U 1 < E → ∀ σ : ℝ, 1 < σ → riesz U σ E < discrete U σ E

/-- Theorem 1.1 for d at least three. Given separated ball modes, harmonic and Bessel
laws, Rellich, form spectral resolution and Weyl's law, for sufficiently large integer
N one ellipsoid gives the first bound through N with the specified exceptions. For each
0 < ε < 1 a second choice gives the bound on [N,2N] with at most εN exceptions for all
sufficiently large N. -/
theorem theorem_1_1 {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (modes : SeparatedData d) (hz : RootBounds modes.root) (hR : Rellich modes.σ)
    (hF : FormSpectrum d) (hW : WeylEigenvalue d) :
    RankConclusion d := by sorry

/-- Theorem 1.2 for d at least three. Given separated modes, root bounds, Rellich, the
form theorem, orthonormal C¹ trials of the specified energies, the Weyl remainder,
curvature linearization and the axial shape differential, the gain and negative initial
derivative at fixed energy, regular for both domains, occur together on a positive
fraction of each sufficiently large band [L,2L] with the ellipsoid chosen per energy. A
common parameter works on the smaller set. -/
theorem theorem_1_2 [NeZero d] (hd : 3 ≤ d)
    (modes : SeparatedData d) (hz : RootBounds modes.root) (hR : Rellich modes.σ)
    (hF : FormSpectrum d) (hS : SmoothEigenfunctions d)
    (hW : WeylRemainder d) (hV : AxialVariation d) : EnergyConclusion d := by sorry

/-- Theorem 6.1 in dimension two. Given polar area and length, Bonnesen, first
variation of length, Bessel series, zero and recurrence laws, disk separation, Berger's
formulas, curvature linearization and circular shape differentials, the normalized
third harmonic gives area π for |t| < 1 and positive curvature for small |t|. For each
fixed order in (0,1] and energy in the tenth disk gap, the signs and gap persistence
along CurveFlow hold for sufficiently small nonzero t. -/
theorem theorem_6_1 (hpolar : PolarFormula) (hbon : Bonnesen)
    (hvar : FirstLength) (hlen : RadialLength)
    {z f : ℕ → ℕ → ℝ} (hs : BesselSeries f) (hz : DiskZeroLaws z f)
    (hsep : DiskSeparation z)
    (B : BesselTable z) (hB : B.BergerLaw)
    (hcircle : CircularVariation) :
    DiskConclusion := by sorry

/-- Theorems 7.1 and 7.2 for d at least two and order in [19/20,1). Given the Means
estimates, sphere area, ball asymptotic, smooth coarea, concentration, quantitative
isoperimetry with positive constant, the order lift, the order-two profile bound,
bounded-domain bridge, trace and minimality laws, differentiation, vague selection and
the perimeter and facet formulas, one positive coefficient works in the expansion,
profile bound and cell limit. -/
theorem theorem_7_1_and_7_2 {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hlo : 19/20 ≤ γ) (hhi : γ < 1)
    (hm : MeansBelow d) (hS : EuclideanArea d) (hFL : BallAsymptotic d γ)
    (hu : MeansUpperOne d) (hloss : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    (hAL : LiftIdentity d) (hs : SignedCount d) (h2 : ShapesTwoLower d)
    (hB : Brownian d) (hT : MeansTrace d) (hdiff : MeasureDifferentiation d)
    (hV : VagueSelection d) (hP : PerimeterStructure d) (hpoly : PolytopeArea d) :
    ∃ s, Expansion d γ s ∧ Profiles d γ s ∧ CellLimit d γ s := by sorry

/-- Theorem 12.1 for d at least two. Given the Means bounds, leading ball law, signed
count, order lift, sphere area, ball asymptotics at every positive order, smooth
coarea, concentration, quantitative isoperimetry with positive constant, order-two
profile estimate, bounded-domain bridge, trace and minimality laws, differentiation,
vague selection and perimeter and facet formulas, the threshold equivalences hold at
nonnegative orders. The infimum statement requires a positive threshold. The
unrestricted extension requires order strictly above the unrestricted threshold. -/
theorem theorem_12_1 {d : ℕ} (hd : 2 ≤ d) (hm : MeansBelow d) (hm' : MeansAbove d)
    (hl : LeadingBall d) (hsigned : SignedCount d) (hAL : LiftIdentity d)
    (hS : EuclideanArea d) (hFL : ∀ γ, 0 < γ → BallAsymptotic d γ)
    (hu' : MeansUpperOne d) (hloss : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    (h2 : ShapesTwoLower d) (hB : Brownian d) (hT : MeansTrace d) (hdiff : MeasureDifferentiation d)
    (hV : VagueSelection d) (hP : PerimeterStructure d) (hpoly : PolytopeArea d) :
    CriticalConclusion d := by sorry

/-- Theorem 12.2 for d at least two, nonnegative order and positive radius. Given the
leading ball law, cube differentiation, spectral projections, IMS, layer and order
identities, the cube tiling bound and transverse count comparison, both spreading
estimates hold at volume R^d for R ≥ 8 for the respective admissible classes,
including all cube orientations. The limiting assertions are for admissible sequences
of volume R^d strictly below the corresponding order threshold, with R tending
to infinity and shortfall tending to zero. -/
theorem theorem_12_2 {d : ℕ} (hd : 2 ≤ d) {σ a : ℝ} (hs : 0 ≤ σ) (ha : 0 < a)
    (hl : LeadingBall d) (hDiff : CubeDifferentiation d)
    (hp : SpectralProjection d) (hI : IMS d) (hL : SpectralLayers d)
    (hAL : LiftIdentity d) (hc : CubePolya d) (hsh : ShiftCount d) :
    SpreadConclusion d σ a ∧ AllCubes d σ a := by sorry

/-- Theorem 13.1 for d at least two and 0 < ε < 1/2. Given sphere area, the three
record estimates, high-order discrete comparison and the order-two asymptotic, the
quantitative bounds hold on disjoint rank blocks for all sufficiently large real N and
every open set of positive finite volume. On the specified closed energy intervals
the discrete comparison is for σ ≥ 0 and the deficit bound for 0 ≤ σ ≤ 1. -/
theorem theorem_13_1 {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) (1/2))
    (hS : SphereArea d) (hm : RecordBounds d)
    (h71 : ∀ U : Set (Drum.Euc d), Drum.IsFiniteVolOpen U → MeansHighOrderDiscreteBound U)
    (h : ShapesTwo d) :
    BlocksConclusion d ε := by sorry

/-- Corollary 13.2 for d at least two. Given sphere area, the three record estimates,
high-order discrete comparison, unit-ball counting, the Means upper and lower bounds,
smooth coarea, concentration, quantitative isoperimetry with positive constant and the
order-two profile estimate, for each 0 < δ ≤ 2 and all sufficiently large real N the
shifted-rank comparison holds on blocks for every open set of positive finite volume
with normalized asymmetry at least δ. -/
theorem corollary_13_2 {d : ℕ} (hd : 2 ≤ d) (hS : EuclideanArea d) (hm : RecordBounds d)
    (h71 : ∀ U : Set (Drum.Euc d), Drum.IsFiniteVolOpen U → MeansHighOrderDiscreteBound U)
    (hcount : UnitBallCounting d) (hu : MeansUpperOne d)
    (hu' : MeansAbove d) (hloss : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d) {C : ℝ} (hC : 0 < C)
    (hi : QuantitativeIso d C) (h2 : ShapesTwoLower d) :
    StableConclusion d := by sorry

end DrumShape
