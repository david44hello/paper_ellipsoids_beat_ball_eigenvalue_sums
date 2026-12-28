-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AxisMoment
public import DrumShape.Proofs.GegenEval

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace SeparatedData

variable [NeZero d] (S : SeparatedData d)

theorem axial_sum (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ) :
    (∑ i ∈ Finset.Ico (S.start (S.degree n) (S.radial n))
      (S.finish (S.degree n) (S.radial n)), f (S.moment i 0)) =
      ∑ j ∈ Finset.range (S.degree n + 1), (branchMultiplicity d j : ℝ) *
        f ((S.family j).toRecurrence.dual (S.degree n-j)
          (fun x => x^2 * (S.family j).toRecurrence.P (S.degree n-j) x)) := by
  obtain ⟨e,he⟩ := S.branch n hn
  let m (j : ℕ) := (S.family j).toRecurrence.dual (S.degree n-j)
    (fun x => x^2 * (S.family j).toRecurrence.P (S.degree n-j) x)
  have hm (j : Fin (S.degree n+1)) (k : Fin (branchMultiplicity d j.val)) :
      S.moment (e ⟨j,k⟩).val 0 = m j.val := by
    have h := he j k (fun t => t^2) (by fun_prop)
    let G := S.family j.val
    exact h.trans (dual_integral G.toRecurrence G.μ G.normSq G.pos G.product G.orth _)
  let B := Finset.Ico (S.start (S.degree n) (S.radial n)) (S.finish (S.degree n) (S.radial n))
  let I := Σ j : Fin (S.degree n + 1), Fin (branchMultiplicity d j.val)
  have ht : (∑ v : I, f (m v.1.val)) = ∑ v : ↥B, f (S.moment v.val 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨j,k⟩
    exact congrArg f (hm j k).symm
  rw [← Finset.sum_attach B]
  change (∑ v : ↥B, f (S.moment v.val 0)) =
    ∑ j ∈ Finset.range (S.degree n + 1), (branchMultiplicity d j : ℝ) * f (m j)
  rw [← ht,Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp

def data (h : RootBounds S.root) : Separation d where
  degree := S.degree
  radial := S.radial
  start := S.start
  finish := S.finish
  mult := branchMultiplicity d
  mult_mono := branch_mono d
  contains := S.contains
  previous := S.previous
  simple_radial := S.radial_simple
  root := S.root
  first := h.1
  spacing := h.2
  eigen := S.eigen
  moment := S.moment
  nonneg := S.moment_nonneg
  unit := S.moment_unit
  symmetry := S.trace_symmetry
  ultraspherical := fun j => (S.family j).toRecurrence
  decomposition := fun n hn _ f => S.axial_sum n hn f

theorem expansion (h : RootBounds S.root) (hR : Rellich S.σ) (hF : FormSpectrum d) :
    (S.data h).DiagonalExpansion := by
  intro a ha
  have ht := S.modes.form_expansion hF a ha
  simp_rw [S.dirichlet_share hR] at ht
  exact ht

theorem rank (hd : 3 ≤ d) (h : RootBounds S.root) (hR : Rellich S.σ)
    (hF : FormSpectrum d) (hW : WeylEigenvalue d) : RankConclusion d :=
  (S.data h).rank hd (S.expansion h hR hF) (ball_weyl hW)

end SeparatedData
end DrumShape
