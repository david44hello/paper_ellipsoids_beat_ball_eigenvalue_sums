-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AxisRank
public import DrumShape.Proofs.Endpoint

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable [NeZero d]
theorem ellipsoid_adm (hd : 3 ≤ d) (t : ℝ) : IsFiniteVolOpen (ellipsoid d t) := by
  change IsFiniteVolOpen (diagonalDomain (logAxis d t))
  refine ⟨isOpen_diagonal _, ?_⟩
  rw [axes_domain, (axes_mp (logAxis_det hd t)).measure_preimage_emb (axes_emb _) (ball d)]
  exact (unitBall_example d).2

omit [NeZero d] in
theorem finite_trace (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (E : ℝ) (J : Finset ℕ) :
    ∑ i ∈ J, (E - dirichletEig0 U i) ≤ riesz U 1 E := by
  rw [riesz_finite hd hU (σ := 1) zero_lt_one E]
  simp only [Real.rpow_one]
  calc
    _ ≤ ∑ i ∈ J, max (E - dirichletEig0 U i) 0 :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ J ∪ Finset.range (dirichletCount U E), max (E - dirichletEig0 U i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => le_max_right _ _)
    _ = _ := by
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro i _ hi
      have hle := not_lt.mp (mt Finset.mem_range.mpr hi)
      have he : E < dirichletEig0 U i := by
        simpa [dirichletEig] using (dirichletCount_lt_iff_lt_eig hd hU (E := E)
          (n := i+1) (by omega)).mp (Nat.lt_succ_of_le hle)
      exact max_eq_right (sub_nonpos.mpr he.le)

theorem transported_trace (hd : 3 ≤ d) (t E : ℝ) {e : ℕ → ℝ}
    (M : ExpansionMatrix (dirichletEig0 (ellipsoid d t)) e) (J : Finset ℕ) :
    ∑ i ∈ J, (E - e i) ≤ riesz (ellipsoid d t) 1 E := by
  have hd' : 1 ≤ d := by omega
  have hU := ellipsoid_adm hd t
  have hm := dirichletEig0_mono hd' hU.1 ⟨0, origin_diagonal (logAxis d t)⟩
  have ht := transport_trace M hm J (fun _ => 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) J.card (by simp)
  simp only [one_mul] at ht
  refine le_trans ?_ (finite_trace hd' hU E (Finset.range J.card))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
  exact sub_le_sub_left ht _

end DrumShape
