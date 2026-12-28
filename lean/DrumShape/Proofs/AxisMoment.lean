-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Mult
public import DrumShape.Proofs.FormBasis

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem coefficient_functionals {P : ℕ → ℝ → ℝ} (h : LinearIndependent ℝ P) :
    ∃ D : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ k l, D k (P l) = if k = l then 1 else 0 := by
  let A : (ℕ →₀ ℝ) →ₗ[ℝ] (ℝ → ℝ) := Finsupp.linearCombination ℝ P
  have hA : Function.Injective A := h
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨fun k => (FunLike.evalLinearMap ℝ (ℕ →₀ ℝ) k).comp B,fun k l => ?_⟩
  have he := DFunLike.congr_fun hB (Finsupp.single l 1)
  simp only [LinearMap.comp_apply,A,Finsupp.linearCombination_single,one_smul,
    LinearMap.id_apply] at he
  change B (P l) k = _
  rw [he]
  simp [Finsupp.single_apply]

def MonicFamily.toRecurrence {α : ℝ} (G : MonicFamily α) : Recurrence α :=
  ⟨G.P,(coefficient_functionals G.independent).choose,
    (coefficient_functionals G.independent).choose_spec,G.recurrence⟩

namespace SeparatedData
variable [NeZero d] (S : SeparatedData d)

def moment (i : ℕ) (k : Fin d) := ∫ x, (x k)^2 ∂S.ρ i

theorem moment_nonneg (i : ℕ) (k : Fin d) : 0 ≤ S.moment i k :=
  integral_nonneg fun _ => sq_nonneg _

theorem moment_unit (i : ℕ) : ∑ k, S.moment i k = 1 := by
  have := S.probability i
  have hi (k : Fin d) : Integrable (fun x : Euc d => (x k)^2) (S.ρ i) := by
    have hc : Continuous (fun x : Euc d => (x k)^2) := by fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [S.onSphere i] with x hx
    have hk : |x k| ≤ 1 := by
      rw [← hx,← Real.norm_eq_abs]
      exact PiLp.norm_apply_le x k
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr (by simpa using hk : |x k| ≤ |(1:ℝ)|)).trans_eq (one_pow _)
  unfold moment
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  calc
    _ = ∫ _x, (1:ℝ) ∂S.ρ i := by
      apply integral_congr_ae
      filter_upwards [S.onSphere i] with x hx
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx,one_pow] at h
      simpa only [Real.norm_eq_abs,sq_abs] using h.symm
    _ = 1 := by simp

theorem trace_symmetry (n : ℕ) (hn : 1 ≤ n) (k : Fin d) :
    (∑ i ∈ Finset.Ico (S.start (S.degree n) (S.radial n))
        (S.finish (S.degree n) (S.radial n)), S.moment i k) =
      ∑ i ∈ Finset.Ico (S.start (S.degree n) (S.radial n))
        (S.finish (S.degree n) (S.radial n)), S.moment i 0 := by
  obtain ⟨c,hc⟩ := S.addition n hn
  unfold moment
  rw [hc (fun x => (x k)^2) (by fun_prop),hc (fun x => (x 0)^2) (by fun_prop),
    S.invariant k (fun t => t^2) (by fun_prop)]

theorem radial_simple (n : ℕ) (hn : 1 ≤ n) (h0 : S.degree n = 0) :
    S.finish (S.degree n) (S.radial n) = S.start (S.degree n) (S.radial n) + 1 := by
  obtain ⟨e,_⟩ := S.branch n hn
  have he := (Fintype.card_congr e).symm
  rw [Fintype.card_sigma,Fintype.card_coe,Nat.card_Ico] at he
  simp only [Fintype.card_fin] at he
  have hsum : ∑ j : Fin (S.degree n + 1), branchMultiplicity d j.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range (branchMultiplicity d), h0]
    simp [branchMultiplicity]
  rw [hsum] at he
  omega

theorem mode_at (i : ℕ) : BallMode (S.modes.fn i) (dirichletEig0 (ball d) i) := by
  refine ⟨S.smooth i,S.modes.wall i,?_,S.pde i⟩
  simpa [sq] using S.modes.orth i i

theorem dirichlet_share (hR : Rellich S.σ) (i : ℕ) (k : Fin d) :
    (∫ x in ball d, (pd k (S.modes.fn i) x)^2) = dirichletEig0 (ball d) i * S.moment i k := by
  obtain ⟨c,hc⟩ := S.normal i
  have := S.probability i
  obtain ⟨hTotal,hk⟩ := hR _ _ (S.mode_at i)
  have he := hc (fun _ => 1) continuous_const
  simp only [one_mul,hTotal,integral_const,probReal_univ,one_smul,mul_one] at he
  have ht := hc (fun x => (x k)^2) (by fun_prop)
  rw [hk,← he] at ht
  unfold moment
  linarith only [ht]

end SeparatedData
end DrumShape
