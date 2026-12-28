-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

/-- Horner evaluation in descending order h = N,...,1 of the
normalized degree-l Bessel partial sum at the squared argument x. -/
def besselPolynomial (l x N : ℕ) : ℚ :=
  (List.range N).foldr (fun k w => 1 - x * w / (4 * (k+1 : ℚ) * (l+k+1 : ℚ))) 1

set_option maxHeartbeats 2000000 in
/-- The six bracketing intervals in the proof of Theorem 6.1, including the
endpoint checks at squared argument 50 for orders zero, one and four. -/
theorem disk_signs :
    0 < besselPolynomial 0 5 15 ∧ 0 < besselPolynomial 0 31 15 ∧
    0 < besselPolynomial 0 50 15 ∧ besselPolynomial 0 6 16 < 0 ∧
    besselPolynomial 0 30 16 < 0 ∧ 0 < besselPolynomial 1 14 15 ∧
    0 < besselPolynomial 1 50 15 ∧ besselPolynomial 1 15 16 < 0 ∧
    besselPolynomial 1 49 16 < 0 ∧ 0 < besselPolynomial 2 26 15 ∧
    besselPolynomial 2 27 16 < 0 ∧ 0 < besselPolynomial 3 40 15 ∧
    besselPolynomial 3 41 16 < 0 ∧ 0 < besselPolynomial 4 50 15 := by
  decide +kernel

/-- On any radial sequence tending to infinity, the terms from the normalized
Rellich identity have a strictly positive limit for nonzero a. -/
theorem rellich_limit (a μ : ℝ) (lam : ℕ → ℝ) (h : Tendsto lam atTop atTop) :
    Tendsto (fun j => 4 * a^2 * lam j / (lam j - μ)) atTop (𝓝 (4 * a^2)) := by
  have ht : Tendsto (fun j => lam j - μ) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (b + μ))] with j hj
    exact le_sub_iff_add_le.mpr hj
  have hz : Tendsto (fun j => μ / (lam j - μ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hl := (tendsto_const_nhds (x := 4 * a^2)).mul ((tendsto_const_nhds (x := (1:ℝ))).add hz)
  simp only [add_zero, mul_one] at hl
  apply hl.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  have hn : lam j - μ ≠ 0 := ne_of_gt hj
  field_simp
  ring

/-- For nonzero a and frequencies tending to infinity, the indicated formula eventually
on a strictly increasing subsequence prevents summability. The remaining terms may have
either sign. -/
theorem rellich_divergence {a μ : ℝ} (ha : a ≠ 0) {lam : ℕ → ℝ}
    (h : Tendsto lam atTop atTop) {u : ℕ → ℝ} {idx : ℕ → ℕ} (hi : StrictMono idx)
    (hu : ∀ᶠ j in atTop, u (idx j) = 4 * a^2 * lam j / (lam j - μ)) :
    ¬ Summable u := by
  intro hs
  have hz := (hs.tendsto_atTop_zero.comp hi.tendsto_atTop).congr' hu
  have he := tendsto_nhds_unique hz (rellich_limit a μ lam h)
  exact (show 0 < 4 * a^2 by positivity).ne he

open Drum in
/-- On the unit ball in dimension at least two, fix a normalized angular factor. Assume
Rellich's identity, normalized modes in spectral order, a constant radial derivative
for the ground state and a strictly increasing subsequence whose radial derivatives are
proportional to that factor almost everywhere for the given measure. For any cutoff above the first eigenvalue,
the series over eigenvalues strictly above the cutoff is nonsummable. -/
theorem rellich_series {d : ℕ} (hd : 2 ≤ d) {σ : Measure (Euc d)} (hr : Rellich σ)
    (Y : Euc d → ℝ) (hY : (∫ x, Y x ^ 2 ∂σ) = 1)
    (u : ℕ → Euc d → ℝ) (hu : ∀ k, BallMode (u k) (dirichletEig0 (ball d) k))
    {a : ℝ} (hg : ∀ᵐ x ∂σ, fderiv ℝ (u 0) x x = a)
    {idx : ℕ → ℕ} (hi : StrictMono idx)
    (hsep : ∀ j, ∃ c : ℝ, ∀ᵐ x ∂σ, fderiv ℝ (u (idx j)) x x = c * Y x)
    {E : ℝ} (hE : dirichletEig0 (ball d) 0 < E) :
    ¬ Summable (fun k => if E < dirichletEig0 (ball d) k then
      2 * |∫ x, Y x * fderiv ℝ (u 0) x x * fderiv ℝ (u k) x x ∂σ| ^ 2 /
        (dirichletEig0 (ball d) k - dirichletEig0 (ball d) 0) else 0) := by
  have hball : IsFiniteVolOpen (ball d) := unitBall_example d
  have hfirst : 0 < dirichletEig0 (ball d) 0 := by
    obtain ⟨b,hb,hp⟩ := core_poincare (show 1 ≤ d by omega) hball
    refine lt_of_lt_of_le hb (le_csInf (eigSet_nonempty (by omega) hball.1
      ⟨0, Metric.mem_ball_self one_pos⟩ 0) ?_)
    rintro m ⟨V,hV,hDim,hupper⟩
    have hne : V ≠ ⊥ := by
      intro hv
      rw [hv] at hDim
      simp at hDim
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hv1,hv2,_⟩ := hV hv
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hv0
    have hsupp : HasCompactSupport (fun x => (v x)^2) :=
      hv2.comp_left (g := fun t : ℝ => t^2) (by norm_num)
    have hm : 0 < mass v :=
      (hv1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hsupp (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
    exact le_of_mul_le_mul_right ((hp v (hV hv)).trans (hupper v hv)) hm
  have ha : a ≠ 0 := by
    intro hz
    have he : (∫ x, normalSq (u 0) x ∂σ) = 0 := by
      calc
        _ = ∫ _ : Euc d, (0:ℝ) ∂σ := by
          apply integral_congr_ae
          filter_upwards [hg] with x hx
          simp only [normalSq,hx,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
        _ = 0 := by simp
    linarith [(hr _ _ (hu 0)).1]
  have hl := (dirichletEig0_tendsto_atTop (show 1 ≤ d by omega)
    (show IsFiniteVolOpen (ball d) from unitBall_example d)).comp hi.tendsto_atTop
  apply rellich_divergence (μ := dirichletEig0 (ball d) 0) ha hl hi
  filter_upwards [hl.eventually (eventually_gt_atTop E)] with j hj
  change E < dirichletEig0 (ball d) (idx j) at hj
  obtain ⟨c,hc⟩ := hsep j
  have hsq : c^2 = 2 * dirichletEig0 (ball d) (idx j) := by
    calc
      c^2 = ∫ x, c^2 * Y x ^ 2 ∂σ := by rw [integral_const_mul, hY, mul_one]
      _ = ∫ x, normalSq (u (idx j)) x ∂σ := by
        apply integral_congr_ae
        filter_upwards [hc] with x hx
        rw [normalSq, hx, mul_pow]
      _ = _ := (hr _ _ (hu (idx j))).1
  have hp : (∫ x, Y x * fderiv ℝ (u 0) x x * fderiv ℝ (u (idx j)) x x ∂σ) = a*c := by
    calc
      _ = ∫ x, (a*c) * Y x ^ 2 ∂σ := by
        apply integral_congr_ae
        filter_upwards [hg,hc] with x hx hy
        rw [hx,hy]
        ring
      _ = _ := by rw [integral_const_mul, hY, mul_one]
  have hpos := sub_pos.mpr (hE.trans hj)
  dsimp only [Function.comp_apply]
  rw [ite_eq_left hj, hp, sq_abs, mul_pow, hsq]
  field_simp
  ring

end DrumShape
