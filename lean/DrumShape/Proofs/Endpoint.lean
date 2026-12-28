-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Family

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U : Set (Euc d)} {a σ : ℝ} {family : Family}

theorem continuous_weyl (ha : 0 ≤ a) (d : ℕ) : ContinuousAt (fun b => weylConst b d) a := by
  have hG (x : ℝ) (hx : 0 < x) : ContinuousAt Real.Gamma x :=
    (Real.differentiableAt_Gamma (fun m => by
      have := Nat.cast_nonneg (α := ℝ) m
      linarith)).continuousAt
  have hx : 0 < 1+a := by linarith
  have hy : 0 < 1+a+(d:ℝ)/2 := by positivity
  have h := (hG _ hx).comp (show ContinuousAt (fun b : ℝ => 1+b) a by fun_prop)
  have h' : ContinuousAt (fun b => Real.Gamma (1+b+(d:ℝ)/2)) a := by
    have hs : ContinuousAt (fun b : ℝ => 1+b+(d:ℝ)/2) a := by fun_prop
    exact (hG _ hy).comp (f := fun b : ℝ => 1+b+(d:ℝ)/2) hs
  exact h.div (continuousAt_const.mul h') (mul_ne_zero
    (Real.rpow_pos_of_pos (by positivity : 0 < 4*Real.pi) _).ne'
    (Real.Gamma_pos_of_pos hy).ne')

/-- The same finite truncation is used throughout both passages to the
limit, and contains every eigenvalue equal to energy one. -/
def cutoffSum (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (dirichletCount U 1), (max (E-dirichletEig0 U i) 0)^σ

theorem riesz_finite (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (E : ℝ) :
    riesz U σ E = ∑ i ∈ Finset.range (dirichletCount U E),
      (max (E-dirichletEig0 U i) 0)^σ := by
  simp only [riesz,ite_eq_right hσ.ne',rieszMean,ite_eq_right (admissible_ne hU)]
  refine tsum_eq_sum fun k hk => ?_
  have hle := not_lt.mp (mt Finset.mem_range.mpr hk)
  have he : E < dirichletEig0 U k := by
    simpa [dirichletEig] using (dirichletCount_lt_iff_lt_eig hd hU (E := E)
      (n := k+1) (by omega)).mp (by omega)
  rw [max_eq_right (sub_nonpos.mpr he.le),Real.zero_rpow hσ.ne']

theorem cutoffSum_one (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (ha : 0 ≤ a) :
    cutoffSum U a 1 = riesz U a 1 := by
  rcases ha.eq_or_lt with he | he
  · subst a; simp [cutoffSum,riesz]
  · exact (riesz_finite hd hU he 1).symm

theorem count_mono (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) : Monotone (dirichletCount U) := by
  intro x y hxy
  by_cases hn : dirichletCount U x = 0
  · simp [hn]
  have hp : 1 ≤ dirichletCount U x := by omega
  exact (le_dirichletCount_iff_eig_le hd hU hp).mpr
    (((le_dirichletCount_iff_eig_le hd hU hp).mp le_rfl).trans hxy)

theorem cutoffSum_le (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ)
    {E : ℝ} (hE : 1 ≤ E) : cutoffSum U σ E ≤ riesz U σ E := by
  rw [riesz_finite hd hU hσ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (count_mono hd hU hE))
    (fun _ _ _ => Real.rpow_nonneg (le_max_right _ _) _)

theorem cutoffSum_order (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) {E : ℝ} (hE : 1 < E) :
    ContinuousAt (fun b => cutoffSum U b E) a := by
  unfold cutoffSum
  refine tendsto_finsetSum _ fun i hi => ?_
  have hle : dirichletEig0 U i ≤ 1 := by
    simpa [dirichletEig] using (le_dirichletCount_iff_eig_le hd hU
      (n := i+1) (by omega)).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  have hp : 0 < max (E - dirichletEig0 U i) 0 :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  exact continuousAt_const.rpow continuousAt_id (Or.inl hp.ne')

theorem cutoffSum_energy (U : Set (Euc d)) (ha : 0 ≤ a) :
    ContinuousAt (cutoffSum U a) 1 := by
  change ContinuousAt (fun E => cutoffSum U a E) 1
  unfold cutoffSum
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [Real.rpow_zero]
    exact continuousAt_const
  · refine tendsto_finsetSum _ fun i hi => ?_
    exact ((continuousAt_id.sub continuousAt_const).max continuousAt_const).rpow
      continuousAt_const (Or.inr h)

theorem sharp_closed (hd : 1 ≤ d) (ha : 0 ≤ a) (hl : 1 ≤ bestRatio d family a)
    (hu : ∀ σ : ℝ, a < σ → bestRatio d family σ = 1) :
    bestRatio d family a = 1 := by
  apply ratio_eq_one ha hl
  intro V hV
  have hbound (E : ℝ) (hE : 1 < E) :
      cutoffSum V a E ≤ weylConst a d * vol V * E ^ ((d:ℝ)/2+a) := by
    have hp : 0 < E := by linarith
    have ht : ContinuousAt (fun σ => weylConst σ d * vol V * E ^ ((d:ℝ)/2+σ)) a :=
      ((continuous_weyl ha d).mul continuousAt_const).mul
        (continuousAt_const.rpow (continuousAt_const.add continuousAt_id) (Or.inl hp.ne'))
    refine le_of_tendsto_of_tendsto ((cutoffSum_order hd hV.1 hE).continuousWithinAt
      (s := Ioi a)) (ht.continuousWithinAt (s := Ioi a)) ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : a < σ)
    exact (cutoffSum_le hd hV.1 (ha.trans_lt hσ) hE.le).trans
      (sub_nonneg.mp (family_sharp hd (ha.trans hσ.le) (hu σ hσ) hV hp))
  have hc : ContinuousAt (fun E : ℝ => weylConst a d * vol V * E ^ ((d:ℝ)/2+a)) 1 :=
    continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero))
  have hlim := le_of_tendsto_of_tendsto
    ((cutoffSum_energy V ha).continuousWithinAt (s := Ioi 1))
    (hc.continuousWithinAt (s := Ioi 1))
    (show ∀ᶠ E in 𝓝[>] (1:ℝ), cutoffSum V a E ≤ weylConst a d * vol V * E ^ ((d:ℝ)/2+a)
      from Filter.mem_of_superset self_mem_nhdsWithin hbound)
  simp only [cutoffSum_one hd hV.1 ha,Real.one_rpow,mul_one] at hlim
  exact sub_nonneg.mpr hlim

end DrumShape
