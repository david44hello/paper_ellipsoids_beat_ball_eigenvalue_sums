-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Enhanced

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem unit_finite {U : Set (Euc d)} (h : UnitDomain U) : IsFiniteVolOpen U :=
  ⟨h.1,by simp [h.2],by simp [h.2]⟩

theorem norm_first {U : Set (Euc d)} (hu : UnitDomain U) {E : ℝ} (he : 0 < E) :
    energyCost (excess 1) E U = Real.sqrt E * weylConst 1 d * deficit U 1 E := by
  have hw := weylConst_pos zero_le_one d
  have hs := Real.sqrt_pos.mpr he
  have hp := Real.rpow_pos_of_pos he ((d:ℝ)/2+1)
  have h : E ^ ((d:ℝ)/2 + 1) = E ^ surfacePower d 1 * Real.sqrt E := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add he]
    unfold surfacePower
    congr 1
    ring
  have ht := Real.rpow_pos_of_pos he (surfacePower d 1)
  rw [norm_cost one_pos he hu]
  unfold mainTerm deficit
  rw [show vol U = 1 by simp [vol,hu.2],h]
  field_simp
  <;> ring

theorem scale_loss_bound (hd : 2 ≤ d) (hl : MeansLowerOne d)
    {U : Set (Euc d)} (hu : UnitDomain U) {E : ℝ} (he : 0 < E) :
    loss U E⁻¹ ≤ 3 * deficit U 1 E := by
  let a := ((d:ℝ)+2)/(12*E)
  have ha : 0 < a := by unfold a;positivity
  have h := hl U (unit_finite hu) E he
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hh : E⁻¹ ≤ 3*a := by unfold a;field_simp;linarith
  have hx := loss_mono U (inv_pos.mpr he).le hh
  have hy := loss_ratio U ha (by linarith : a ≤ 3*a)
  rw [mul_div_cancel_right₀ _ ha.ne'] at hy
  exact hx.trans (hy.trans (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem test_at_scale (hd : 2 ≤ d) (hl : MeansLowerOne d)
    {U : Set (Euc d)} (hu : UnitDomain U) {E M : ℝ} (he : 0 < E)
    (hb : energyCost (excess 1) E U ≤ M) :
    ∃ u ∈ testFunctions U, Real.sqrt E * cost U E⁻¹ u ≤ 3 * |M| / weylConst 1 d + 1 := by
  have hs := Real.sqrt_pos.mpr he
  have hw := weylConst_pos zero_le_one d
  rw [norm_first hu he] at hb
  have hle : Real.sqrt E * loss U E⁻¹ ≤ 3 * |M| / weylConst 1 d := by
    rw [le_div_iff₀ hw]
    linarith only [hb,le_abs_self M,mul_le_mul_of_nonneg_left
      (scale_loss_bound hd hl hu he) (mul_pos hs hw).le]
  have hstrict : loss U E⁻¹ < (3 * |M| / weylConst 1 d + 1)/Real.sqrt E := by
    rw [lt_div_iff₀ hs]
    linarith
  have hn : (cost U E⁻¹ '' (testFunctions U : Set (Euc d → ℝ))).Nonempty :=
    ⟨_,0,(testFunctions U).zero_mem,rfl⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hle'⟩ := exists_lt_of_csInf_lt hn hstrict
  exact ⟨v,hv,by rw [mul_comm]; exact ((lt_div_iff₀ hs).mp hle').le⟩

theorem grad_integrable {U : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    Integrable (gradSq u) := by
  unfold gradSq
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i u) := (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (pd i u) := hu.2.1.fderiv_apply ℝ _
  exact (show Continuous (fun x => pd i u x ^ 2) by fun_prop).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun x : ℝ => x^2) (by simp))

theorem mismatch_integrable {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    IntegrableOn (fun x => (1-u x)^2) U := by
  have h1 : Integrable u := hu.1.continuous.integrable_of_hasCompactSupport hu.2.1
  have h2 : Integrable (fun x => u x ^ 2) := (show Continuous (fun x => u x ^ 2) from
    (continuous_pow 2).comp hu.1.continuous).integrable_of_hasCompactSupport
    (hu.2.1.comp_left (g := fun x : ℝ => x^2) (by simp))
  simp_rw [sub_sq,one_pow,mul_one]
  exact ((integrableOn_const hU.2.2.ne).sub (h1.integrableOn.const_mul 2)).add h2.integrableOn

end DrumShape
