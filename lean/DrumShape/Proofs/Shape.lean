-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Value

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics

/-- The two parts used from the compactness argument, in unit-volume variables. -/
def CompactnessStep (d : ℕ) : Prop :=
  ∀ (Y : Set (Euc d) → ℝ) (b c : ℝ), 0 < b → 0 < c →
    (∀ U, IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ Y U) →
    ProfileLower Y b →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop,
      ∀ U, UnitDomain U → b * ballArea d - ε ≤ energyCost Y E U) ∧
    ∀ U : ℝ → Set (Euc d), (∀ᶠ E in atTop, UnitDomain (U E)) →
      Tendsto (fun E => energyCost Y E (U E)) atTop (𝓝 (b * ballArea d)) →
      Tendsto (fun E => distanceToBall (U E) (normalizedBall d)) atTop (𝓝 0)

theorem shape_of_normalized {γ s c : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    (hc : 0 < c) (hX : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ excess γ U)
    (hP : 0 < ballArea d) (hB : UnitDomain (normalizedBall d)) (hFL : BallAsymptotic d γ)
    (hcomp : CompactnessStep d) (hprof : ProfileLower (d := d) (excess γ) s)
    (hf : Tendsto (normOpt d γ) atTop (𝓝 (s * ballArea d))) : Expansion d γ s := by
  obtain ⟨hl,hu⟩ := hcomp (excess γ) s c hs hc hX hprof
  have hne : ∀ᶠ E : ℝ in atTop, E ^ surfacePower d γ ≠ 0 :=
    (eventually_gt_atTop 0).mono fun E hE => (Real.rpow_pos_of_pos hE _).ne'
  refine ⟨hs,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hP
    apply le_of_tendsto_of_tendsto hf hFL
    filter_upwards [eventually_gt_atTop 0] with E hE
    let D := {x : ℝ | ∃ U : Set (Euc d), IsOpen U ∧ volume U = 1 ∧ x = riesz U γ E}
    have hD : BddAbove D := by
      refine ⟨mainTerm d γ E,?_⟩
      rintro x ⟨U,ho,hv,rfl⟩
      obtain ⟨hop,hvol⟩ := dilated_unit (U := U) ⟨ho,hv⟩ (Real.sqrt_pos.mpr hE)
      have hnon := (mul_nonneg hc.le (loss_nonneg _ (by norm_num : (0:ℝ) ≤ 1))).trans
        (hX _ hop (hvol.trans_lt ENNReal.ofReal_lt_top).ne)
      have hh := scaling_excess hE hγ U
      rw [show vol U = 1 by simp [vol,hv],mul_one] at hh
      exact sub_nonneg.mp (hh.symm ▸ mul_nonneg (Real.rpow_nonneg hE.le γ) hnon :
        0 ≤ weylConst γ d * E ^ ((d:ℝ)/2 + γ) - riesz U γ E)
    have hb : riesz (normalizedBall d) γ E ≤ optimum d γ E :=
      le_csSup hD ⟨_,hB.1,hB.2,rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_left hb _) (Real.rpow_nonneg hE.le _)
  · apply (isLittleO_iff_tendsto' (hne.mono fun E he h => (he h).elim)).mpr
    have ht := (tendsto_const_nhds (x := s*ballArea d)).sub hf
    rw [sub_self] at ht
    refine ht.congr' (hne.mono fun E he => ?_)
    change s * ballArea d - normOpt d γ E =
      (optimum d γ E - (mainTerm d γ E - s * ballArea d * E ^ surfacePower d γ)) /
        E ^ surfacePower d γ
    unfold normOpt
    field_simp
    <;> ring
  · intro U hU he
    apply hu U hU
    have he' := (isLittleO_iff_tendsto' (hne.mono fun E hp hz => (hp hz).elim)).mp he
    have ht := hf.add he'
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hU,eventually_gt_atTop 0] with E hV hE
    rw [norm_cost hγ hE hV]
    unfold normOpt
    ring

/-- Approximants with small loss error. The remaining inputs are
the recovery sequence and the profile bound for each approximant. -/
def Approximants (d : ℕ) (γ c : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0:ℝ) 1, 0 < b q ∧ ∃ Y : Set (Euc d) → ℝ,
    (∀ U, IsOpen U → volume U ≠ ⊤ → |Y U - excess γ U| ≤ q*c*loss U 1) ∧
    ProfileLower Y (b q) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop, ∃ U, UnitDomain U ∧
      energyCost Y E U ≤ b q * ballArea d + ε

theorem shape_pair_limit {γ c : ℝ} (hγ : 0 < γ)
    (hc : 0 < c) (hX : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ excess γ U)
    (hP : 0 < ballArea d) (hB : UnitDomain (normalizedBall d)) (hFL : BallAsymptotic d γ)
    (hcomp : CompactnessStep d) (b : ℝ → ℝ) (happ : Approximants d γ c b) :
    ∃ s, Expansion d γ s ∧ Profiles d γ s ∧ Tendsto b (𝓝[>] 0) (𝓝 s) := by
  have hs : ∀ q ∈ Ioo (0:ℝ) 1, 0 < b q * ballArea d ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ E in atTop, b q * ballArea d - ε ≤ (1+q)*normOpt d γ E ∧
        (1-q)*normOpt d γ E ≤ b q * ballArea d + ε := by
    intro q hq
    obtain ⟨hb,Y,hy,hprof,hu⟩ := happ q hq
    have hrel := relative_from_loss hq.1.le hX hy
    have hqm := sub_pos.mpr hq.2
    have hco : ∀ U, IsOpen U → volume U ≠ ⊤ → ((1-q)*c)*loss U 1 ≤ Y U := by
      intro U ho hv
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hX U ho hv) hqm.le).trans (hrel U ho hv).1
    have hl := (hcomp Y (b q) _ hb (mul_pos hqm hc) hco hprof).1
    exact ⟨mul_pos hb hP, transfer_bounds hγ hq hrel (fun ε he => (hl ε he).and (hu ε he))⟩
  obtain ⟨v,hv,hf,ht,_⟩ := relative_squeeze _ (fun q => b q * ballArea d) hs
  let s := v / ballArea d
  have he : s * ballArea d = v := div_mul_cancel₀ v hP.ne'
  have hsp : 0 < s := div_pos hv hP
  have hb : Tendsto b (𝓝[>] 0) (𝓝 s) :=
    (ht.div_const (ballArea d)).congr (fun q => mul_div_cancel_right₀ _ hP.ne')
  have hp : ProfileLower (d := d) (excess γ) s := by
    apply profile_transfer hsp b hb
    intro q hq
    obtain ⟨_,Y,hy,hp,_⟩ := happ q hq
    exact ⟨Y,relative_from_loss hq.1.le hX hy,hp⟩
  exact ⟨s,shape_of_normalized hγ hsp hc hX hP hB hFL hcomp hp (he.symm ▸ hf),hp,hb⟩

theorem shape_pair {γ c : ℝ} (hγ : 0 < γ)
    (hc : 0 < c) (hX : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ excess γ U)
    (hP : 0 < ballArea d) (hB : UnitDomain (normalizedBall d)) (hFL : BallAsymptotic d γ)
    (hcomp : CompactnessStep d) (b : ℝ → ℝ) (happ : Approximants d γ c b) :
    ∃ s, Expansion d γ s ∧ Profiles d γ s := by
  obtain ⟨s,he,hp,_⟩ := shape_pair_limit hγ hc hX hP hB hFL hcomp b happ
  exact ⟨s,he,hp⟩

end DrumShape
