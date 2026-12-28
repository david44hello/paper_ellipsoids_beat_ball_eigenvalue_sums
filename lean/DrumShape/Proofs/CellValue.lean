-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Joining
public import DrumShape.Proofs.RepeatPositive
public import DrumShape.Proofs.ProfileEscape

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Integrating the damped count bound gives the upper comparison
at any positive order. In particular this covers order two. -/
theorem excess_control (hd : 2 ≤ d) (hAL : LiftIdentity d) (hc : SignedCount d)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : Set (Euc d), IsFiniteVolOpen U →
      excess γ U ≤ K * loss U 1 := by
  obtain ⟨K,hK,h⟩ := damped_count hd hc
  let W := ∫ x in Ioi (0:ℝ), |targetWeight γ x|
  have hw : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(W+1)*K, by positivity, ?_⟩
  intro U hu
  obtain ⟨ht,het⟩ := target_identity hAL hu hγ
  have hD := loss_nonneg U zero_le_one
  rw [← het]
  apply (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  calc
    _ ≤ ∫ x in Ioi (0:ℝ), |targetWeight γ x| * (K * loss U 1) := by
      refine setIntegral_mono_on ht.abs ((target_integrable hγ).abs.mul_const _)
        measurableSet_Ioi fun x hx => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h U hu x hx) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const,mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hK.le hD)

theorem halfModel_open (i : Fin d) : IsOpen (halfModel i) :=
  isOpen_lt (EuclideanSpace.proj i).continuous continuous_const

def Recovery (Y : Set (Euc d) → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop,
    ∃ U : Set (Euc d), UnitDomain U ∧ energyCost Y E U ≤ b * ballArea d + ε

namespace HeatSum

variable (J : HeatSum)

/-- Take the infimum of corrected trial costs, including the repetition
error. This avoids two successive limits in the cell definition. -/
def trialCosts (i : Fin d) (C c : ℝ) : Set ℝ :=
  {b | ∃ (w a : ℝ) (O : Set (Euc d)), 1 ≤ w ∧ 10*w < a ∧
    matchesCell O (halfModel i) a w ∧
    b = (∫ x in box d a, J.j O x) / faceArea d a + C * Real.exp (-c*w^2)}

theorem trial_nonempty (i : Fin d) (C c : ℝ) : (J.trialCosts i C c).Nonempty :=
  ⟨_,1,11,halfModel i,le_rfl,by norm_num,⟨halfModel_open i,rfl⟩,rfl⟩

def surface (i : Fin d) (C c : ℝ) := sInf (J.trialCosts i C c)

/-- The insertion estimate of Lemma 9.1 for each individual competitor,
after approximating the ball by polytopes. -/
def Repetition (i : Fin d) (C c : ℝ) : Prop :=
  ∀ b ∈ J.trialCosts i C c, Recovery (d := d) J.value b

variable {J} {i : Fin d} {C c : ℝ}

theorem surface_bounds (hp : 0 < ballArea d) (hrep : J.Repetition i C c)
    (hl : ∃ m : ℝ, 0 < m ∧ ∀ᶠ E : ℝ in atTop,
      ∀ U : Set (Euc d), UnitDomain U → m ≤ energyCost J.value E U) :
    0 < J.surface i C c ∧ J.surface i C c ∈ lowerBounds (J.trialCosts i C c) ∧
      Recovery (d := d) J.value (J.surface i C c) := by
  obtain ⟨m,hm,hl⟩ := hl
  have hlow : m/(2*ballArea d) ∈ lowerBounds (J.trialCosts i C c) := by
    intro t ht
    obtain ⟨E,he,V,hv,hV⟩ := (hl.and (hrep t ht _ (half_pos hm))).exists
    rw [div_le_iff₀ (by positivity)]
    linarith only [he V hv,hV]
  have hn := J.trial_nonempty i C c
  have hb := isGLB_csInf hn (show BddBelow (J.trialCosts i C c) from ⟨_,hlow⟩)
  refine ⟨lt_of_lt_of_le (div_pos hm (by positivity)) (hb.2 hlow),hb.1,?_⟩
  intro ε hε
  have hgap : sInf (J.trialCosts i C c) < J.surface i C c + (ε/2)/ballArea d :=
    lt_add_of_pos_right _ (div_pos (half_pos hε) hp)
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt hn hgap
  have ht'' := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add'.mpr ht')
  filter_upwards [hrep t ht _ (half_pos hε)] with E hE
  obtain ⟨U,hu,hU⟩ := hE
  exact ⟨U,hu,by linarith only [hU,ht'']⟩

theorem trial_lower (hfloor : J.surface i C c ∈ lowerBounds (J.trialCosts i C c))
    {a w : ℝ} (hw : 1 ≤ w) (ha : 10*w < a) {O : Set (Euc d)}
    (hO : matchesCell O (halfModel i) a w) :
    (J.surface i C c - C * Real.exp (-c*w^2)) * faceArea d a ≤ ∫ x in box d a, J.j O x := by
  have h : J.surface i C c ≤ (∫ x in box d a, J.j O x) / faceArea d a + C * Real.exp (-c*w^2) :=
    hfloor ⟨w,a,O,hw,ha,hO,rfl⟩
  have hpos : 0 < a := by linarith
  exact (le_div_iff₀ (by unfold faceArea; positivity)).mp (sub_le_iff_le_add.mpr h)

end HeatSum
end DrumShape
