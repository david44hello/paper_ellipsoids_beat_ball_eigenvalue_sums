-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Damping

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical
variable {U : Set (Euc d)} {γ : ℝ}

def damped (U : Set (Euc d)) (x : ℝ) := Real.exp (-x) * energyDeficit U 0 x

def targetWeight (γ : ℝ) := (Ioo (0:ℝ) 1).indicator
  (fun x => γ * Real.exp x * weight γ x)

theorem target_integrable (hγ : 0 < γ) : IntegrableOn (targetWeight γ) (Ioi 0) := by
  have h := (weight_integral hγ).1
  have hi : IntegrableOn (fun x => γ * Real.exp x * weight γ x) (Ioo 0 1) := by
    have hc : Continuous (fun x : ℝ => γ * Real.exp x) := by fun_prop
    apply Integrable.bdd_mul h hc.aestronglyMeasurable (c := γ * Real.exp 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2.le) hγ.le
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr hi).integrableOn

theorem target_identity (hAL : LiftIdentity d) (hU : IsFiniteVolOpen U) (hγ : 0 < γ) :
    IntegrableOn (fun x => targetWeight γ x * damped U x) (Ioi 0) ∧
    (∫ x in Ioi 0, targetWeight γ x * damped U x) = excess γ U := by
  obtain ⟨hi,he⟩ := excess_mix hAL hU hγ
  let g := fun x => γ * (weight γ x * energyDeficit U 0 x)
  have hfun : (fun x => targetWeight γ x * damped U x) = (Ioo (0:ℝ) 1).indicator g := by
    ext x
    unfold targetWeight damped g
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hx,indicator_of_mem hx,Real.exp_neg]
      field_simp
    · simp [hx]
  rw [hfun]
  refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr (hi.const_mul γ)).integrableOn,?_⟩
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
  unfold g
  rw [integral_const_mul]
  exact he.symm

def heatScale (d : ℕ) (t : ℝ) := t * (4 * Real.pi * t) ^ ((d:ℝ)/2)

/-- Laplace transform of the unnormalized closed counting deficit. -/
def TraceRepresentation (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ t : ℝ, 0 < t →
    IntegrableOn (fun x => Real.exp (-(t*x)) * energyDeficit U 0 x) (Ioi 0) ∧
    (∫ x in Ioi 0, Real.exp (-(t*x)) * energyDeficit U 0 x) = traceLoss U t / heatScale d t

def expPoly (I : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) := ∑ a ∈ I, c a * Real.exp (-(a*x))

theorem poly_integrable {I : Finset ℝ} (hI : ∀ a ∈ I, 0 < a) (c : ℝ → ℝ) :
    IntegrableOn (expPoly I c) (Ioi 0) := by
  unfold expPoly
  refine integrable_finsetSum _ fun a ha => ?_
  simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hI a ha)) 0).const_mul (c a)

def fromPoly (d : ℕ) (I : Finset ℝ) (c : ℝ → ℝ) (hI : ∀ a ∈ I, 0 < a) : HeatSum :=
  ⟨I,fun a => c a / heatScale d (a+1),fun a ha => add_pos (hI a ha) one_pos⟩

theorem poly_identity (htr : TraceRepresentation d) (hU : IsFiniteVolOpen U)
    {I : Finset ℝ} (hI : ∀ a ∈ I, 0 < a) (c : ℝ → ℝ) :
    IntegrableOn (fun x => expPoly I c x * damped U x) (Ioi 0) ∧
    (∫ x in Ioi 0, expPoly I c x * damped U x) = (fromPoly d I c hI).value U := by
  let f := fun a x => c a * (Real.exp (-((a+1)*x)) * energyDeficit U 0 x)
  have hf (a) (ha : a ∈ I) : IntegrableOn (f a) (Ioi 0) :=
    (htr U hU _ (add_pos (hI a ha) one_pos)).1.const_mul _
  have he : (fun x => expPoly I c x * damped U x) = fun x => ∑ a ∈ I, f a x := by
    ext x
    unfold expPoly damped
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold f
    rw [show -((a+1)*x) = -(a*x) + -x by ring,Real.exp_add]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ hf,?_⟩
  rw [integral_finsetSum I hf]
  unfold HeatSum.value fromPoly
  refine Finset.sum_congr rfl fun a ha => ?_
  unfold f
  rw [integral_const_mul,(htr U hU _ (add_pos (hI a ha) one_pos)).2]
  ring

theorem approximate_positive (hd : 2 ≤ d) (hAL : LiftIdentity d)
    (hc : SignedCount d) (htr : TraceRepresentation d) (hγ : 0 < γ)
    {η : ℝ} (hη : 0 < η) :
    ∃ J : HeatSum, ∀ U : Set (Euc d), IsFiniteVolOpen U →
      |J.value U - excess γ U| ≤ η * loss U 1 := by
  obtain ⟨K,hK,h⟩ := damped_count hd hc
  obtain ⟨I,c,hI,herr⟩ := exponentials_dense_proof (targetWeight γ) (target_integrable hγ)
    (η/K) (div_pos hη hK)
  refine ⟨fromPoly d I c hI,?_⟩
  intro U hu
  obtain ⟨ht,het⟩ := target_identity hAL hu hγ
  obtain ⟨hp,hep⟩ := poly_identity htr hu hI c
  have hD := loss_nonneg U zero_le_one
  have hdiff := (target_integrable hγ).sub (poly_integrable hI c)
  rw [abs_sub_comm,← hep,← het, ← integral_sub ht hp]
  apply le_trans abs_integral_le_integral_abs
  calc
    _ ≤ ∫ x in Ioi (0:ℝ), |targetWeight γ x - expPoly I c x| * (K * loss U 1) := by
      refine setIntegral_mono_on (ht.sub hp).abs (hdiff.abs.mul_const _) measurableSet_Ioi ?_
      intro x hx
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h U hu x hx) (abs_nonneg _)
    _ ≤ η/K * (K * loss U 1) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right herr (mul_nonneg hK.le hD)
    _ = _ := by field_simp

end DrumShape
