-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Heat

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U V : Set (Euc d)} {t r : ℝ} {x : Euc d}

/-- Brownian bridge formula, van den Berg and Gilkey, Heat content
asymptotics with singular data (2012), p. 7, before (8). Time on paths
is rescaled to the unit interval. A centered isotropic bridge gives
the same law in any orthonormal frame after translation to x. -/
def BridgeLaw (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ μ : Measure C(unitInterval, Euc d),
    IsProbabilityMeasure μ ∧ ∀ (x : Euc d) (A : Euc d ≃ₗᵢ[ℝ] Euc d),
    ∀ U : Set (Euc d), IsOpen U → x ∈ U →
      MeasurableSet (stays x A U) ∧
      HeatDomain.kernel U t x x = (4*Real.pi*t)^(-(d:ℝ)/2) * μ.real (stays x A U)

theorem density_off (hx : x ∉ U) (t : ℝ) : density U t x = 0 := by
  have hz : HeatDomain.kernel U t x x = 0 := HeatDomain.kernel_supported fun h => hx h.1
  simp [density,hx,hz]

/-- The event for a locally larger domain to lose a bridge is
contained in the union of the two loss events for the small domain
and the ball. No regularity of the common boundary is used. -/
theorem density_cut (hb : BridgeLaw d) (hu : IsOpen U) (hv : IsOpen V)
    (ht : 0 < t) (hr : 0 < r) (hx : x ∈ U) (hsub : U ∩ Metric.ball x r ⊆ V) :
    density V t x ≤ density U t x + density (Metric.ball x r) t x := by
  obtain ⟨μ,hμ,hraw⟩ := hb t ht
  let I := LinearIsometryEquiv.refl ℝ (Euc d)
  have h := hraw x I
  have herr (O : Set (Euc d)) (ho : IsOpen O) (hxO : x ∈ O) :
      density O t x = μ.real (stays x I O)ᶜ := by
    have hp : 0 < 4 * Real.pi * t := by positivity
    rw [density,indicator_of_mem hxO,(h O ho hxO).2,neg_div,Real.rpow_neg hp.le,
      ← mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hp _).ne',one_mul,
      probReal_compl_eq_one_sub (h O ho hxO).1]
  have hxB := Metric.mem_ball_self (x := x) hr
  rw [herr V hv (hsub ⟨hx,hxB⟩),herr U hu hx,herr _ Metric.isOpen_ball hxB]
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω hω
  by_cases hωU : ω ∈ stays x I U
  · right
    intro hωB
    exact hω (fun s => hsub ⟨hωU s,hωB s⟩)
  exact Or.inl hωU

def peakCost (d : ℕ) (t : ℝ) :=
  Real.exp (4 / (32*t)) + (4*Real.pi*t)^((d:ℝ)/2) * ((d:ℝ)/Real.pi)^((d:ℝ)/2)

theorem peakCost_pos (d : ℕ) (ht : 0 < t) : 0 < peakCost d t := by
  unfold peakCost
  positivity

theorem ball_density_bound (hd : 1 ≤ d) (ht : 0 < t) (hr : 0 < r) (x : Euc d) :
    density (Metric.ball x r) t x ≤ peakCost d t * Real.exp (-(r^2)/(32*t)) := by
  unfold peakCost
  rw [add_mul]
  rcases le_total r 2 with hsmall | hlarge
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (density_range ht _ _).2.trans
    rw [← Real.exp_add,Real.one_le_exp_iff]
    rw [← add_div]
    exact div_nonneg (by nlinarith) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have hcut : Metric.ball x (2*(r/2)) ⊆ Metric.ball x r := by rw [mul_div_cancel₀ _ two_ne_zero]
  apply (interior_loss hd Metric.isOpen_ball ht (half_pos hr) hcut).trans
  unfold HeatDomain.exitCost
  rw [show -((r/2)^2)/(8*t) = -(r^2)/(32*t) by ring,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) Real.pi_pos
  exact le_mul_of_one_le_right Real.pi_pos.le (by nlinarith)

theorem single_locality (hd : 1 ≤ d) (hb : BridgeLaw d) (hu : IsOpen U)
    (hv : IsOpen V) (ht : 0 < t) (hr : 0 < r) (hx : x ∈ U)
    (hsub : U ∩ Metric.ball x r ⊆ V) :
    density V t x - density U t x ≤ peakCost d t * Real.exp (-(r^2)/(32*t)) := by
  have he := density_cut hb hu hv ht hr hx hsub
  linarith only [he,ball_density_bound hd ht hr x]

/-- Covariance for the pullback by a rigid motion, including exterior points. -/
theorem density_rigid (hb : BridgeLaw d) (ht : 0 < t) (hu : IsOpen U)
    (A : Euc d ≃ₗᵢ[ℝ] Euc d) (v x : Euc d) :
    density ((fun y => v + A y) ⁻¹' U) t x = density U t (v + A x) := by
  let W := (fun y => v + A y) ⁻¹' U
  by_cases hx : v + A x ∈ U
  · obtain ⟨μ,_,h⟩ := hb t ht
    have ho : IsOpen W := hu.preimage (continuous_const.add A.continuous)
    let I := LinearIsometryEquiv.refl ℝ (Euc d)
    have he : stays x I W = stays (v+A x) A U := by
      ext ω
      simp only [stays,I,W,mem_ofPred_eq,mem_preimage,map_add,add_assoc]
      rfl
    rw [density,density,indicator_of_mem (show x ∈ W from hx),indicator_of_mem hx,
      (h x I W ho hx).2,(h (v+A x) A U hu hx).2,he]
  exact (density_off (show x ∉ W from hx) t).trans (density_off hx t).symm

end DrumShape
