-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Dilation
public import HeatDomain.FiniteVolume
public import HeatDomain.Locality
public import HeatDomain.Resolution

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical
variable {U : Set (Euc d)} {t : ℝ}

theorem heat_resolution (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (hv : volume U ≠ ⊤) :
    ∃ μ, Resolves U μ := HeatDomain.exists_resolution hd ho hne hv

theorem closed_count_le (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (ht : 0 < t) (E : ℝ) :
    (dirichletCount U E : ℝ) ≤ Real.exp (E*t) *
      ((4*Real.pi*t)^(-(d:ℝ)/2) * vol U) :=
  (HeatDomain.count_le hd ho hv ht E).trans (mul_le_mul_of_nonneg_left
    (HeatDomain.heatTrace_le hd ho hv ht) (Real.exp_pos _).le)

def density (U : Set (Euc d)) (t : ℝ) (x : Euc d) : ℝ :=
  U.indicator (fun _ => (1:ℝ)) x - (4*Real.pi*t)^((d:ℝ)/2) * HeatDomain.kernel U t x x

theorem density_range (ht : 0 < t) (U : Set (Euc d)) (x : Euc d) :
    density U t x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ U
  · have hp : 0 < 4*Real.pi*t := by positivity
    have hq := Real.rpow_pos_of_pos hp ((d:ℝ)/2)
    have h := HeatDomain.kernel_le_peak U ht x x
    rw [neg_div,Real.rpow_neg hp.le] at h
    have hu := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_inv_cancel₀ hq.ne'] at hu
    simp only [density,indicator_of_mem hx,mem_Icc]
    exact ⟨sub_nonneg.mpr hu, sub_le_self _ (mul_nonneg hq.le (HeatDomain.kernel_nonneg _ _ _ _))⟩
  have h0 : HeatDomain.kernel U t x x = 0 := HeatDomain.kernel_supported fun h => hx h.1
  simp [density,hx,h0]

theorem density_integrable (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    IntegrableOn (density U t) U := by
  have ha : IntegrableOn (U.indicator (fun _ => (1:ℝ))) U :=
    (integrableOn_const hv).indicator ho.measurableSet
  exact ha.sub ((HeatDomain.integrable_diag ho hv ht).const_mul _)

theorem density_integral (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    (∫ x in U, density U t x) = traceLoss U t := by
  have h : heatTrace U t = ∫ x in U, HeatDomain.kernel U t x x :=
    HeatDomain.heatTrace_eq_integral hd ho hv ht
  unfold traceLoss
  rw [h]
  calc
    _ = ∫ x in U, (1:ℝ) - (4*Real.pi*t)^((d:ℝ)/2) * HeatDomain.kernel U t x x := by
      exact setIntegral_congr_fun ho.measurableSet fun x hx => by simp [density,hx]
    _ = _ := by
      rw [integral_sub (integrableOn_const hv) ((HeatDomain.integrable_diag ho hv ht).const_mul _),
        integral_const_mul, setIntegral_const]
      simp [vol, Measure.real]

/-- When an entire ball lies in U, comparison with the free kernel
gives the explicit exit estimate at its center. -/
theorem interior_loss (hd : 1 ≤ d) (ho : IsOpen U) (ht : 0 < t) {x : Euc d}
    {r : ℝ} (hr : 0 < r) (hx : Metric.ball x (2*r) ⊆ U) :
    density U t x ≤ (4*Real.pi*t)^((d:ℝ)/2) * HeatDomain.exitCost d r t := by
  have hb : HeatDomain.RegularData (Metric.ball x (2*r)) :=
    ⟨hd, Metric.isOpen_ball, Metric.isBounded_ball, x, Metric.mem_ball_self (by positivity)⟩
  have he := (HeatDomain.free_sub_cost_le_bounded hb ht hr (Set.Subset.refl _) x).trans
    (HeatDomain.kernel_mono ho hx t x x)
  have hs : (4*Real.pi*t)^(-(d:ℝ)/2) - HeatDomain.kernel U t x x ≤ HeatDomain.exitCost d r t := by
    rw [sub_le_comm]
    simpa [TauCeti.heatKernel_apply, HeatDomain.Space, finrank_euclideanSpace_fin] using he
  rw [neg_div,Real.rpow_neg (by positivity : 0 ≤ 4*Real.pi*t)] at hs
  have hp : 0 < (4*Real.pi*t)^((d:ℝ)/2) := by positivity
  have hh := mul_le_mul_of_nonneg_left hs hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hh
  simpa only [density,indicator_of_mem (hx (Metric.mem_ball_self (by positivity)))] using hh

end DrumShape
