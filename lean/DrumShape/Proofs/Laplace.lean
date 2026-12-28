-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Approximate

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical
variable {U : Set (Euc d)} {t : ℝ}

def laplaceStep (t a : ℝ) := (Ici a).indicator (fun x => Real.exp (-(t*x)))

theorem step_laplace (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (laplaceStep t a) (Ioi 0) ∧
      (∫ x in Ioi 0, laplaceStep t a x) = Real.exp (-t * a) / t := by
  have he : Ioi (0:ℝ) ∩ Ici a =ᵐ[volume] Ioi a := by
    filter_upwards [Ioi_ae_eq_Ici (a := a) (μ := volume)] with x hx
    change (a < x) ↔ (a ≤ x) at hx
    simp only [mem_inter_iff,mem_Ioi,mem_Ici]
    rw [← hx]
    exact ⟨And.right,fun h => ⟨ha.trans_lt h,h⟩⟩
  have hv := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  unfold laplaceStep
  constructor
  · simpa only [neg_mul] using hv.indicator (measurableSet_Ici (a := a))
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set he]
  simp only [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
  ring

theorem step_expansion (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) (t x : ℝ) :
    Real.exp (-(t*x)) * (dirichletCount U x : ℝ) =
      ∑' k, laplaceStep t (dirichletEig0 U k) x := by
  obtain ⟨K,hK⟩ := Records.exists_eig_gt hd hu x
  rw [Records.dirichletCount_eq_sum_of_le (Records.nonEmpty_of_isFiniteVolOpen hu) hK le_rfl,
    Finset.mul_sum,tsum_eq_sum (s := Finset.range K)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [laplaceStep,Set.indicator,mem_Ici]
  · intro i hi
    have h := hK i (not_lt.mp (mt Finset.mem_range.mpr hi))
    exact indicator_of_notMem (show x ∉ Ici (dirichletEig0 U i) from not_le.mpr h) _

theorem count_transform (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) (ht : 0 < t) :
    IntegrableOn (fun x => Real.exp (-(t*x)) * (dirichletCount U x : ℝ)) (Ioi 0) ∧
    (∫ x in Ioi 0, Real.exp (-(t*x)) * (dirichletCount U x : ℝ)) = heatTrace U t / t := by
  let F := fun k => laplaceStep t (dirichletEig0 U k)
  have hs := HeatDomain.hasSum_heatTrace hd hu.1
    (Set.ne_empty_iff_nonempty.mp (Records.nonEmpty_of_isFiniteVolOpen hu)) hu.2.2.ne ht
  have hS : HasSum (fun k => Real.exp (-t * dirichletEig0 U k)) (heatTrace U t) := by
    have hh : heatTrace U t = ∫ x in U, HeatDomain.kernel U t x x :=
      HeatDomain.heatTrace_eq_integral hd hu.1 hu.2.2.ne ht
    rw [hh]
    exact hs
  have hi (i) : IntegrableOn (F i) (Ioi 0) := (step_laplace ht (dirichletEig0_nonneg U i)).1
  have hv (i) : (∫ x in Ioi 0, F i x) = Real.exp (-t * dirichletEig0 U i)/t :=
    (step_laplace ht (dirichletEig0_nonneg U i)).2
  have hn (i x) : ‖F i x‖ = F i x := by
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hf : Summable (fun k => ∫ x in Ioi 0, ‖F k x‖) := by
    simp_rw [hn,hv]
    exact hS.summable.div_const _
  have ha := hasSum_integral_of_summable_integral_norm hi hf
  simp_rw [hv] at ha
  have he := ha.unique (hS.div_const t)
  have hi' : 0 < heatTrace U t :=
    lt_of_lt_of_le (Real.exp_pos (-t * dirichletEig0 U 0))
      (le_hasSum hS 0 (fun j _ => (Real.exp_pos _).le))
  simp_rw [step_expansion hd hu]
  refine ⟨?_,he⟩
  by_contra hno
  exact (div_pos hi' ht).ne' (he.symm.trans (integral_undef hno))

end DrumShape
