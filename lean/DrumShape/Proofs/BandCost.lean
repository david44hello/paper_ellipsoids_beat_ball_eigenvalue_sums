-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.EllipsoidSpeed

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real BallSpectrum

def CostBound (d : ℕ) (K B t : ℝ) : Prop :=
  t ≤ 1/2 ∧ 16*t ≤ variance d/4 ∧
  ∀ L : ℝ, 0 < L → ∀ r : ℝ, t*L = K*r → ∀ E ∈ Icc L (2*L),
    Regular (ellipsoid d t) E →
    response d E t - riesz (ball d) 1 E - B*r^2*bandUnit d L ≤ t*deriv (response d E) t ∧
    ∃ v, FlowRate (ellipsoid d t) 1 E v ∧
      v ≤ -((d:ℝ)+1)*(t*deriv (response d E) t) + B*r^2*bandUnit d L

theorem costs (hd : 3 ≤ d) [NeZero d] (hS : SmoothEigenfunctions d)
    (hF : FormSpectrum d) (h : AxialVariation d) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ 16*C*K^2 ≤ B ∧
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → CostBound d K B t := by
  obtain ⟨H,hH,hcnt⟩ := count_ellipsoid_bound hd
  obtain ⟨D,hD,hv⟩ := axial_rate hd h
  let B := 16*C*K^2 + (8+D) * (2*H*K^2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,le_add_of_nonneg_right (by positivity),?_⟩
  have hvar := variance_pos hd
  filter_upwards [hv,gt_mem_nhds (by norm_num : (0:ℝ)<1/2),
    gt_mem_nhds (by positivity : 0 < variance d/64)] with t ht ht' hsmall h0
  refine ⟨ht'.le,by linarith,?_⟩
  intro L hL r he E hE hreg
  obtain ⟨hf,v,hflow,hv'⟩ := ht E (hL.trans_le hE.1) hreg
  have hu := ellipsoid_adm hd t
  obtain ⟨heq,hn⟩ := occupied_sum (by omega) hu E
  let N := dirichletCount (ellipsoid d t) E
  let M := sumEig (ellipsoid d t) N
  have hP : 0 < bandUnit d L := Real.rpow_pos_of_pos hL _
  have hm : M ≤ H*L*bandUnit d L * (2*L) := by
    refine heq.trans_le ((sub_le_self _ hn).trans ?_)
    exact mul_le_mul (hcnt _ hL _ hE.2 t) hE.2 (hL.trans_le hE.1).le (by positivity)
  have hh : t^2*M ≤ 2*H*K^2 * (r^2*bandUnit d L) := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg t)).trans_eq ?_
    rw [show t^2 * (H*L*bandUnit d L*(2*L)) = 2*H*(t*L)^2*bandUnit d L by ring,he]
    ring
  have hcost (q : ℝ) (hq : 0 ≤ q) (hqd : q ≤ 8+D) :
      q*t^2*M ≤ B*r^2*bandUnit d L := by
    have he' : q*(2*H*K^2) ≤ B :=
      (mul_le_mul_of_nonneg_right hqd (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hh hq,
      mul_le_mul_of_nonneg_right he' (show 0 ≤ r^2*bandUnit d L by positivity)]
  refine ⟨?_,v,hflow,hv'.trans (add_le_add le_rfl (hcost _ hD.le (by linarith)))⟩
  have htay := reverse_trace hd hS hF h0 ht'.le hf
  have heq' : M = (N:ℝ)*E - response d E t := heq
  change response d E t - riesz (ball d) 1 E - 8*t^2*((N:ℝ)*E-response d E t) ≤ _ at htay
  rw [← heq'] at htay
  exact le_trans (sub_le_sub_left (hcost 8 (by norm_num) (by linarith)) _) htay

theorem small_parameter {K B : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → CostBound d K B t) (hk : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℝ, 0 < r → r < sqrt L →
      K*r/L ≤ K*L^(-(1:ℝ)/2) ∧ CostBound d K B (K*r/L) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_sqrt_atTop.eventually_gt_atTop (K/δ)]
    with L hL hl r hr hr'
  have hs := sqrt_pos.mpr hL
  have ht : K*r/L ≤ K / sqrt L := by
    rw [div_le_div_iff₀ hL hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hr'.le hs.le).trans_eq
      (mul_self_sqrt hL.le)) hk.le
  have hp : 0 < K*r/L := by positivity
  have hu : K / sqrt L < δ := (div_lt_iff₀ hs).mpr
    (by linarith only [(div_lt_iff₀ hδ).mp hl])
  refine ⟨?_,hd ?_ hp⟩
  · rw [neg_div,Real.rpow_neg hL.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact ht
  rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  exact ht.trans_lt hu

end DrumShape
