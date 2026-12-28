-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.ProfileTest
public import DrumShape.Proofs.LocalMass

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {p : Measure (Euc d)} {b : ℝ}

theorem large_perimeter_ball [IsFiniteMeasure p] (_hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, b * p.real univ - ε < b * p.real (Metric.ball 0 r) := by
  have hm : Monotone (fun r : ℝ => Metric.ball (0:Euc d) r) :=
    fun _ _ h => Metric.ball_subset_ball h
  have ht := tendsto_measure_iUnion_atTop (μ := p) hm
  have he : (⋃ r : ℝ, Metric.ball (0:Euc d) r) = univ := by
    ext x
    exact iff_of_true (mem_iUnion.mpr ⟨dist x 0 + 1,Metric.mem_ball.mpr (lt_add_one _)⟩)
      (mem_univ _)
  rw [he] at ht
  have hv : Tendsto (fun r => b * p.real (Metric.ball 0 r)) atTop (𝓝 (b * p.real univ)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top p _)).comp ht).const_mul b
  exact hv.eventually (lt_mem_nhds (sub_lt_self _ hε))

namespace HeatSum

variable (J : HeatSum)

def LimitCubes (i : Fin d) (b : ℝ) : Prop :=
  ∀ (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) (y : ℕ → Euc d) (E : Set (Euc d)),
    Tendsto R atTop atTop →
    (∀ n, IsOpen (U n) ∧ volume (U n) ≠ ⊤) →
    (∃ M : ℝ, ∀ᶠ n in atTop, R n^(1-(d:ℝ)) * (∫ x, J.ell (U n) x) ≤ M) →
    localLimit (fun n => translateSet (scaled (R n) (U n)) (-y n)) E →
    ∀ P N, J.PairLimit R U y P N → CubeEstimates P N E i b

theorem bounded_ell {α : ℝ} (ha : 0 < α)
    (hJ : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → α*loss U 1 ≤ J.value U)
    (hT : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
      (∫ x, J.ell U x) ≤ J.lossFactor * loss U 1)
    {R : ℕ → ℝ} {U : ℕ → Set (Euc d)} (hR : Tendsto R atTop atTop)
    (hU : ∀ n, IsOpen (U n) ∧ volume (U n) ≠ ⊤) {L : ℝ}
    (hL : Tendsto (fun n => R n ^ (1 - (d : ℝ)) * J.value (U n)) atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ᶠ n in atTop, R n^(1-(d:ℝ)) * (∫ x, J.ell (U n) x) ≤ M := by
  refine ⟨|J.lossFactor| * (L+1) / α,?_⟩
  filter_upwards [hR.eventually (eventually_gt_atTop 0),hL.eventually (gt_mem_nhds (lt_add_one _))]
    with n hr hl
  have hp := Real.rpow_nonneg hr.le (1-(d:ℝ))
  have hu := hT _ (hU n).1 (hU n).2
  have he := hu.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (loss_nonneg _ zero_le_one))
  rw [le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hp ha.le),
    mul_le_mul_of_nonneg_left (hJ _ (hU n).1 (hU n).2) (mul_nonneg hp (abs_nonneg J.lossFactor)),
    mul_le_mul_of_nonneg_left hl.le (abs_nonneg J.lossFactor)]

theorem local_of_cubes (hd : 2 ≤ d) (hD : MeasureDifferentiation d) (hV : VagueSelection d)
    (hP : PerimeterStructure d) {i : Fin d} (hb : 0 < b)
    (hlim : J.LimitCubes i b) {α : ℝ} (ha : 0 < α)
    (hJ : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → α*loss U 1 ≤ J.value U)
    (hT : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
      (∫ x, J.ell U x) ≤ J.lossFactor * loss U 1) : J.LocalMass d b := by
  intro R U C L hR hU hL y E hm hf hloc ε hε
  obtain ⟨p,hp,hpt,ht,hiso⟩ := hP E hm hf i
  have he : p.real univ = (perimeter E).toReal := congrArg ENNReal.toReal hpt
  have hfin (n : ℕ) := And.intro (hU n).1 ((hU n).2.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨M,hM⟩ := J.bounded_ell ha hJ hT hR hfin hL
  filter_upwards [large_perimeter_ball (p := p) hb hε,eventually_gt_atTop 0] with r hr hr0
  rw [he] at hr
  by_contra hfail
  have hfreq := not_eventually.mp hfail
  obtain ⟨m,hmono,hm⟩ := extraction_of_frequently_atTop hfreq
  have h1 := hmono.tendsto_atTop
  obtain ⟨n,hn,P,N,hpair⟩ := J.subsequence hV (R ∘ m) (U ∘ m) (y ∘ m)
    (hR.comp h1) (fun j => hfin (m j)) ⟨M,h1.eventually hM⟩
  have h2 := h1.comp hn.tendsto_atTop
  have hpair' : J.PairLimit (R ∘ (m ∘ n)) (U ∘ (m ∘ n)) (y ∘ (m ∘ n)) P N := hpair
  have hc := hlim _ _ _ E (hR.comp h2) (fun j => hfin _) ⟨M,h2.eventually hM⟩
    (fun t ht => (hloc t ht).comp h2) P N hpair'
  have := hpair.1.finite
  have := hpair.2.finite
  have hw := test_lower hb hr0 (measure_domination hd hD hb ht hiso hc)
  have hwt := J.window_limit (hR.comp h2) (fun j => hfin _) hpair' hr0
  obtain ⟨j,hj⟩ := (hwt.eventually (lt_mem_nhds (hr.trans_le hw))).exists
  exact hm (n j) hj.le

end HeatSum
end DrumShape
