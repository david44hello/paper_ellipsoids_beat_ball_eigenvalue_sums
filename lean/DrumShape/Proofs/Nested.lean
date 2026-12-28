-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Frame

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {P N : Measure (Euc d)} {R : ℕ → ℝ} {U : ℕ → Set (Euc d)}
  {y : ℕ → Euc d} {s t r : ℝ}

theorem cube_closure_compact (hd : 1 ≤ d) (z : Euc d) (A : Frame d) (ht : 0 < t) :
    IsCompact (closure (localCube z A t)) :=
  (Metric.isBounded_closedBall.subset (cube_inside hd z A ht)).isCompact_closure

theorem cube_closure_subset (z : Euc d) (A : Frame d) (ht : t < r) :
    closure (localCube z A t) ⊆ localCube z A r := by
  have hc : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  have he : Continuous (fun x => gauge (localCoord z A x)) :=
    hc.comp (A.continuous.comp (continuous_id.sub continuous_const))
  have hs : localCube z A t ⊆ {x | gauge (localCoord z A x) ≤ t} :=
    fun x hx => (show gauge (localCoord z A x) < t from hx).le
  exact fun x hx => lt_of_le_of_lt
    (closure_minimal hs (isClosed_le he continuous_const) hx) ht

theorem local_mismatch (hd : 1 ≤ d) {E : Set (Euc d)} (hlim : localLimit U E)
    (z : Euc d) (A : Frame d) (H : Set (Euc d)) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, miss (U n) H (localCube z A r) ≤ miss E H (localCube z A r) + ε := by
  let L := (d:ℝ)*r + dist z 0 + 1
  have hL : 0 < L := by unfold L; positivity
  let B := Metric.ball (0:Euc d) L
  let Q := localCube z A r
  have hs : Q ⊆ B := by
    intro x hx
    have hh := Metric.mem_closedBall.mp (cube_inside hd z A hr hx)
    exact Metric.mem_ball.mpr ((dist_triangle x z 0).trans_lt (by unfold L;linarith))
  have hf : volume (Q ∩ symmDiff E H) ≠ ⊤ :=
    measure_ne_top_of_subset (inter_subset_left.trans hs) Metric.isBounded_ball.measure_lt_top.ne
  have hf' (n : ℕ) : volume (symmDiff (U n) E ∩ B) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right Metric.isBounded_ball.measure_lt_top.ne
  have hsmall : Tendsto (fun n => vol (symmDiff (U n) E ∩ B)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp (hlim L hL)
    rw [ENNReal.toReal_zero] at h
    exact h
  filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with n hn
  have hss : Q ∩ symmDiff (U n) H ⊆ (Q ∩ symmDiff E H) ∪ (symmDiff (U n) E ∩ B) := by
    intro x hx
    have hB := hs hx.1
    simp only [mem_inter_iff,mem_union,Set.mem_symmDiff] at hx ⊢
    tauto
  have hm := (measureReal_mono hss (measure_union_ne_top hf (hf' n))).trans
    (measureReal_union_le _ _)
  exact hm.trans (add_le_add_right hn.le _)

namespace HeatSum
variable {J : HeatSum}

theorem nested_upper (hd : 1 ≤ d) (hB : BridgeLaw d) (hR : Tendsto R atTop atTop)
    (ho : ∀ n, IsOpen (U n) ∧ volume (U n) ≠ ⊤) (hp : J.PairLimit R U y P N)
    (z : Euc d) (A : Frame d) (_hs : s < t) (ht : t < r) (ht0 : 0 < t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ Ioc (s*R n) (t*R n),
      R n ^ (1-(d:ℝ)) * (∫ x in box d a, J.j (place (R n) (y n) z A ⁻¹' U n) x) ≤
        P.real (localCube z A r) - N.real (localCube z A s) + ε := by
  have hP := hp.1.compact _ (cube_closure_compact hd z A ht0) _ (half_pos hε)
  have hN := hp.2.lower _ (localCube_open z A s) _ (half_pos hε)
  have := hp.1.finite
  have hmono := measureReal_mono (cube_closure_subset z A ht) (measure_ne_top P _)
  filter_upwards [hP,hN,hR.eventually (eventually_gt_atTop 0)] with n hp' hn' hrn a ha
  let Z := viewAt (R n) (y n)
  let S := Z ⁻¹' localCube z A (a/R n)
  have h1 : S ⊆ Z ⁻¹' closure (localCube z A t) :=
    preimage_mono ((cube_mono _ _ ((div_le_iff₀ hrn).mpr ha.2)).trans subset_closure)
  have h2 : Z ⁻¹' localCube z A s ⊆ S :=
    preimage_mono (cube_mono _ _ ((le_div_iff₀ hrn).mpr ha.1.le))
  obtain ⟨hi,hj⟩ := J.parts_integrable (ho n).1 (ho n).2 (R n)
  have hle := (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall fun _ hx => h1 hx)).trans hp'
  have hge := hn'.trans (setIntegral_mono_set hj.integrableOn
    (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall fun _ hx => h2 hx))
  have he := J.place_cost hB (ho n).1 hrn (y n) z A (a/R n)
  rw [div_mul_cancel₀ _ hrn.ne'] at he
  rw [he,← integral_const_mul]
  change (∫ x in S, J.renormalized (R n) (U n) x) ≤ _
  simp_rw [← J.part_difference]
  rw [integral_sub hi.integrableOn hj.integrableOn]
  linarith only [hle,hge,hmono]

end HeatSum
end DrumShape
