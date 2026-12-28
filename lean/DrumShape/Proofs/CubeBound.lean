-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.LocalScale
public import DrumShape.Proofs.LocalLift
public import DrumShape.Proofs.LocalRatio
public import DrumShape.Proofs.CutRiesz

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {σ a R : ℝ}

theorem rim_bound (hd : 2 ≤ d) (ha : 0 < a) (hR : 8 ≤ R) :
    (2*(a*R+3*cutWidth R))^d ≤
      ((2*a)^d + (6*d*(2*(a+3))^(d-1))*shrinking R)*R^d := by
  obtain ⟨_,_,h0,h1,he,_⟩ := cutWidth_props hR
  have hr : 0 < R := by linarith
  let b := a+3*shrinking R
  have hb : 0 < b := by unfold b; positivity
  have hba : b-3*shrinking R = a := by unfold b; ring
  have hsub : box d a ⊆ box d b := by
    intro x hx
    exact lt_trans hx (show a < b by linarith)
  have h := box_shell_volume (a := b) hd (show 0 ≤ 3*shrinking R by positivity)
    (by linarith)
  rw [hba,show vol (box d b \ box d a) = vol (box d b) - vol (box d a) from
      measureReal_sdiff hsub (box_open d a).measurableSet (box_finite d b),
    box_volume d hb,box_volume d ha] at h
  have hb' : b ≤ a+3 := by unfold b; linarith
  have hle := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ 2*b by positivity) (show 2*b ≤ 2*(a+3) by linarith) (d-1)) (by positivity))
  rw [show 2*(a*R+3*cutWidth R) = 2*b*R by unfold b; rw [← he]; field_simp,mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith only [hle]) (by positivity)

theorem scaled_turned (hR : 0 < R) (U : Set (Euc d)) (A : Euc d ≃ₗᵢ[ℝ] Euc d)
    (z : Euc d) (a : ℝ) :
    R^d * vol (scaled R U ∩ turned A z a) = vol (U ∩ turned A (R • z) (a*R)) := by
  rw [scaled_inter hR]
  have he : dilateSet R (turned A z a) = turned A (R • z) (a*R) := by
    ext x
    change A (R⁻¹ • x) ∈ cubeAt z a ↔ A x ∈ cubeAt (R • z) (a*R)
    rw [map_smul]
    change (∀ i, |R⁻¹ * A x i - z i| < a) ↔ (∀ i, |A x i - R * z i| < a*R)
    refine forall_congr' fun i => ?_
    rw [← mul_lt_mul_iff_right₀ hR,show R * |R⁻¹*A x i-z i| = |R*(R⁻¹*A x i-z i)| by
      rw [abs_mul,abs_of_pos hR],mul_sub,mul_inv_cancel_left₀ hR.ne',mul_comm R a]
  rw [he]

theorem cube_bound (hd : 2 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    (hL : SpectralLayers d) (hs : 0 ≤ σ) (ha : 0 < a)
    (hC : 1 ≤ bestRatio d .unrestricted σ) (hc : CubePolya d) (hl : LiftIdentity d) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d →
      ∀ (z : Euc d) (A : Euc d ≃ₗᵢ[ℝ] Euc d), Admissible .unrestricted U → localized .unrestricted σ R U
        (vol (scaled R U ∩ turned A z a)) (vol (turned A z a)) M := by
  let D := 6*d*(2*(a+3))^(d-1)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨M,hM,h⟩ := cut_normalize _ hs hC hD (show 0 ≤ (2*a)^d by positivity) 1
  refine ⟨M,hM,?_⟩
  intro R hR U hV z A hu
  have hr : 0 < R := by linarith
  have ht := zero_lt_one.trans_le (energy_ge hR 1)
  have hw := (cutWidth_props hR).1
  have h0 := (cutWidth_props hR).2.2.1
  let c := a*R+cutWidth R
  let g (x : Euc d) := gauge (A x-R • z)
  have hg : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact (gauge_le_dist _ _).trans_eq ((dist_sub_right _ _ _).trans (A.isometry.dist_eq x y))
  let L := lowerCut g c (cutWidth R)
  let H := upperCut g c (cutWidth R)
  have hL' : L = turned A (R • z) (a*R+3*cutWidth R) := by
    unfold turned
    rw [cube_eq_box _ (by positivity)]
    ext x
    change g x < c+2*cutWidth R ↔ g x < a*R+3*cutWidth R
    rw [show c+2*cutWidth R = a*R+3*cutWidth R by unfold c; ring]
  have hsub : U ∩ H ⊆ U \ (U ∩ turned A (R • z) (a*R)) := by
    intro x hx
    refine ⟨hx.1,fun hh => ?_⟩
    unfold turned at hh
    rw [cube_eq_box _ (by positivity)] at hh
    have hu' : g x < a*R := hh.2
    have h' : c-cutWidth R < g x := hx.2
    unfold c at h'
    linarith
  have hCost : vol (U ∩ H) ≤ (1-vol (scaled R U ∩ turned A z a) + D*shrinking R)*R^d := by
    refine (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hu.1.2.2.ne)).trans ?_
    have hm : MeasurableSet (turned A (R • z) (a*R)) :=
      (cube_finite _ _).1.preimage A.continuous.measurable
    rw [measureReal_sdiff inter_subset_left (hu.1.1.measurableSet.inter hm) hu.1.2.2.ne]
    change vol U - vol (U ∩ turned A (R • z) (a*R)) ≤ _
    rw [hV,← scaled_turned hr,add_mul,sub_mul,one_mul,mul_comm (R^d)]
    exact le_add_of_nonneg_right (by positivity)
  have ha' : Admissible .unrestricted (U ∩ H) ∨ U ∩ H = ∅ := by
    by_cases h' : U ∩ H = ∅
    · exact Or.inr h'
    have ho := hu.1.1.inter (upperCut_open hg c (cutWidth R))
    exact Or.inl ⟨⟨ho,ho.measure_pos volume (ne_empty_iff_nonempty.mp h'),
      (measure_mono inter_subset_left).trans_lt hu.1.2.2⟩,trivial⟩
  refine h R hR U _ _ ENNReal.toReal_nonneg (turned_volume A z ha).le ?_
  have hcut := cut_riesz (by omega) hp hI hL hu.1.1 hu.1.2.2.ne hg c hw one_pos hs
  rw [show 1+jump (cutWidth R) = cutoffEnergy 1 R by simp [cutoffEnergy]] at hcut
  have hW := weylConst_pos hs d
  have hcp := zero_lt_one.trans_le hC
  refine hcut.trans (add_le_add ?_ ((local_ratio (by omega) hs ht ha').trans ?_))
  · refine (polya_piece (by omega) hc hl hs ht (hu.1.1.inter (lowerCut_open hg _ _))
      (show 0 < a*R+3*cutWidth R by positivity)
      (inter_subset_right.trans hL'.subset)).trans ?_
    rw [turned_volume A z ha]
    exact mul_le_mul_of_nonneg_left (rim_bound hd ha hR) (by positivity)
  · rw [mul_assoc (bestRatio d .unrestricted σ) (weylConst σ d)]
    exact mul_le_mul_of_nonneg_left hCost (by positivity)

end DrumShape
