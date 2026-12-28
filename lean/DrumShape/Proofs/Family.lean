-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Ratio

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U : Set (Euc d)} {σ : ℝ} {family : Family}
open scoped Pointwise

theorem family_dilate (hU : Admissible family U) {r : ℝ} (hr : 0 < r) :
    Admissible family (dilateSet r U) := by
  refine ⟨admissible_dilate hU.1 hr,?_⟩
  cases family with
  | unrestricted => trivial
  | «stacks» =>
    obtain ⟨hb,hs⟩ := hU.2
    constructor
    · apply (hb.smul₀ r).subset
      intro x hx
      exact ⟨r⁻¹ • x,hx,smul_inv_smul₀ hr.ne' x⟩
    let slice := fun h : ℝ => {x ∈ U | ∀ i : Fin d, i.val = 0 → x i = h}
    have hs' : ∀ᵐ h : ℝ ∂volume, Convex ℝ (slice (r⁻¹ * h)) := by
      rw [ae_iff]
      let B := {h : ℝ | ¬Convex ℝ (slice h)}
      have hB : volume B = 0 := ae_iff.mp hs
      change volume ((fun h : ℝ => r⁻¹ • h) ⁻¹' B) = 0
      rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'),hB,mul_zero]
    filter_upwards [hs'] with h hh
    intro x hx y hy a b ha hb hab
    have him (z : Euc d) (hz : z ∈ dilateSet r U)
        (hz' : ∀ i : Fin d, i.val = 0 → z i = h) :
        r⁻¹ • z ∈ slice (r⁻¹*h) :=
      ⟨hz,fun i hi => show r⁻¹ * z i = r⁻¹*h by rw [hz' i hi]⟩
    have hv := hh (him x hx.1 hx.2) (him y hy.1 hy.2) ha hb hab
    constructor
    · change r⁻¹ • (a • x + b • y) ∈ U
      rw [smul_add,smul_comm r⁻¹ a,smul_comm r⁻¹ b]
      exact hv.1
    · intro i hi
      change a*x i + b*y i = h
      rw [hx.2 i hi,hy.2 i hi,← add_mul,hab,one_mul]

theorem family_nonempty (d : ℕ) (family : Family) : Admissible family (ball d) := by
  cases family with
  | «stacks» => exact ball_stacks d
  | unrestricted => exact ⟨unitBall_example d,trivial⟩

theorem family_sharp (hd : 1 ≤ d) (hs : 0 ≤ σ) (hc : bestRatio d family σ = 1)
    (hu : Admissible family U) {E : ℝ} (hE : 0 < E) :
    0 ≤ energyDeficit U σ E := by
  have hr := Real.sqrt_pos.mpr hE
  have h := sharp_one hd hs hc (family_dilate hu hr)
  rcases hs.eq_or_lt with he | he
  · subst σ
    simp only [riesz,ite_true] at h
    rw [dirichletCount_dilateSet hr, Real.sq_sqrt hE.le,mul_one,vol_dilateSet hr,
      Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hE.le] at h
    unfold energyDeficit
    simp only [riesz,ite_true,add_zero]
    rw [show (1:ℝ)/2*d = (d:ℝ)/2 by ring] at h
    exact sub_nonneg.mpr (by linarith)
  · unfold energyDeficit
    rw [scaling_excess hE he]
    exact mul_nonneg (Real.rpow_nonneg hE.le _) (sub_nonneg.mpr h)

theorem ratio_eq_one (hs : 0 ≤ σ) (hl : 1 ≤ bestRatio d family σ)
    (h : ∀ V : Set (Euc d), Admissible family V → 0 ≤ excess σ V) :
    bestRatio d family σ = 1 := by
  apply le_antisymm _ hl
  refine csSup_le ⟨_,ball d,family_nonempty d family,rfl⟩ ?_
  rintro x ⟨V,hV,rfl⟩
  exact (div_le_one (mul_pos (weylConst_pos hs d) hV.1.vol_pos)).mpr
    (sub_nonneg.mp (h V hV))

theorem sharp_upward (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) (hσ : a < σ)
    (hAL : LiftIdentity d) (hl : 1 ≤ bestRatio d family σ)
    (hc : bestRatio d family a = 1) : bestRatio d family σ = 1 := by
  apply ratio_eq_one (ha.trans hσ.le) hl
  intro V hV
  rw [(hAL V hV.1 a σ ha hσ).2]
  refine mul_nonneg (betaFactor_pos ha hσ).le (setIntegral_nonneg measurableSet_Ioo ?_)
  intro t ht
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    (family_sharp hd ha hc hV ht.1)

end DrumShape
