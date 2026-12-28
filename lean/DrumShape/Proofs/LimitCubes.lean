-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Mixed

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

variable {J : HeatSum} {D q b : ℝ} {i : Fin d}

theorem limit_cubes (hd : 2 ≤ d) (hB : BridgeLaw d) (hD : 0 < D) (hq : 0 < q)
    (hj : J.Joined i b D q) (hb : 0 < b) : J.LimitCubes i b := by
  intro R U y E hR ho hM hl P N hp
  have hm (z : Euc d) (A : Frame d) (H : Set (Euc d)) (β : ℝ) (hH : ModelWeight i b H β)
      {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) {r w : ℝ} (hr : 0 < r) (hw : 1 ≤ w) :
      β * faceArea d (u*r) - D * Real.exp (-q*w^2) * faceArea d r -
        (10*J.size)*w/((1-u)*r) * miss E (localCoord z A ⁻¹' H) (localCube z A r) ≤
          P.real (localCube z A r) - N.real (localCube z A (u*r)) := by
    have hur := mul_lt_of_lt_one_left hr hu.2
    have h1 : u*r < (u*r+r)/2 := by linarith
    have h2 : (u*r+r)/2 < r := by linarith
    have h3 := mixed_cube hd hB hD hj hb hH hR ho hM hl hp (mul_pos hu.1 hr) h1 h2 hw z A
    rw [show (u*r+r)/2-u*r = ((1-u)*r)/2 by ring] at h3
    refine le_trans (le_of_eq ?_) h3
    have hpos := sub_pos.mpr hu.2
    congr 1
    field_simp
    ring
  constructor
  · refine ⟨fun w => D*Real.exp (-q*w^2),10*J.size,?_,?_⟩
    · have ht : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
      have hh := (Real.tendsto_exp_atBot.comp
        (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))).const_mul D
      rw [mul_zero] at hh
      exact hh
    intro z A u hu w hw r hr
    exact hm z A (halfModel i) b (Or.inl ⟨rfl,rfl⟩) hu hr hw
  intro u hu
  let K := D * 2^(d-1) + (10*J.size)/(1-u)
  have hp₁ := sub_pos.mpr hu.2
  have hs := J.size_nonneg
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,q,hK,hq,?_⟩
  intro z r hr H hH w hw
  let A := LinearIsometryEquiv.refl ℝ (Euc d)
  have h := hm z A H 0 (Or.inr ⟨hH,rfl⟩) hu hr hw
  have hmod : localCoord z A ⁻¹' H = H := by rcases hH with rfl|rfl <;> simp
  rw [hmod,zero_mul,zero_sub,faceArea,mul_pow] at h
  have hL : D*2^(d-1) ≤ K := le_add_of_nonneg_right (by positivity)
  have hR' : 10*J.size/(1-u) ≤ K := le_add_of_nonneg_left (by positivity)
  have hmiss : 0 ≤ miss E H (plain z r) := ENNReal.toReal_nonneg
  have hw' : 0 < w := by linarith
  have hA := mul_le_mul_of_nonneg_right hL
    (by positivity : 0 ≤ Real.exp (-q*w^2)*r^(d-1))
  have hB' := mul_le_mul_of_nonneg_right hR'
    (by positivity : 0 ≤ w/r * miss E H (plain z r))
  apply le_trans _ h
  change _ ≤ -(D * Real.exp (-q*w^2) * (2^(d-1)*r^(d-1))) -
    10*J.size*w/((1-u)*r) * miss E H (plain z r)
  rw [show 10*J.size*w/((1-u)*r) = (10*J.size/(1-u)) * (w/r) by rw [div_mul_div_comm]]
  linarith only [hA,hB']

theorem local_estimate (hd : 2 ≤ d) (hB : BridgeLaw d)
    (hD : MeasureDifferentiation d) (hV : VagueSelection d) (hP : PerimeterStructure d)
    {α : ℝ} (ha : 0 < α)
    (hJ : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → α*loss U 1 ≤ J.value U)
    (hT : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
      (∫ x, J.ell U x) ≤ J.lossFactor * loss U 1)
    {C c : ℝ} (hb : 0 < b) (hC : 0 < C) (hc : 0 < c)
    (hh : J.HalfBound i b C c) (hf : J.ConstantBound d) : J.LocalMass d b := by
  obtain ⟨D,q,hD',hq,hj⟩ := J.join_models hd hC hc hh hf
  exact J.local_of_cubes hd hD hV hP hb (limit_cubes hd hB hD' hq hj hb) ha hJ hT

end HeatSum
end DrumShape
