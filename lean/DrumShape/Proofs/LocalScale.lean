-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.LocalPower
public import DrumShape.Proofs.Pack

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {R : ℝ}

def cutWidth (R : ℝ) := R ^ ((1:ℝ)/3)
def cutoffEnergy (n : ℕ) (R : ℝ) := 1 + n * jump (cutWidth R)

theorem cutWidth_props (hR : 8 ≤ R) : 0 < cutWidth R ∧ cutWidth R ≤ R ∧
    0 < shrinking R ∧ shrinking R ≤ 1 ∧ cutWidth R / R = shrinking R ∧
    1 / R ≤ shrinking R := by
  have h : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hw : 1 ≤ cutWidth R := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/3)
  have hw' : cutWidth R ≤ R := by
    simpa [cutWidth] using Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ)/3 ≤ 1 by norm_num)
  have he : cutWidth R / R = shrinking R := by
    unfold cutWidth shrinking
    rw [show -(2:ℝ)/3 = 1/3-1 by norm_num,Real.rpow_sub h0,Real.rpow_one]
  rw [← he]
  exact ⟨by linarith,hw',by positivity,(div_le_one h0).mpr hw',rfl,
    div_le_div_of_nonneg_right hw h0.le⟩

theorem energy_ge (hR : 8 ≤ R) (n : ℕ) : 1 ≤ cutoffEnergy n R := by
  have hw := (cutWidth_props hR).1
  unfold cutoffEnergy jump
  exact le_add_of_nonneg_right (by positivity)

theorem scaled_inter (hR : 0 < R) (U V : Set (Euc d)) :
    R^d * vol (scaled R U ∩ V) = vol (U ∩ dilateSet R V) := by
  rw [← vol_dilateSet hR]
  congr 1
  ext x
  change ((R⁻¹)⁻¹ • R⁻¹ • x ∈ U ∧ R⁻¹ • x ∈ V) ↔ (x ∈ U ∧ R⁻¹ • x ∈ V)
  rw [inv_inv,smul_inv_smul₀ hR.ne']

theorem scaled_cube (hR : 0 < R) (U : Set (Euc d)) (z : Euc d) (a : ℝ) :
    R^d * vol (scaled R U ∩ cubeAt z a) = vol (U ∩ cubeAt (R • z) (a*R)) := by
  rw [scaled_inter hR]
  have he : dilateSet R (cubeAt z a) = cubeAt (R • z) (a*R) := by
    ext x
    change (∀ i, |R⁻¹ * x i - z i| < a) ↔ (∀ i, |x i - R * z i| < a*R)
    refine forall_congr' fun i => ?_
    rw [← mul_lt_mul_iff_right₀ hR,show R * |R⁻¹*x i-z i| = |R*(R⁻¹*x i-z i)| by rw [abs_mul,abs_of_pos hR],mul_sub,mul_inv_cancel_left₀ hR.ne',mul_comm R a]
  rw [he]

theorem scaled_ball (hR : 0 < R) (U : Set (Euc d)) (z : Euc d) (a : ℝ) :
    R^d * vol (scaled R U ∩ Metric.ball z a) =
      vol (U ∩ Metric.ball (R • z) (a*R)) := by
  rw [scaled_inter hR]
  have he : dilateSet R (Metric.ball z a) = Metric.ball (R • z) (a*R) := by
    ext x
    change dist (R⁻¹ • x) z < a ↔ dist x (R • z) < a*R
    rw [← mul_lt_mul_iff_right₀ hR,dist_eq_norm,dist_eq_norm,
      show R * ‖R⁻¹ • x-z‖ = ‖x-R • z‖ by
        have h := norm_smul R (R⁻¹ • x-z)
        rw [Real.norm_of_nonneg hR.le,smul_sub,smul_inv_smul₀ hR.ne'] at h
        exact h.symm,
      mul_comm R a]
  rw [he]

def CutBound (f : Family) (σ R : ℝ) (U : Set (Euc d)) (x v D : ℝ) (n : ℕ) : Prop :=
  let F := weylConst σ d * (cutoffEnergy n R)^((d:ℝ)/2+σ)
  riesz U σ 1 ≤ F * ((v + D * shrinking R) * R^d) +
    bestRatio d f σ * F * ((1-x + D * shrinking R) * R^d)

theorem cut_normalize (f : Family) {σ D V : ℝ} (hs : 0 ≤ σ)
    (hC : 1 ≤ bestRatio d f σ) (hD : 0 < D) (hV : 0 ≤ V) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 8 ≤ R → ∀ (U : Set (Euc d)) (x v : ℝ),
      0 ≤ x → v ≤ V → CutBound f σ R U x v D n → localized f σ R U x v M := by
  obtain ⟨K,hK,hpow⟩ := local_power ((d:ℝ)/2+σ) n
  let C := bestRatio d f σ
  have hc : 0 < C := zero_lt_one.trans_le hC
  let B := D + K * (V+1+D)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B + C*B,by positivity,?_⟩
  intro R hR U x v hx hv hu
  have hr : 0 < R := by linarith
  let p := (cutoffEnergy n R)^((d:ℝ)/2+σ)
  have hp : p ≤ 1+K*shrinking R := hpow R hR
  have hp' : 1 ≤ p := Real.one_le_rpow (energy_ge hR n) (by positivity)
  have hW := weylConst_pos hs d
  obtain ⟨_,_,h0,h1,_,_⟩ := cutWidth_props hR
  have hprice (y : ℝ) (hy : y ≤ V+1) : p*(y + D*shrinking R) ≤ y+B*shrinking R := by
    have h1' : y + D*shrinking R ≤ V + 1 + D :=
      add_le_add hy (mul_le_of_le_one_right hD.le h1)
    have he : (p-1)*(y + D*shrinking R) ≤ K*shrinking R*(V+1+D) :=
      (mul_le_mul_of_nonneg_left h1' (sub_nonneg.mpr hp')).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    unfold B
    linarith only [he]
  refine ⟨p * (v + D*shrinking R),C * (p * (1-x+D*shrinking R)),?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < weylConst σ d * R^d)]
    refine hu.trans_eq ?_
    unfold p C
    ring
  · exact (hprice v (by linarith)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h0.le))
  · have he := mul_le_mul_of_nonneg_left (hprice (1-x) (by linarith)) hc.le
    change _ ≤ C * (1-x) + _
    linarith only [he,mul_nonneg hb.le h0.le]

end DrumShape
