-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.BoundaryData

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {z : Euc d} {P N p μ : Measure (Euc d)} {E : Set (Euc d)} {b : ℝ}

def BallDerivative (ν μ : Measure (Euc d)) (z : Euc d) (g : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ S : Set (Euc d), MeasurableSet S → S ⊆ Metric.closedBall z r →
      |ν.real S - g * μ.real S| ≤ ε * μ.real (Metric.closedBall z r)

theorem cube_inside (hd : 1 ≤ d) (z : Euc d) (A : Frame d) {r : ℝ} (hr : 0 < r) :
    localCube z A r ⊆ Metric.closedBall z ((d:ℝ)*r) := by
  intro y hy
  have hh : gauge (A (y-z)) < r := hy
  have hc : ∀ j, ‖A (y-z) j‖ < r := (pi_norm_lt_iff hr).mp hh
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [Metric.mem_closedBall,dist_eq_norm,← A.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (d:ℝ)*r)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin d, r^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hc j).le 2
    _ = d*r^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith : (d:ℝ) ≤ (d:ℝ)^2) (sq_nonneg _)

theorem zoom_radius (hd : 1 ≤ d) :
    Tendsto (fun r => (d:ℝ)*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.const_mul (d:ℝ)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact mul_pos hp hr

theorem face_pos (d : ℕ) {r : ℝ} (hr : 0 < r) : 0 < faceArea d r := by
  unfold faceArea
  positivity

theorem scale_control (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h)
    (hD : BallDerivative p μ z h)
    (hp : ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      p.real (Metric.closedBall z ((d:ℝ)*r)) ≤ K * faceArea d r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (Metric.closedBall z ((d:ℝ)*r)) ≤ K * faceArea d r := by
  obtain ⟨K,hK,hp⟩ := hp
  refine ⟨K/(h/2),by positivity,?_⟩
  filter_upwards [hp,(zoom_radius hd).eventually (hD (h/2) (half_pos hh))] with r h1 h2
  have hle := (abs_le.mp (h2 _ measurableSet_closedBall (Set.Subset.refl _))).1
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hh)]
  linarith only [h1,hle]

theorem normalized_error (hd : 1 ≤ d) {g : ℝ} (hD : BallDerivative P μ z g)
    (hm : ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (Metric.closedBall z ((d:ℝ)*r)) ≤ K * faceArea d r) (A : Frame d) :
    Tendsto (fun r => (P.real (localCube z A r) - g * μ.real (localCube z A r)) /
      faceArea d r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨K,hK,hmu⟩ := hm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := div_pos (half_pos hε) hK
  filter_upwards [hmu,(zoom_radius hd).eventually (hD _ hδ),self_mem_nhdsWithin]
    with r hR he (hr : 0 < r)
  have he' := he _ (localCube_open z A r).measurableSet (cube_inside hd z A hr)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (face_pos d hr),div_lt_iff₀ (face_pos d hr)]
  apply lt_of_le_of_lt (he'.trans (mul_le_mul_of_nonneg_left hR hδ.le))
  rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']
  exact mul_lt_mul_of_pos_right (half_lt_self hε) (face_pos d hr)

theorem tangent_masses (hd : 1 ≤ d) {h g b : ℝ} (hh : 0 < h)
    (hP : BallDerivative P μ z g) (hp : BallDerivative p μ z h)
    (hμ : ∀ S, μ.real S = N.real S + b*p.real S)
    (hm : ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      p.real (Metric.closedBall z ((d:ℝ)*r)) ≤ K * faceArea d r)
    {A : Frame d}
    (ht : Tendsto (fun r => p.real (localCube z A r) / faceArea d r) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => P.real (localCube z A r) / faceArea d r) (𝓝[>] 0) (𝓝 (g/h)) ∧
    Tendsto (fun r => N.real (localCube z A r) / faceArea d r) (𝓝[>] 0) (𝓝 (1/h-b)) := by
  have hc := scale_control hd hh hp hm
  have hq := normalized_error hd hp hc A
  have hg := normalized_error hd hP hc A
  have hx : Tendsto (fun r => μ.real (localCube z A r) / faceArea d r)
      (𝓝[>] 0) (𝓝 (1/h)) := by
    have hl := (ht.sub hq).div_const h
    rw [sub_zero] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hf := face_pos d hr
    field_simp
    ring
  constructor
  · have hl := hg.add (hx.const_mul g)
    rw [zero_add,← mul_div_assoc,mul_one] at hl
    exact hl.congr' (Eventually.of_forall fun _ => by ring)
  have hl := hx.sub (ht.const_mul b)
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards with r
  rw [hμ]
  ring

end DrumShape
