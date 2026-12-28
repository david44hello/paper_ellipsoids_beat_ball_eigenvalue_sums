-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.FiniteCube
public import DrumShape.Proofs.Localize

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

variable {J : HeatSum} {s t r w D q b β : ℝ} {i : Fin d}
  {R : ℕ → ℝ} {U : ℕ → Set (Euc d)} {E H : Set (Euc d)}
  {y : ℕ → Euc d} {P N : Measure (Euc d)}

/-- Apply the two portmanteau bounds to one well-chosen layer in
between the two fixed radii s and r. The error charged to the original
absolute density vanishes by the surface-order mass bound. -/
theorem mixed_cube (hd : 2 ≤ d) (hB : BridgeLaw d) (hD : 0 < D)
    (hj : J.Joined i b D q) (hb : 0 < b) (hH : ModelWeight i b H β)
    (hR : Tendsto R atTop atTop) (ho : ∀ n, IsOpen (U n) ∧ volume (U n) ≠ ⊤)
    (hM : ∃ M : ℝ, ∀ᶠ n in atTop, R n^(1-(d:ℝ)) * (∫ x, J.ell (U n) x) ≤ M)
    (hl : localLimit (fun n => translateSet (scaled (R n) (U n)) (-y n)) E)
    (hp : J.PairLimit R U y P N) (hs : 0 < s) (hst : s < t) (htr : t < r)
    (hw : 1 ≤ w) (z : Euc d) (A : Frame d) :
    β * faceArea d s - D * Real.exp (-q*w^2) * faceArea d r -
      5*w/(t-s) * (miss E (localCoord z A ⁻¹' H) (localCube z A r)*J.size) ≤
      P.real (localCube z A r) - N.real (localCube z A s) := by
  obtain ⟨M,hM⟩ := hM
  let Z := β * faceArea d s - D * Real.exp (-q*w^2) * faceArea d r
  let m := miss E (localCoord z A ⁻¹' H) (localCube z A r)
  let K := 5*w/(t-s)
  have ht0 := hs.trans hst
  have hk : 0 ≤ K := div_nonneg (by linarith) (sub_nonneg.mpr hst.le)
  let Y := P.real (localCube z A r) - N.real (localCube z A s)
  have hnear (δ : ℝ) (hδ : 0 < δ) :
      Z - K * ((m+δ)*J.size) ≤ Y + δ := by
    have hlarge := hR.eventually (eventually_ge_atTop (10*w/s))
    have hup := nested_upper (by omega) hB hR ho hp z A hst htr ht0 δ hδ
    have hmis := local_mismatch (by omega) hl z A (localCoord z A ⁻¹' H) (ht0.trans htr) δ hδ
    let T := J.edgeFactor d*w*(2*r)^(d-2)
    have he : Tendsto (fun n => T / R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
    have he' : Tendsto (fun n => 2*M / R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
    have ht : Tendsto (fun n => Z - T/R n - K * (2*M/R n + (m+δ)*J.size))
        atTop (𝓝 (Z - K * ((m+δ)*J.size))) := by
      simpa only [sub_zero,zero_add] using
        ((tendsto_const_nhds (x := Z)).sub he).sub ((he'.add_const ((m+δ)*J.size)).const_mul K)
    apply le_of_tendsto ht
    filter_upwards [hR.eventually (eventually_gt_atTop 0),hM,hlarge,hup,hmis]
      with n hr hn hbig hu hm
    have hside : 10*w ≤ s*R n := by rw [mul_comm s]; exact (div_le_iff₀ hs).mp hbig
    obtain ⟨a,ha,hlo⟩ := finite_cube hd hB hD hj hb hH (ho n).1 (ho n).2 hr
      hs hst htr hw hside (y n) z A
    refine le_trans ?_ (hlo.trans (hu a ha))
    refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hk)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) hr.le
    exact mul_le_mul_of_nonneg_right hm J.size_nonneg
  have hleft : Tendsto (fun δ => Z - K * ((m+δ)*J.size)) (𝓝[>] (0:ℝ))
      (𝓝 (Z - K * (m*J.size))) := by
    simpa using (show Continuous (fun δ => Z - K * ((m+δ)*J.size)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  have hright : Tendsto (fun δ => Y + δ) (𝓝[>] (0:ℝ)) (𝓝 Y) := by
    simpa using (show Continuous (fun δ : ℝ => Y + δ) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  exact le_of_tendsto_of_tendsto hleft hright (eventually_mem_nhdsWithin.mono hnear)

end HeatSum
end DrumShape
