-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CoverFinite
public import DrumShape.Proofs.PlaceGrid

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped NNReal

variable {V : Set (Euc d)} {σ : Measure (Euc d)} {i : Fin d}

def patchFactor (d : ℕ) : ℝ≥0 := (4*d : ℝ≥0)^(d-1)

theorem triple_ball (hd : 2 ≤ d) (u : Site d) {q : ℝ} (hq : 0 < q) :
    Metric.closedBall u.z (3*((d:ℝ)*q)) ⊆ u.cell (4*d*q) := by
  intro x hx
  have hn : u.radius u.z = 0 := by simp [Site.radius,Site.coords,localCoord,gauge]
  have h := (abs_le.mp (u.radius_bound x u.z)).2
  have hs := Metric.mem_closedBall.mp hx
  have hd' : 0 < (d:ℝ) := by positivity
  change u.radius x < _
  linarith only [hn,h,hs,mul_pos hd' hq]

theorem patch_doubling [IsFiniteMeasure σ] (hd : 2 ≤ d) (u : Site d) {q : ℝ}
    (hq : 0 < q) (h : flatOn V σ i u q) (h' : flatOn V σ i u (4*d*q)) :
    σ (Metric.closedBall u.z (3*((d:ℝ)*q))) ≤ patchFactor d * σ (closure (u.cell q)) := by
  refine (measure_mono ((triple_ball hd u hq).trans subset_closure)).trans ?_
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
  change σ.real (closure (u.cell _)) ≤ (patchFactor d : ℝ) * σ.real (closure (u.cell q))
  rw [h'.1,h.1,faceArea,faceArea,show (2:ℝ)*(4*d*q) = (4*d)*(2*q) by ring,mul_pow]
  simp [patchFactor]

def patchPool (V : Set (Euc d)) (σ : Measure (Euc d)) (i : Fin d) : Set (Site d × ℝ) :=
  {j | 0 < j.2 ∧ flatOn V σ i j.1 j.2 ∧ flatOn V σ i j.1 (4*d*j.2)}

theorem patch_fine (hd : 2 ≤ d) (z : Euc d) (A : Frame d)
    (hz : ∀ᶠ q in 𝓝[>] (0:ℝ), flatOn V σ i ⟨z,A⟩ q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j ∈ patchPool V σ i, (d:ℝ)*j.2 ≤ ε ∧ j.1.z = z := by
  have hp : 0 < (d:ℝ) := by positivity
  have ht : Tendsto (fun q : ℝ => 4*d*q) (𝓝[>] 0) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (4*(d:ℝ))
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact mul_pos (by positivity) hq
  obtain ⟨q,h0,h1,h2⟩ := (hz.and ((ht.eventually hz).and
    (Ioo_mem_nhdsGT (div_pos hε hp) : ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (ε/d)))).exists
  refine ⟨(⟨z,A⟩,q),⟨h2.1,h0,h1⟩,?_,rfl⟩
  exact (mul_comm _ _).trans_le ((lt_div_iff₀ hp).mp h2.2).le

theorem patch_selection [IsFiniteMeasure σ] (hd : 2 ≤ d)
    (hσ : FacetMeasure V σ i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Site d) (q : ι → ℝ),
      Patches V i u q ∧ σ.real univ - δ < ∑ j, faceArea d (q j) := by
  classical
  let s := {z | ∃ A : Frame d, ∀ᶠ q in 𝓝[>] (0:ℝ), flatOn V σ i ⟨z,A⟩ q}
  let B := fun j : Site d × ℝ => closure (j.1.cell j.2)
  have hfin := finite_vitali σ s hσ (patchPool V σ i) (fun _ => patchFactor d)
    (fun j => (d:ℝ)*j.2) (fun j => j.1.z) B
    (fun j hj => closure_minimal (cube_inside (by omega) _ _ hj.1) Metric.isClosed_closedBall)
    (fun j hj => patch_doubling hd j.1 hj.1 hj.2.1 hj.2.2)
    (fun j hj => ?_) (fun _ _ => isClosed_closure)
    (fun z hz => ?_) hδ
  · obtain ⟨F,hF,hdis,harea⟩ := hfin
    let u := fun j : F => j.val.1
    let q := fun j : F => j.val.2
    refine ⟨F,inferInstance,u,q,⟨fun j => (hF _ j.2).1,?_,fun j => (hF _ j.2).2.1.2⟩,?_⟩
    · intro j k hne
      exact (hdis j.2 k.2 (fun he => hne (Subtype.ext he))).mono subset_closure subset_closure
    rw [← Finset.sum_attach F] at harea
    refine harea.trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => (hF _ j.2).2.1.1
  · refine ⟨j.1.z,mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((j.1.cell_open j.2).mem_nhds ?_) subset_closure)⟩
    change gauge (j.1.A (j.1.z-j.1.z)) < j.2
    simpa [gauge] using hj.1
  · obtain ⟨A,hA⟩ := hz
    exact patch_fine hd z A hA

end DrumShape
