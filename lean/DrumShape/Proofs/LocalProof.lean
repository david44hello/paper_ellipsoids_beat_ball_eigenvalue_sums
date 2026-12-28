-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.StackBound
public import DrumShape.Proofs.CubeBound

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {σ a R x v M N : ℝ} {U : Set (Euc d)} {f : Family}

theorem localized.mono (h : localized f σ R U x v M) (hR : 8 ≤ R) (hm : M ≤ N) :
    localized f σ R U x v N := by
  obtain ⟨I,O,hb,h1,h2⟩ := h
  have hs := mul_le_mul_of_nonneg_right hm (cutWidth_props hR).2.2.1.le
  exact ⟨I,O,hb,h1.trans (add_le_add le_rfl hs),h2.trans (add_le_add le_rfl hs)⟩

theorem local_proof (hd : 2 ≤ d) (hs : 0 ≤ σ) (hC : ∀ f, 1 ≤ bestRatio d f σ)
    (hp : SpectralProjection d) (hI : IMS d) (hL : SpectralLayers d)
    (hl : LiftIdentity d) (hc : CubePolya d) (hsh : ShiftCount d)
    (a : ℝ) (ha : 0 < a) : LocalizationStep d σ a := by
  obtain ⟨M,hM,h1⟩ := cube_bound hd hp hI hL hs ha (hC _) hc hl
  obtain ⟨N,hN,h2⟩ := stack_bound hd hp hI hL hs ha (hC _) hsh hl
  refine ⟨M+N,by positivity,?_⟩
  intro R hR U hv z
  refine ⟨fun hu => (h1 R hR U hv z (LinearIsometryEquiv.refl ℝ _) hu).mono hR (le_add_of_nonneg_right hN.le),?_⟩
  intro hu
  obtain ⟨x,hx,h⟩ := h2 R hR U hv z hu
  exact ⟨x,hx,h.mono hR (le_add_of_nonneg_left hM.le)⟩

theorem all_cubes (hd : 2 ≤ d) (hs : 0 ≤ σ) (ha : 0 < a)
    (hC : 1 ≤ bestRatio d .unrestricted σ)
    (hp : SpectralProjection d) (hI : IMS d) (hL : SpectralLayers d)
    (hl : LiftIdentity d) (hc : CubePolya d) : AllCubes d σ a := by
  obtain ⟨M,hM,h⟩ := cube_bound hd hp hI hL hs ha hC hc hl
  refine ⟨2*M,by positivity,?_⟩
  intro R hR U hv hu z A
  obtain ⟨_,_,h1,h2,h3⟩ := h R hR U hv z A hu
  unfold err
  linarith only [h1,h2,h3]

end DrumShape
