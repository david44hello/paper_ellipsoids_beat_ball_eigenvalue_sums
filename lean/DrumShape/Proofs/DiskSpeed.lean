-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskExp
public import DrumShape.Proofs.NormalPair

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real Asymptotics

theorem wave_two (m : ℕ) (θ : ℝ) :
    deriv (deriv (wave m)) θ = -(m:ℝ)^2 * wave m θ := by
  have he : deriv (wave m) = fun x => -(m:ℝ) * sin (m*x) := by
    ext x
    exact ((hasDerivAt_id' x).const_mul (m:ℝ)).cos.deriv.trans (by ring)
  rw [he]
  exact ((((hasDerivAt_id' θ).const_mul (m:ℝ)).sin).const_mul (-(m:ℝ))).deriv.trans
    (by unfold wave; ring)

theorem disk_speed (h : CircularVariation) {s : DiskLevels}
    (hr : DiskRieszExpansion s) : DiskVelocityExpansion s := by
  intro γ hγ E hE
  have h' := h 3 10 (by decide) (by decide) γ E hγ.1 hE
  have he : radialWave 3 = disk := by
    ext t x
    simp only [radialWave,wave,disk,radius,Nat.cast_ofNat]
  rw [he] at h'
  obtain ⟨hF,v,b,A,W,hv,hb,h0,hb0,hv0,hA,hW,hk,hp⟩ := h'
  have h1 : deriv v 0 = (-8:ℝ) • b 0 := by
    ext θ
    rw [hv0,wave_two,smul_apply,smul_eq_mul,hb0]
    push_cast
    ring
  refine ⟨fun t => W t (v t), (hp.mono fun t ht => ht.2.2.2).filter_mono nhdsWithin_le_nhds,?_⟩
  exact normal_pair hF (hr γ hγ E hE) hv hb h0 h1 hA hW hk (hp.mono fun _ ht =>
    ⟨ht.1,ht.2.1,ht.2.2.1⟩)

end DrumShape
