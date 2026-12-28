-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.GroupBands

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real BallSpectrum

/-- Theorem 1.2. Use separated modes with favorable directional
energies above each test energy. The intervals within a group have
exactly the same radius and hence the same deformation parameter. -/
theorem theorem_1_2 [NeZero d] (hd : 3 ≤ d)
    (modes : SeparatedData d) (hz : RootBounds modes.root) (hR : Rellich modes.σ)
    (hF : FormSpectrum d) (hS : SmoothEigenfunctions d)
    (hW : WeylRemainder d) (hV : AxialVariation d) : EnergyConclusion d := by
  let S := (modes.data hz).toSpectrum hd
  have hT : S.TransportLaw := (modes.data hz).transport hd (modes.expansion hz hR hF)
  obtain ⟨b,C,hb,hC,hw⟩ := window_bounds hd hW
  have hv := variance_pos hd
  let K := 12 / variance d
  have hk : 0 < K := by unfold K; positivity
  have hK : 12 ≤ K*variance d := (div_mul_cancel₀ 12 hv.ne').ge
  obtain ⟨B,hB,hB',hc⟩ := costs hd hS hF hV hC hk
  let A := 16*C + 3*B+1
  have ha : 0 < A := by unfold A; positivity
  have hA : 16*C < A := by unfold A; linarith
  let ρ := atomRate d b/16/A
  have hρ : 0 < ρ := by unfold ρ atomRate; positivity
  have he : A*ρ = atomRate d b/16 := mul_div_cancel₀ _ ha.ne'
  obtain ⟨Z,hZ,hbins⟩ := radius_bins hρ
  refine energy_of_band (a := 1) (b := B) (A := A) (ρ := ρ) (c := ρ)
    (C := K+Z) one_pos hB.le hρ hρ (by positivity) (by unfold A; linarith) ?_
  have he' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hunit : Tendsto (bandUnit d) atTop atTop :=
    tendsto_rpow_atTop (by linarith : (0:ℝ) < (d:ℝ)/2-1)
  filter_upwards [hw,hbins,small_parameter hc hk,eventually_ge_atTop 64,
    hunit.eventually (eventually_ge_atTop (32/b)),tendsto_sqrt_atTop.eventually_gt_atTop ρ]
    with L hh hbins' hcost hL hP hrl
  have hbig : 32 ≤ b * bandUnit d L := by
    rw [mul_comm]; exact (div_le_iff₀ hb).mp hP
  obtain ⟨s,hl⟩ := band_selection hd (by linarith : 1 ≤ L) hb hC hh hbig hA hρ he S
  obtain ⟨I,_,hsize,hI⟩ := hbins'
  let J := I.filter fun n => radiusBin ρ n < sqrt L
  have hj (n) (hn : radiusBin ρ n < sqrt L) : n ∈ J := Finset.mem_filter.mpr ⟨hI n hn,hn⟩
  exact s.build_band hd hT hρ hk hK hB' hL hh hl hcost J
    ⟨0,hj 0 (by simpa [radiusBin] using hrl)⟩
    ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hsize) hj
    (fun _ hn => (Finset.mem_filter.mp hn).2)

end DrumShape
