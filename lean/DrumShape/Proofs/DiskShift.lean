-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.JetPower
public import DrumShape.Proofs.JetSum
public import DrumShape.Proofs.DiskExp

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics Real
namespace BesselTable
variable {z : ℕ → ℕ → ℝ} (B : BesselTable z)

theorem ten_branches (h : DiskZeroBounds z) (hm : ∀ l, StrictMono (z l))
    (hB : B.BergerLaw) :
    ∃ branch : (ℤ × ℕ) → ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ F : ℝ → ℝ,
        (∑ i ∈ Finset.range 10, F (dirichletEig0 (disk t) i)) =
        ∑ k ∈ tenModes, F (branch k t)) ∧
      ∀ k ∈ tenModes,
        quadJet (branch k) (z k.1.natAbs k.2) (B.branchCoeff k thirds third) := by
  have hsym : ∀ k, third (-k) = third k := by
    intro k
    have he : -k ∈ thirds ↔ k ∈ thirds := by
      simp only [thirds,Finset.mem_insert,Finset.mem_singleton]
      omega
    simp only [third,he]
  have he : ∀ k ∈ tenModes, z k.1.natAbs k.2 < 50 := by
    intro k hk
    have hu : k ∈ diskIndices z (z 1 1) := by
      rw [modes_through_last h hm,modes_through_fifty h hm]
      exact hk
    exact lt_of_le_of_lt hu h.hf.2
  obtain ⟨b,hb,hq⟩ := hB thirds third (fun k hk => ite_eq_right hk) hsym
    (by norm_num [third,thirds]) 50 tenModes (modes_through_fifty h hm) he
  rw [show tenModes.card = 10 by decide] at hb
  simp only [radial_third] at hb
  exact ⟨b,hb,fun k hk => hq k hk (third_vanish _)⟩

theorem disk_jets (h : DiskZeroBounds z) (hm : ∀ l, StrictMono (z l))
    (hsep : DiskSeparation z) (hB : B.BergerLaw) :
    ClusterExpansion h.toDiskLevels ∧ DiskRieszExpansion h.toDiskLevels := by
  obtain ⟨b,hb,hq⟩ := B.ten_branches h hm hB
  let s := fun k : ℤ × ℕ => z k.1.natAbs k.2
  let c := fun k => B.branchCoeff k thirds third
  constructor
  · have hh : quadJet (fun t => sumEig (disk t) 10) (sumEig (disk 0) 10)
        h.toDiskLevels.quadratic := by
      refine quadJet.sum (S := tenModes) (f := b) (s := s) (c := c) hq
        (hb.mono fun _ ht => ht id) ?_
      simpa [c,DiskZeroBounds.toDiskLevels,DiskLevels.quadratic] using
        (B.ten_sum (fun _ => 1)).symm
    rw [disk_zero] at hh
    exact hh
  intro γ hγ E hE
  have hlt (k : ℤ × ℕ) (hk : k ∈ tenModes) : s k < E := by
    have hu : k ∈ diskIndices z (z 1 1) := by
      rw [modes_through_last h hm,modes_through_fifty h hm]
      exact hk
    exact lt_of_le_of_lt hu ((tenth_mode h hm hsep).1.symm.trans_lt hE.1)
  let G (x : ℝ) := (E-x)^γ
  let W (x : ℝ) := (E-x)^(γ-1)
  have hh : quadJet (fun t => riesz (disk t) γ E) (riesz (disk 0) γ E)
      (h.toDiskLevels.coeff γ E) := by
    refine quadJet.sum (S := tenModes) (f := fun k t => G (b k t)) (s := fun k => G (s k))
      (c := fun k => -γ * W (s k) * c k)
      (fun k hk => rpow_second (hlt k hk) (hq k hk)) ?_ ?_
    · filter_upwards [hb,fixed_sum hγ.1 hE] with t ht hsum
      exact hsum.trans (ht G)
    have he : h.toDiskLevels.coeff γ E = -γ * ∑ k ∈ tenModes, c k * W (s k) := by
      unfold c s
      rw [B.ten_sum]
      simp [DiskLevels.coeff,DiskZeroBounds.toDiskLevels,W]
    rw [he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [disk_zero] at hh
  exact hh

end BesselTable

end DrumShape
