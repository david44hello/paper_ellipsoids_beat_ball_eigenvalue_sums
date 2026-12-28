-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Berger
public import DrumShape.Proofs.DiskContinuity
public import DrumShape.Proofs.Endpoint

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics Real

theorem disk_zero : disk 0 = ball 2 := by
  obtain ⟨hi,ho⟩ := disk_inclusion (t := 0) (by norm_num)
  have hz : roundDisk 1 0 = ball 2 := by
    ext x
    rw [roundDisk_member x one_pos]
    simp [ball]
  simpa [hz] using Set.Subset.antisymm
    (show disk 0 ⊆ roundDisk 1 0 by simpa [outerRadius] using ho)
    (show roundDisk 1 0 ⊆ disk 0 by simpa [innerRadius] using hi)

theorem quadJet.zero {f : ℝ → ℝ} {a b : ℝ} (h : quadJet f a b) : f 0 = a := by
  obtain ⟨C,_,hC⟩ := Asymptotics.IsBigO.exists_pos h
  simpa [sub_eq_zero] using hC.bound.self_of_nhds

theorem quadJet.sum {ι : Type} {S : Finset ι} {f : ι → ℝ → ℝ}
    {s c : ι → ℝ} {F : ℝ → ℝ} {a : ℝ}
    (h : ∀ i ∈ S, quadJet (f i) (s i) (c i))
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), F t = ∑ i ∈ S, f i t)
    (ha : a = ∑ i ∈ S, c i) : quadJet F (F 0) a := by
  have hO := Asymptotics.IsBigO.sum (s := S)
    (A := fun i t => f i t - s i - c i * t^2)
    (g := fun t : ℝ => t^3) (l := 𝓝 0) h
  have h0 : F 0 = ∑ i ∈ S, s i := hg.self_of_nhds.trans
    (Finset.sum_congr rfl fun i hi => (h i hi).zero)
  unfold quadJet
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg] with t ht
  rw [ht,h0,ha,Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_mul]

theorem fixed_sum {E γ : ℝ} (hg : 0 < γ) (hE : TenthGap (ball 2) E) :
    ∀ᶠ t : ℝ in 𝓝 0, riesz (disk t) γ E =
      ∑ i ∈ Finset.range 10, (E-dirichletEig0 (disk t) i)^γ := by
  have hgap := ((disk_spectral_continuity 10).eventually (gt_mem_nhds hE.1)).and
    ((disk_spectral_continuity 11).eventually (lt_mem_nhds hE.2))
  filter_upwards [hgap, Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t hgt ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  have hne := (roundDisk_ne _ _).mono (disk_inclusion ht).1
  have hb : Bornology.IsBounded (disk t) := by
    have hpos : 0 < outerRadius t := by unfold outerRadius; positivity
    refine (Metric.isBounded_ball (x := (0:Euc 2)) (r := outerRadius t)).subset ((disk_inclusion ht).2.trans ?_)
    exact fun x hx => Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (roundDisk_member x hpos).mp hx)
  have hu : IsFiniteVolOpen (disk t) :=
    ⟨disk_open ht,(disk_open ht).measure_pos volume hne,hb.measure_lt_top⟩
  have hc : dirichletCount (disk t) E = 10 := by
    have hlo := (le_dirichletCount_iff_eig_le (by decide) hu (by decide : 1 ≤ 10)).mpr hgt.1.le
    have hhi := (dirichletCount_lt_iff_lt_eig (by decide) hu (by decide : 1 ≤ 11)).mpr hgt.2
    omega
  rw [riesz_finite (by decide) hu hg,hc]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : dirichletEig0 (disk t) i ≤ E :=
    (le_dirichletCount_iff_eig_le (by decide) hu (Nat.succ_pos i)).mp
      (by rw [hc]; exact Finset.mem_range.mp hi)
  rw [max_eq_left (sub_nonneg.mpr hle)]

end DrumShape
