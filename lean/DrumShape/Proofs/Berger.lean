-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskRec
public import DrumShape.Proofs.DiskCount
public import DrumShape.Proofs.Polar

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics Real

variable {z : ℕ → ℕ → ℝ}

namespace BesselTable
variable (B : BesselTable z)

def thirds : Finset ℤ := {3,-3}
def third (k : ℤ) : ℝ := if k ∈ thirds then 1/2 else 0

theorem radial_third (t : ℝ) : trigDomain thirds third t = disk t := by
  have h (θ : ℝ) : (1 + t * ∑ k ∈ thirds, third k * cos (k * θ)) /
      sqrt (1 + t^2 * ∑ k ∈ thirds, (third k)^2) = radius t θ := by
    norm_num [third,thirds,radius,neg_mul,cos_neg]
    ring_nf
  unfold trigDomain disk
  simp_rw [h]

theorem diagonal_third (m n : ℕ) :
    B.diagonal m n thirds third = clusterTerm m (z m n) := by
  let j := sqrt (z m n)
  have hj : 0 < j := sqrt_pos.mpr (B.pos m n)
  have he : j^2 = z m n := sq_sqrt (B.pos m n).le
  have hp := third_shift hj (m:ℤ) (B.zero m n _ (by omega))
    (B.distinct m n _ (by omega)) (B.recurrence m n)
  have hn := third_shift hj (-(m:ℤ)) (B.zero m n _ (by omega))
    (B.distinct m n _ (by omega)) (B.recurrence m n)
  rw [he] at hp hn
  have hr : B.q m n (m-3) = B.q m n (-m+3) := by
    rw [show (m:ℤ)-3 = -(-(m:ℤ)+3) by omega]
    exact B.reflection m n _ (by omega)
  unfold diagonal
  rw [thirds,Finset.sum_insert (by decide),Finset.sum_singleton,
    show third 3 = 1/2 by norm_num [third,thirds],
    show third (-3) = 1/2 by norm_num [third,thirds],sub_neg_eq_add,hr]
  unfold q
  dsimp only [j] at hp hn
  rw [hp,hn]
  push_cast
  unfold clusterTerm
  ring

theorem third_vanish (m : ℕ) : third (2*(m:ℤ)) = 0 := by
  apply ite_eq_right
  simp only [thirds,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem ten_sum (w : ℝ → ℝ) :
    (∑ k ∈ tenModes, B.branchCoeff k thirds third * w (z k.1.natAbs k.2)) =
      clusterTerm 0 (z 0 0)*w (z 0 0) + 2*clusterTerm 1 (z 1 0)*w (z 1 0) +
      2*clusterTerm 2 (z 2 0)*w (z 2 0) + clusterTerm 0 (z 0 1)*w (z 0 1) +
      2*clusterTerm 3 (z 3 0)*w (z 3 0) + 2*clusterTerm 1 (z 1 1)*w (z 1 1) := by
  simp only [tenModes,branchCoeff,
    diagonal_third]
  norm_num
  ring

end BesselTable

end DrumShape
