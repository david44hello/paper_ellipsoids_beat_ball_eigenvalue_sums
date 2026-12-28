-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.TileError
public import DrumShape.Proofs.PackingCost

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

/-- The full-space constant cell estimate. The copies need not cover
the common faces. The holes stay strictly inside each tile, so those
faces are retained by the intersection defining the perforated set. -/
theorem full_model (J : HeatSum) (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hJ : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → 0 ≤ J.value U) :
    J.FullModel d := by
  intro w a hw ha O hO
  have ha' : 0 < a := by linarith
  rw [neg_le_iff_add_nonneg]
  apply packing_limit (d := d) (M := J.size) ha'
  intro n hn
  let V := perforate O a n
  have ho := perforate_open hO.1 a n
  have hf : volume (housing d n a) ≠ ⊤ := box_finite _ _
  have hs : V ⊆ housing d n a := inter_subset_left
  have hfin := measure_ne_top_of_subset hs hf
  have hpos : 0 ≤ ∫ x in housing d n a, J.j V x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => J.j_off (fun hy => hx (hs hy))), J.total (by omega) ho hfin]
    exact hJ _ ho hfin
  have ht (j : Fin d → Fin n) : vol (tile a j) = (2*a)^d := by
    unfold vol tile
    rw [measure_translate]
    exact box_volume d ha'
  have he := packing_cost hf (tile a)
    (fun j => (translated_open (box_open d a) (cellCenter a j)).measurableSet)
    (tile_inside ha' hn) (tile_disjoint ha') (J.integrable_j_on ho hf) hpos
    (fun x => (le_abs_self _).trans ((J.abs_le_ell V x).trans (J.ell_le_size _ _)))
    ht (J.tile_cost hd hb hw ha hn hO)
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,housing] using he

end HeatSum
end DrumShape
