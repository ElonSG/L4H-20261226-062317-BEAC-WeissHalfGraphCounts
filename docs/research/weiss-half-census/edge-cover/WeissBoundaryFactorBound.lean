import WeissEdgeCoverMerge

open SimpleGraph
open scoped BigOperators NNReal

namespace WeissExecutableCount

def boundaryMergeCoverFactor {E : Type*} [DecidableEq E]
    (left right S : Finset E) : ℝ≥0 :=
  if S.Nonempty then mergeCoverFactor left right S else 0

theorem boundary_merge_sum_sq_le {E : Type*} [DecidableEq E]
    (left right : Finset E) (hDisj : Disjoint left right) :
    (∑ S ∈ (left ∪ right).powerset, boundaryMergeCoverFactor left right S ^ 2) ≤
      (mergeCoverSquaredBound left.card right.card : ℝ≥0) - 1 := by
  classical
  let options := (left ∪ right).powerset
  have hEmpty : (∅ : Finset E) ∈ options := Finset.empty_mem_powerset _
  have hDrop : (∑ S ∈ options, boundaryMergeCoverFactor left right S ^ 2) =
      ∑ S ∈ options.erase ∅, mergeCoverFactor left right S ^ 2 := by
    rw [← Finset.sum_erase_add _ _ hEmpty]
    simp only [boundaryMergeCoverFactor, Finset.not_nonempty_empty, ite_false, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    apply Finset.sum_congr rfl
    intro S hS
    have hNonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    rw [ite_eq_left hNonempty]
  have hTotal : (∑ S ∈ options.erase ∅, mergeCoverFactor left right S ^ 2) + 1 =
      ∑ S ∈ options, mergeCoverFactor left right S ^ 2 := by
    rw [← Finset.sum_erase_add _ _ hEmpty]
    simp [mergeCoverFactor, nonisolationIndicator]
  rw [hDrop]
  apply le_tsub_of_add_le_right
  rw [hTotal]
  exact merge_cover_factor_sq_sum_le_sizes left right hDisj

theorem exists_connected_crossing_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (B : Finset V) {u v : V} (hu : u ∈ B) (hv : v ∉ B) :
    ∃ x ∈ B, ∃ y ∉ B, G.Adj x y := by
  have hWalk {w : V} (p : G.Walk w v) (hw : w ∈ B) :
      ∃ x ∈ B, ∃ y ∉ B, G.Adj x y := by
    induction p with
    | nil => exact (hv hw).elim
    | @cons x y z h p ih =>
      by_cases hy : y ∈ B
      · exact ih hv hy
      · exact ⟨x, hw, y, hy, h⟩
  obtain ⟨p⟩ := hG.1 u v
  exact hWalk p hu

#print axioms boundary_merge_sum_sq_le
#print axioms exists_connected_crossing_edge

end WeissExecutableCount
