import WeissQuarticOrderBound
import WeissQuarticThirteenNonregular
import WeissQuarticThirteenAssembly
import WeissTemplateSlotEnergy

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private theorem quartic_shape_skeleton_energy (s : ℕ × Bool) (hs : s ∈ allowedQuarticShapes) :
    degreeFourTemplateEnergy (quarticShapeSkeleton s) = quarticBlockCost s := by
  have hPaths := degree_four_path_energy_table
  have hCycles := degree_four_cycle_energy_table
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hPaths hCycles
  simp [allowedQuarticShapes] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [quarticShapeSkeleton,quarticBlockCost,hPaths,hCycles]

private theorem quartic_shape_envelope (s : ℕ × Bool) (hs : s ∈ allowedQuarticShapes)
    (E : Finset (Sym2 (Fin s.1))) (hE : E ∈ (edges : Finset (Sym2 (Fin s.1))).powerset)
    (hSub : quarticShapeSkeleton s ⊆ E) : degreeFourTemplateEnergy E ≤ quarticBlockCost s := by
  have hn : s.1 ≤ 5 := by
    simp [allowedQuarticShapes] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (template_energy_antitone_of_card_le_five E _ hn
    (Finset.mem_powerset.mp hE) hSub).trans_eq (quartic_shape_skeleton_energy s hs)

theorem half_degree_at_most_four_order_le_twelve {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) : n ≤ 12 := by
  have hThirteen := half_degree_at_most_four_order_le_thirteen G hHalf hMax
  by_contra! hn
  have hEq : n = 13 := by omega
  subst n
  have hReg := half_degree_four_order_thirteen_is_regular G hHalf hMax
  exact no_regular_half_order_thirteen_of_template_envelopes G hReg quartic_shape_envelope hHalf

#print axioms half_degree_at_most_four_order_le_twelve

end WeissExecutableCount
