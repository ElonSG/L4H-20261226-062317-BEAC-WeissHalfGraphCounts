import WeissExecutableSmall
import WeissCountSplit

open scoped Sym2

namespace WeissExecutableCount

private abbrev Edges := Finset (Sym2 (Fin 7))

def example7Core : Edges := edgeList [
  (0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6)]

def example7Extra : Edges := edgeList [(1,6),(3,6),(4,6)]

def example7 : Edges := example7Core ∪ example7Extra

private theorem example7_card : example7.card = 13 := by decide +kernel
private theorem example7_subset : example7 ⊆ edges := by decide +kernel
private theorem example7_disjoint : Disjoint example7Core example7Extra := by decide +kernel

private theorem count0 : conditionalCount example7Core (edgeList []) = 198 := by
  decide +kernel

private theorem count1 : conditionalCount example7Core (edgeList [(1,6)]) = 478 := by
  decide +kernel

private theorem count2 : conditionalCount example7Core (edgeList [(3,6)]) = 466 := by
  decide +kernel

private theorem count3 : conditionalCount example7Core (edgeList [(1,6),(3,6)]) = 584 := by
  decide +kernel

private theorem count4 : conditionalCount example7Core (edgeList [(4,6)]) = 454 := by
  decide +kernel

private theorem count5 : conditionalCount example7Core (edgeList [(1,6),(4,6)]) = 596 := by
  decide +kernel

private theorem count6 : conditionalCount example7Core (edgeList [(3,6),(4,6)]) = 608 := by
  decide +kernel

private theorem count7 : conditionalCount example7Core (edgeList [(1,6),(3,6),(4,6)]) = 712 := by
  decide +kernel

private theorem extra_powerset : example7Extra.powerset = {(edgeList []),(edgeList [(1,6)]),(edgeList [(3,6)]),(edgeList [(1,6),(3,6)]),(edgeList [(4,6)]),(edgeList [(1,6),(4,6)]),(edgeList [(3,6),(4,6)]),(edgeList [(1,6),(3,6),(4,6)])} := by
  decide +kernel

private theorem exact_count : connectedCount example7 = 4096 := by
  unfold example7
  rw [connectedCount_split _ _ example7_disjoint, extra_powerset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [count0, count1, count2, count3, count4, count5, count6, count7]
  decide

theorem order_seven_exists : ∃ G : SimpleGraph (Fin 7), weissHalf G := by
  refine ⟨graph example7, (half_iff _ (fun e h => edges_iff.mp (example7_subset h))).mp ?_⟩
  rw [half, decide_eq_true_eq, exact_count, example7_card]
  decide

#print axioms order_seven_exists

end WeissExecutableCount
