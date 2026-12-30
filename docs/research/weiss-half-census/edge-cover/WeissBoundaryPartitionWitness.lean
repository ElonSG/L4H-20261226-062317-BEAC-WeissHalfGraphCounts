import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private def leftPath : Finset (Sym2 (Fin 4)) := {s(0,2),s(1,2)}

private def rightPath : Finset (Sym2 (Fin 4)) := {s(0,3),s(1,3)}

theorem split_cycle_boundary_test_counts :
    let cycle := leftPath ∪ rightPath
    (cycle.powerset.filter (fun E => (graph E).Reachable 0 1)).card = 7 ∧
      connectedCount cycle = 5 := by
  decide +kernel

theorem split_cycle_boundary_test_witness :
    let leftGood : Finset (Sym2 (Fin 4)) := {s(0,2)}
    let leftBad : Finset (Sym2 (Fin 4)) := ∅
    leftGood ⊆ leftPath ∧
      (∀ u ∈ ({0,1} : Finset (Fin 4)), ∀ v ∈ ({0,1} : Finset (Fin 4)),
        (graph leftGood).Reachable u v ↔ (graph leftBad).Reachable u v) ∧
      (graph (leftGood ∪ rightPath)).Connected ∧
      ¬ (graph (leftBad ∪ rightPath)).Connected := by
  decide +kernel

#print axioms split_cycle_boundary_test_counts
#print axioms split_cycle_boundary_test_witness

end WeissExecutableCount
