import WeissSevenBoundary

open scoped Sym2

namespace WeissExecutableCount

private def examplePairs : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)]

private theorem examplePairs_eq : asEdges examplePairs = example7 := by decide +kernel

private theorem examplePairs_nodup : (examplePairs.map fun (u,v) => s(u,v)).Nodup := by
  decide +kernel

private theorem examplePairs_count : exactCount examplePairs = 4096 := by
  decide +kernel

theorem example7_half : weissHalf (graph example7) := by
  have hSub : example7 ⊆ edges := by decide +kernel
  apply (half_iff example7 (fun e h => edges_iff.mp (hSub h))).mp
  have hC := examplePairs_count
  rw [exactCount_eq _ examplePairs_nodup, examplePairs_eq] at hC
  have hCard : example7.card = 13 := by decide +kernel
  rw [half, decide_eq_true_eq, hC, hCard]
  decide

#print axioms example7_half

end WeissExecutableCount
