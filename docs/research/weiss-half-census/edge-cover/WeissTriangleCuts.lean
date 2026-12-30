import WeissPartitionCuts

open scoped BigOperators Sym2

namespace WeissExecutableCount

private def triangleVertices : Finset (Fin 4) := {0,1,2}

private def triangleInside : Finset (Sym2 (Fin 4)) := {s(0,1),s(0,2),s(1,2)}

private def triangleBoundary : Finset (Sym2 (Fin 4)) := {s(0,3),s(1,3),s(2,3)}

private def triangleBoundaryEdgeCover (S T : Finset (Sym2 (Fin 4))) : Prop :=
  S.Nonempty ∧ ∀ v ∈ triangleVertices, ∃ e ∈ S ∪ T, v ∈ e

private instance (S T : Finset (Sym2 (Fin 4))) : Decidable (triangleBoundaryEdgeCover S T) := by
  unfold triangleBoundaryEdgeCover
  infer_instance

theorem triangle_cut_and_cover_sum_squares :
    (∑ S ∈ triangleBoundary.powerset,
      ((triangleInside.powerset.filter (fun T => blockCutsCovered triangleVertices (S ∪ T))).card)^2)
        = 220 ∧
    (∑ S ∈ triangleBoundary.powerset,
      ((triangleInside.powerset.filter (triangleBoundaryEdgeCover S)).card)^2)
        = 247 := by
  decide +kernel

theorem triangle_cover_without_cut :
    triangleBoundaryEdgeCover {s(0,3)} {s(1,2)} ∧
      ¬ blockCutsCovered triangleVertices {s(0,3),s(1,2)} := by
  decide +kernel

#print axioms triangle_cut_and_cover_sum_squares
#print axioms triangle_cover_without_cut

end WeissExecutableCount
