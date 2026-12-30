import WeissPartitionGeometry

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

theorem edge_cover_sum_le_partition_product {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n))
    (hCover : U.biUnion vertices = Finset.univ)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) :
    (∑ W ∈ G.edgeFinset.powerset, ∏ v : Fin n, nonisolationIndicator (W ∩ G.incidenceFinset v)) ≤
      ∏ i ∈ U, NNReal.sqrt (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
        (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockCoverFactor G (vertices i) S T)^2) := by
  classical
  let inside := fun i => blockInsideEdges G (vertices i)
  let outside := blockOutsideEdges G U vertices
  let hidden := U.biUnion inside
  let A := G.edgeFinset \ hidden
  let f := fun i => blockCoverFactor G (vertices i)
  obtain ⟨hEdges, hApart, hInside, hSub, hTwo, hProjection⟩ :=
    partition_geometry G U vertices hCover hPairwise
  have hProduct (W : Finset (Sym2 (Fin n))) :
      (∏ v : Fin n, nonisolationIndicator (W ∩ G.incidenceFinset v)) =
        ∏ i ∈ U, f i (W ∩ outside i) (W ∩ inside i) := by
    rw [← hCover, Finset.prod_biUnion hPairwise]
    apply Finset.prod_congr rfl
    intro i hi
    unfold f blockCoverFactor
    apply Finset.prod_congr rfl
    intro v hv
    rw [hProjection W i hi v hv]
  simp_rw [hProduct]
  rw [← hEdges]
  exact sum_prod_le_sqrt_after_private_coordinates U A inside outside f hApart hInside hSub hTwo

#print axioms edge_cover_sum_le_partition_product

end WeissExecutableCount
