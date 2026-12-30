import WeissPartitionGeometry
import WeissBoundaryFactorBound

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

noncomputable def blockBoundaryCoverFactor {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (V : Finset (Fin n)) (S T : Finset (Sym2 (Fin n))) : ℝ≥0 :=
  if S.Nonempty then blockCoverFactor G V S T else 0

theorem connected_count_le_partition_boundary_product {n : ℕ} {I : Type*} [DecidableEq I]
    (hn : 1 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n))
    (hCover : U.biUnion vertices = Finset.univ)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices)
    (hBlocks : ∀ i ∈ U, (vertices i).Nonempty ∧ (vertices i).card < n) :
    (connectedCount G.edgeFinset : ℝ≥0) ≤
      ∏ i ∈ U, NNReal.sqrt (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
        (∑ T ∈ (blockInsideEdges G (vertices i)).powerset,
          blockBoundaryCoverFactor G (vertices i) S T)^2) := by
  classical
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let inside := fun i => blockInsideEdges G (vertices i)
  let outside := blockOutsideEdges G U vertices
  let hidden := U.biUnion inside
  let A := G.edgeFinset \ hidden
  let f := fun i => blockBoundaryCoverFactor G (vertices i)
  obtain ⟨hEdges, hApart, hInside, hSub, hTwo, hProjection⟩ :=
    partition_geometry G U vertices hCover hPairwise
  have hUnique {i j : I} {v : Fin n} (hi : i ∈ U) (hj : j ∈ U)
      (hvi : v ∈ vertices i) (hvj : v ∈ vertices j) : i = j := by
    by_contra hNe
    exact Finset.disjoint_left.mp (hPairwise hi hj hNe) hvi hvj
  have hConnected (W : Finset (Sym2 (Fin n))) (hW : W ∈ connectedSubsets G.edgeFinset) :
      (∏ i ∈ U, f i (W ∩ outside i) (W ∩ inside i)) = 1 := by
    obtain ⟨hPow, hConn⟩ := Finset.mem_filter.mp hW
    have hWsub := Finset.mem_powerset.mp hPow
    apply Finset.prod_eq_one
    intro i hi
    obtain ⟨u, hu⟩ := (hBlocks i hi).1
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (vertices i).card < (Finset.univ : Finset (Fin n)).card by
        simpa using (hBlocks i hi).2)
    obtain ⟨x, hx, y, hy, hXY⟩ := exists_connected_crossing_edge hConn (vertices i) hu hv
    let e := s(x,y)
    have heW : e ∈ W := hXY.1
    have heGraph := hWsub heW
    have heNotHidden : e ∉ hidden := by
      intro heHidden
      obtain ⟨j, hj, heJ⟩ := Finset.mem_biUnion.mp heHidden
      have heJ' := (Finset.mem_filter.mp heJ).2
      have hxJ : x ∈ vertices j := heJ' x (Sym2.mem_iff.mpr (.inl rfl))
      have hyJ : y ∈ vertices j := heJ' y (Sym2.mem_iff.mpr (.inr rfl))
      exact hy ((hUnique hi hj hx hxJ).symm ▸ hyJ)
    have heOut : e ∈ outside i :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heGraph, heNotHidden⟩,
        ⟨x, Sym2.mem_iff.mpr (.inl rfl), hx⟩⟩
    have hTouch : (W ∩ outside i).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨heW, heOut⟩⟩
    unfold f blockBoundaryCoverFactor
    rw [ite_eq_left hTouch]
    unfold blockCoverFactor
    apply Finset.prod_eq_one
    intro w hw
    rw [hProjection W i hi w hw]
    obtain ⟨z, hz⟩ := exists_adj_iff_not_isIsolated.mpr (hConn.1.not_isIsolated w)
    have hzIn : s(w,z) ∈ G.incidenceFinset w := by
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨hWsub hz.1, Sym2.mem_iff.mpr (.inl rfl)⟩
    simp [nonisolationIndicator, show (W ∩ G.incidenceFinset w).Nonempty from
      ⟨s(w,z), Finset.mem_inter.mpr ⟨hz.1, hzIn⟩⟩]
  calc
    _ = (∑ _ ∈ connectedSubsets G.edgeFinset, (1 : ℝ≥0)) := by
      simp [connectedCount]
    _ = ∑ W ∈ connectedSubsets G.edgeFinset, ∏ i ∈ U, f i (W ∩ outside i) (W ∩ inside i) := by
      apply Finset.sum_congr rfl
      intro W hW
      exact (hConnected W hW).symm
    _ ≤ ∑ W ∈ G.edgeFinset.powerset, ∏ i ∈ U, f i (W ∩ outside i) (W ∩ inside i) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := by
      rw [← hEdges]
      exact sum_prod_le_sqrt_after_private_coordinates U A inside outside f hApart hInside hSub hTwo

#print axioms connected_count_le_partition_boundary_product

end WeissExecutableCount
