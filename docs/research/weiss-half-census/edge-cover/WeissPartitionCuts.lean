import WeissPartitionBoundary

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

def blockCutsCovered {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ A ∈ V.powerset, A.Nonempty →
    ∃ e ∈ E, (∃ x ∈ e, x ∈ A) ∧ (∃ y ∈ e, y ∉ A)

instance {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) :
    Decidable (blockCutsCovered V E) := by
  unfold blockCutsCovered
  infer_instance

noncomputable def blockCutFactor {n : ℕ} (V : Finset (Fin n))
    (S T : Finset (Sym2 (Fin n))) : ℝ≥0 :=
  if blockCutsCovered V (S ∪ T) then 1 else 0

theorem block_cut_factor_le_boundary_cover_factor {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))
    (hV : V.Nonempty) (S T : Finset (Sym2 (Fin n))) (hEdges : S ∪ T ⊆ G.edgeFinset)
    (hInside : T ⊆ blockInsideEdges G V) :
    blockCutFactor V S T ≤ blockBoundaryCoverFactor G V S T := by
  unfold blockCutFactor
  split_ifs with hCuts
  · have hS : S.Nonempty := by
      obtain ⟨e,he,_,y,hy,hyV⟩ := hCuts V (Finset.mem_powerset.mpr (Finset.Subset.refl V)) hV
      rcases Finset.mem_union.mp he with hES | hET
      · exact ⟨e,hES⟩
      · exact (hyV ((Finset.mem_filter.mp (hInside hET)).2 y hy)).elim
    rw [blockBoundaryCoverFactor, ite_eq_left hS]
    have hCover : blockCoverFactor G V S T = 1 := by
      unfold blockCoverFactor
      apply Finset.prod_eq_one
      intro w hw
      obtain ⟨e,he,hHit,_⟩ := hCuts {w}
        (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hw)) (Finset.singleton_nonempty _)
      obtain ⟨x,hxe,hxw⟩ := hHit
      have hwe : w ∈ e := (Finset.mem_singleton.mp hxw) ▸ hxe
      have hInc : e ∈ G.incidenceFinset w := by
        rw [G.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨hEdges he,hwe⟩
      simp [nonisolationIndicator, show ((S ∪ T) ∩ G.incidenceFinset w).Nonempty from
        ⟨e,Finset.mem_inter.mpr ⟨he,hInc⟩⟩]
    rw [hCover]
  · exact zero_le

theorem connected_count_le_partition_cut_product {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n))
    (hCover : U.biUnion vertices = Finset.univ)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices)
    (hProper : ∀ i ∈ U, (vertices i).card < n) :
    (connectedCount G.edgeFinset : ℝ≥0) ≤
      ∏ i ∈ U, NNReal.sqrt (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
        (∑ T ∈ (blockInsideEdges G (vertices i)).powerset,
          blockCutFactor (vertices i) S T)^2) := by
  classical
  let inside := fun i => blockInsideEdges G (vertices i)
  let outside := blockOutsideEdges G U vertices
  let hidden := U.biUnion inside
  let publicEdges := G.edgeFinset \ hidden
  let factor := fun i => blockCutFactor (vertices i)
  obtain ⟨hEdges, hApart, hInside, hSub, hTwo, hProjection⟩ :=
    partition_geometry G U vertices hCover hPairwise
  have hConnected (W : Finset (Sym2 (Fin n))) (hW : W ∈ connectedSubsets G.edgeFinset) :
      (∏ i ∈ U, factor i (W ∩ outside i) (W ∩ inside i)) = 1 := by
    obtain ⟨hPow, hConn⟩ := Finset.mem_filter.mp hW
    have hWsub := Finset.mem_powerset.mp hPow
    apply Finset.prod_eq_one
    intro i hi
    have hCuts : blockCutsCovered (vertices i) ((W ∩ outside i) ∪ (W ∩ inside i)) := by
      intro A hA hNonempty
      obtain ⟨u, hu⟩ := hNonempty
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (vertices i).card < (Finset.univ : Finset (Fin n)).card by
          simpa using hProper i hi)
      have hSubset := Finset.mem_powerset.mp hA
      obtain ⟨x,hx,y,hy,hXY⟩ :=
        exists_connected_crossing_edge hConn A hu (fun h => hv (hSubset h))
      let e := s(x,y)
      have hXM : x ∈ e := Sym2.mem_iff.mpr (.inl rfl)
      have hYM : y ∈ e := Sym2.mem_iff.mpr (.inr rfl)
      have hEdge : e ∈ G.incidenceFinset x := by
        rw [G.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨hWsub hXY.1,hXM⟩
      have hIn : e ∈ W ∩ G.incidenceFinset x := Finset.mem_inter.mpr ⟨hXY.1,hEdge⟩
      rw [← hProjection W i hi x (hSubset hx)] at hIn
      exact ⟨e,(Finset.mem_inter.mp hIn).1,⟨x,hXM,hx⟩,⟨y,hYM,hy⟩⟩
    exact ite_eq_left hCuts
  calc
    _ = (∑ _ ∈ connectedSubsets G.edgeFinset, (1 : ℝ≥0)) := by
      simp [connectedCount]
    _ = ∑ W ∈ connectedSubsets G.edgeFinset, ∏ i ∈ U, factor i (W ∩ outside i) (W ∩ inside i) := by
      apply Finset.sum_congr rfl
      intro W hW
      exact (hConnected W hW).symm
    _ ≤ ∑ W ∈ G.edgeFinset.powerset, ∏ i ∈ U, factor i (W ∩ outside i) (W ∩ inside i) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := by
      rw [← hEdges]
      exact sum_prod_le_sqrt_after_private_coordinates U publicEdges inside outside factor
        hApart hInside hSub hTwo

#print axioms connected_count_le_partition_cut_product
#print axioms block_cut_factor_le_boundary_cover_factor

end WeissExecutableCount
