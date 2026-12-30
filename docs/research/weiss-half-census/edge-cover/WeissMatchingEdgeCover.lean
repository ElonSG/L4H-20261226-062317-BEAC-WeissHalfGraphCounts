import WeissEdgeCoverPairBlocks
import WeissEdgeCoverAdjacentBound
import WeissPartitionBoundary

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem matching_partition {n : ℕ} (M : Finset (Fin n × Fin n))
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    let pairVertices := fun p : Fin n × Fin n => ({p.1,p.2} : Finset (Fin n))
    let remaining := (Finset.univ : Finset (Fin n)) \ M.biUnion pairVertices
    let U := M.disjSum remaining
    let vertices := Sum.elim pairVertices (fun v => ({v} : Finset (Fin n)))
    (∀ i ∈ U, (∃ p ∈ M, i = Sum.inl p) ∨ (∃ v ∈ remaining, i = Sum.inr v)) ∧
      U.biUnion vertices = Finset.univ ∧
      Set.PairwiseDisjoint (↑U : Set ((Fin n × Fin n) ⊕ Fin n)) vertices := by
  classical
  let pairVertices (p : Fin n × Fin n) : Finset (Fin n) := {p.1,p.2}
  let used := M.biUnion pairVertices
  let remaining := (Finset.univ : Finset (Fin n)) \ used
  let U := M.disjSum remaining
  let vertices := Sum.elim pairVertices (fun v => ({v} : Finset (Fin n)))
  have hU : ∀ i ∈ U, (∃ p ∈ M, i = Sum.inl p) ∨ (∃ v ∈ remaining, i = Sum.inr v) := by
    rintro (p | v) hi
    · exact .inl ⟨p, by simpa [U] using hi, rfl⟩
    · exact .inr ⟨v, by simpa [U] using hi, rfl⟩
  have hCover : U.biUnion vertices = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_cases hv : v ∈ used
    · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨Sum.inl p, by simpa [U] using hp, hvp⟩
    · have hv' : v ∈ remaining := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      exact Finset.mem_biUnion.mpr ⟨Sum.inr v, by simpa [U] using hv', by simp [vertices]⟩
  have hPairwise : Set.PairwiseDisjoint (↑U : Set ((Fin n × Fin n) ⊕ Fin n)) vertices := by
    intro i hi j hj hNe
    rcases hU i hi with ⟨p,hp,rfl⟩ | ⟨v,hv,rfl⟩ <;>
      rcases hU j hj with ⟨q,hq,rfl⟩ | ⟨w,hw,rfl⟩
    · exact hDisj hp hq (fun h => hNe (congrArg Sum.inl h))
    · have hwNot := (Finset.mem_sdiff.mp hw).2
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hxw : x = w := Finset.mem_singleton.mp hx'
      exact hwNot (Finset.mem_biUnion.mpr ⟨p, hp, hxw ▸ hx⟩)
    · have hvNot := (Finset.mem_sdiff.mp hv).2
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hxv : x = v := Finset.mem_singleton.mp hx
      exact hvNot (Finset.mem_biUnion.mpr ⟨q, hq, hxv ▸ hx'⟩)
    · exact Finset.disjoint_singleton.mpr (fun h => hNe (congrArg Sum.inr h))
  exact ⟨hU, hCover, hPairwise⟩

theorem connected_count_sq_le_matching_product
    {n : ℕ} (hn : 1 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    (connectedCount G.edgeFinset)^2 ≤
      (∏ p ∈ M, mergeCoverSquaredBound (G.degree p.1 - 1) (G.degree p.2 - 1)) *
        ∏ v ∈ (Finset.univ : Finset (Fin n)) \ M.biUnion (fun p => {p.1,p.2}),
          (2^G.degree v - 1) := by
  classical
  let pairVertices (p : Fin n × Fin n) : Finset (Fin n) := {p.1,p.2}
  let used := M.biUnion pairVertices
  let remaining := (Finset.univ : Finset (Fin n)) \ used
  let U := M.disjSum remaining
  let vertices := Sum.elim pairVertices (fun v => ({v} : Finset (Fin n)))
  obtain ⟨hU, hCover, hPairwise⟩ := matching_partition M hDisj
  let localSq := fun i => ∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
    (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockCoverFactor G (vertices i) S T)^2
  let localBound := Sum.elim
    (fun p : Fin n × Fin n => mergeCoverSquaredBound (G.degree p.1 - 1) (G.degree p.2 - 1))
    (fun v : Fin n => (2^G.degree v - 1 : ℕ))
  have hLocal (i : (Fin n × Fin n) ⊕ Fin n) (hi : i ∈ U) :
      localSq i ≤ (localBound i : ℝ≥0) := by
    rcases hU i hi with ⟨p,hp,rfl⟩ | ⟨v,hv,rfl⟩
    · exact adjacent_block_cover_sq_sum_le G U vertices (Sum.inl p) hi hPairwise (hAdj p hp) rfl
    · exact le_of_eq (singleton_block_cover_sq_sum G U vertices (Sum.inr v) hi hPairwise rfl)
  have hConn := spanning_count_le_cover_sum hn G
  have hPartition := edge_cover_sum_le_partition_product G U vertices hCover hPairwise
  have hTotal : (connectedCount G.edgeFinset : ℝ≥0)^2 ≤ ∏ i ∈ U, localSq i := by
    simpa only [localSq, ← Finset.prod_pow, NNReal.sq_sqrt] using
      pow_le_pow_left₀ (by positivity) (hConn.trans hPartition) 2
  have hProduct : (connectedCount G.edgeFinset : ℝ≥0)^2 ≤ (∏ i ∈ U, localBound i : ℕ) := by
    rw [Nat.cast_prod]
    exact hTotal.trans (Finset.prod_le_prod hLocal)
  have hNat : (connectedCount G.edgeFinset)^2 ≤ ∏ i ∈ U, localBound i := by
    exact_mod_cast hProduct
  simpa only [U, localBound, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr] using hNat

theorem connected_count_sq_le_matching_boundary_product
    {n : ℕ} (hn : 2 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    (connectedCount G.edgeFinset)^2 ≤
      (∏ p ∈ M, (mergeCoverSquaredBound (G.degree p.1 - 1) (G.degree p.2 - 1) - 1)) *
        ∏ v ∈ (Finset.univ : Finset (Fin n)) \ M.biUnion (fun p => {p.1,p.2}),
          (2^G.degree v - 1) := by
  classical
  let pairVertices (p : Fin n × Fin n) : Finset (Fin n) := {p.1,p.2}
  let used := M.biUnion pairVertices
  let remaining := (Finset.univ : Finset (Fin n)) \ used
  let U := M.disjSum remaining
  let vertices := Sum.elim pairVertices (fun v => ({v} : Finset (Fin n)))
  obtain ⟨hU, hCover, hPairwise⟩ := matching_partition M hDisj
  let localSq := fun i => ∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
    (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockBoundaryCoverFactor G (vertices i) S T)^2
  let localBound := Sum.elim
    (fun p : Fin n × Fin n => (mergeCoverSquaredBound (G.degree p.1 - 1) (G.degree p.2 - 1) - 1))
    (fun v : Fin n => (2^G.degree v - 1 : ℕ))
  have hLocal (i : (Fin n × Fin n) ⊕ Fin n) (hi : i ∈ U) :
      localSq i ≤ (localBound i : ℝ≥0) := by
    rcases hU i hi with ⟨p,hp,rfl⟩ | ⟨v,hv,rfl⟩
    · have hLocal := adjacent_block_boundary_sq_sum_le G U vertices (Sum.inl p) hi hPairwise (hAdj p hp) rfl
      change _ ≤ (((mergeCoverSquaredBound (G.degree p.1-1) (G.degree p.2-1)-1 : ℕ)) : ℝ≥0)
      rw [Nat.cast_tsub, Nat.cast_one]
      exact hLocal
    · exact le_of_eq (singleton_block_boundary_sq_sum G U vertices (Sum.inr v) hi hPairwise rfl)
  have hBlocks (i : (Fin n × Fin n) ⊕ Fin n) (hi : i ∈ U) :
      (vertices i).Nonempty ∧ (vertices i).card < n := by
    rcases hU i hi with ⟨p,hp,rfl⟩ | ⟨v,hv,rfl⟩
    · simp [vertices, pairVertices, G.ne_of_adj (hAdj p hp), hn]
    · simp [vertices]
      omega
  have hPartition := connected_count_le_partition_boundary_product (by omega) G U vertices hCover hPairwise hBlocks
  have hTotal : (connectedCount G.edgeFinset : ℝ≥0)^2 ≤ ∏ i ∈ U, localSq i := by
    simpa only [localSq, ← Finset.prod_pow, NNReal.sq_sqrt] using
      pow_le_pow_left₀ (by positivity) hPartition 2
  have hProduct : (connectedCount G.edgeFinset : ℝ≥0)^2 ≤ (∏ i ∈ U, localBound i : ℕ) := by
    rw [Nat.cast_prod]
    exact hTotal.trans (Finset.prod_le_prod hLocal)
  have hNat : (connectedCount G.edgeFinset)^2 ≤ ∏ i ∈ U, localBound i := by
    exact_mod_cast hProduct
  simpa only [U, localBound, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr] using hNat

#print axioms connected_count_sq_le_matching_product
#print axioms connected_count_sq_le_matching_boundary_product

end WeissExecutableCount
