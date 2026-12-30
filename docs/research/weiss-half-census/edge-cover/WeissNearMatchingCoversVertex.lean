import WeissSubgraphMatchingPairs

open SimpleGraph

namespace WeissExecutableCount

def matchingUsedVertices {n : ℕ} (M : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  M.biUnion fun p => ({p.1,p.2} : Finset (Fin n))

theorem matching_used_vertices_card {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n × Fin n)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    (matchingUsedVertices M).card = 2*M.card := by
  unfold matchingUsedVertices
  rw [Finset.card_biUnion hDisj]
  calc
    _ = ∑ _ ∈ M, (2 : ℕ) :=
      Finset.sum_congr rfl (fun p hp => Finset.card_pair (G.ne_of_adj (hAdj p hp)))
    _ = _ := by simp [Nat.mul_comm]

theorem near_matching_can_cover_vertex {n : ℕ} (G : SimpleGraph (Fin n))
    (u v : Fin n) (hUV : G.Adj u v) (M : Finset (Fin n × Fin n))
    (hSize : n ≤ 2*M.card+1) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    ∃ M' : Finset (Fin n × Fin n), M'.card = M.card ∧ u ∈ matchingUsedVertices M' ∧
      (∀ p ∈ M', G.Adj p.1 p.2) ∧ Set.PairwiseDisjoint (↑M' : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  classical
  let U := matchingUsedVertices M
  by_cases hU : u ∈ U
  · exact ⟨M,rfl,hU,hAdj,hDisj⟩
  have hv : v ∈ U := by
    by_contra hv
    let both : Finset (Fin n) := {u,v}
    have hApart : Disjoint U both := by
      apply Finset.disjoint_left.mpr
      intro w hw hpair
      simp only [both,Finset.mem_insert,Finset.mem_singleton] at hpair
      rcases hpair with rfl | rfl
      · exact hU hw
      · exact hv hw
    have h := Finset.card_le_univ (U ∪ both)
    rw [Finset.card_union_of_disjoint hApart,matching_used_vertices_card G M hAdj hDisj,
      Fintype.card_fin] at h
    have hb : both.card = 2 := Finset.card_pair hUV.ne
    omega
  obtain ⟨p,hp,hVp⟩ := Finset.mem_biUnion.mp hv
  let added := (u,v)
  let base := M.erase p
  let M' := insert added base
  have hNew : added ∉ M := fun h => hU (Finset.mem_biUnion.mpr ⟨_,h,Finset.mem_insert_self _ _⟩)
  have hLen : M'.card = M.card := by
    rw [Finset.card_insert_of_notMem (fun h => hNew (Finset.mem_of_mem_erase h)),Finset.card_erase_of_mem hp]
    have hPos := Finset.card_pos.mpr ⟨p,hp⟩
    omega
  have hAddedApart (q : Fin n × Fin n) (hq : q ∈ base) :
      Disjoint ({u,v} : Finset (Fin n)) {q.1,q.2} := by
    apply Finset.disjoint_left.mpr
    intro w hw hwq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hU (Finset.mem_biUnion.mpr ⟨q,Finset.mem_of_mem_erase hq,hwq⟩)
    · exact Finset.disjoint_left.mp (hDisj hp (Finset.mem_of_mem_erase hq)
        (Finset.ne_of_mem_erase hq).symm) hVp hwq
  refine ⟨M',hLen,Finset.mem_biUnion.mpr ⟨added,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hUV
    · exact hAdj _ (Finset.mem_of_mem_erase hq)
  · intro q hq r hr hNe
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have hr' := (Finset.mem_insert.mp hr).resolve_left (fun h => hNe h.symm)
      exact hAddedApart _ hr'
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (hAddedApart _ hq).symm
      · exact hDisj (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hr) hNe

#print axioms near_matching_can_cover_vertex

end WeissExecutableCount
