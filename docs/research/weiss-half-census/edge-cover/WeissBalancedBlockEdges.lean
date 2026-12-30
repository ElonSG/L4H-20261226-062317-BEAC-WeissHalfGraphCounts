import WeissQuarticCutBudget
import WeissQuarticBlockGeometry
import WeissQuarticListBlocks

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private def insideNeighborCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (v : Fin n) : ℕ := (B.filter (G.Adj v)).card

private theorem cross_sum_swap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) :
    (∑ v ∈ A, insideNeighborCount G B v) = ∑ v ∈ B, insideNeighborCount G A v := by
  classical
  simp only [insideNeighborCount,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : G.Adj w v
  · simp [h,h.symm]
  · simp [h,show ¬ G.Adj v w from fun h' => h h'.symm]

private theorem internal_degree_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (B : Finset (Fin n)) :
    (∑ v ∈ B, insideNeighborCount G B v) = 2*(G.induce (B : Set (Fin n))).edgeFinset.card := by
  classical
  let H := G.induce (B : Set (Fin n))
  have hDegree (v : B) : insideNeighborCount G B v = H.degree v := by
    have hMap : (H.neighborFinset v).map (.subtype (· ∈ (B : Set (Fin n)))) =
        B.filter (G.Adj v) := by
      ext w
      constructor
      · intro hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_filter.mpr ⟨z.property,(H.mem_neighborFinset v z).mp hz⟩
      · intro hw
        obtain ⟨hwB,hAdj⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_map.mpr ⟨⟨w,hwB⟩,(H.mem_neighborFinset v _).mpr hAdj,rfl⟩
    unfold insideNeighborCount
    rw [← hMap,Finset.card_map,H.card_neighborFinset_eq_degree]
  rw [← H.sum_degrees_eq_twice_card_edges,Finset.univ_eq_attach,← Finset.sum_attach]
  exact Finset.sum_congr rfl (fun v _ => hDegree v)

theorem regular_balanced_partition_internal_edge_count {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) (hReg : ∀ v, G.degree v = d)
    (A B : Finset (Fin n)) (hAll : A ∪ B = Finset.univ) (hApart : Disjoint A B)
    (hSize : A.card = B.card) :
    (G.induce (A : Set (Fin n))).edgeFinset.card =
      (G.induce (B : Set (Fin n))).edgeFinset.card := by
  classical
  have hBalance (v : Fin n) : insideNeighborCount G A v + insideNeighborCount G B v = d := by
    unfold insideNeighborCount
    have hN : A.filter (G.Adj v) ∪ B.filter (G.Adj v) = G.neighborFinset v := by
      rw [← Finset.filter_union,hAll,G.neighborFinset_eq_filter]
    have hDisj := hApart.mono (Finset.filter_subset (G.Adj v) A) (Finset.filter_subset (G.Adj v) B)
    rw [← Finset.card_union_of_disjoint hDisj,hN,G.card_neighborFinset_eq_degree,hReg]
  have hSum (U : Finset (Fin n)) :
      (∑ v ∈ U, insideNeighborCount G A v) + (∑ v ∈ U, insideNeighborCount G B v) =
        U.card*d := by
    rw [← Finset.sum_add_distrib]
    simp [hBalance]
  have hA := hSum A
  have hB := hSum B
  rw [internal_degree_sum,cross_sum_swap G A B,hSize] at hA
  rw [internal_degree_sum G B] at hB
  omega

theorem list_comap_edge_count_eq_induce {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (Fin n)) (hNd : l.Nodup) :
    (G.comap (listVertexEmbedding l hNd)).edgeFinset.card =
      (G.induce (l.toFinset : Set (Fin n))).edgeFinset.card := by
  classical
  let f := listVertexEmbedding l hNd
  let embed (i : Fin l.length) : (l.toFinset : Set (Fin n)) :=
    ⟨f i,List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
  have hBij : Function.Bijective embed := by
    constructor
    · intro a b h
      exact f.injective (congrArg Subtype.val h)
    · intro v
      obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp v.property)
      exact ⟨i,Subtype.ext hi⟩
  let iso : (G.comap f) ≃g G.induce (l.toFinset : Set (Fin n)) :=
    { Equiv.ofBijective embed hBij with map_rel_iff' := by intro a b; rfl }
  exact iso.card_edgeFinset_eq

#print axioms regular_balanced_partition_internal_edge_count
#print axioms list_comap_edge_count_eq_induce

end WeissExecutableCount
