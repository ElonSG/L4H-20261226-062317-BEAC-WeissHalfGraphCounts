import WeissBoundaryFactorBound
import Mathlib.Combinatorics.SimpleGraph.Tutte

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private def cutNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (G.Adj v)

private theorem cut_neighbors_eq_inter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : cutNeighbors G S v = G.neighborFinset v ∩ S := by
  ext w
  simp [cutNeighbors,G.mem_neighborFinset,and_comm]

private theorem sum_inner_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) :
    (∑ v ∈ B, (cutNeighbors G B v).card) = 2*(G.induce (B : Set (Fin n))).edgeFinset.card := by
  classical
  let H := G.induce (B : Set (Fin n))
  have hDegree (v : B) : (cutNeighbors G B v).card = H.degree v := by
    have hMap : (H.neighborFinset v).map (.subtype (· ∈ (B : Set (Fin n)))) =
        cutNeighbors G B v := by
      ext w
      constructor
      · intro hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_filter.mpr ⟨z.property,(H.mem_neighborFinset v z).mp hz⟩
      · intro hw
        obtain ⟨hwB,hAdj⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_map.mpr ⟨⟨w,hwB⟩,(H.mem_neighborFinset v _).mpr hAdj,rfl⟩
    rw [← hMap,Finset.card_map,H.card_neighborFinset_eq_degree]
  rw [← H.sum_degrees_eq_twice_card_edges, Finset.univ_eq_attach, ← Finset.sum_attach]
  exact Finset.sum_congr rfl (fun v _ => hDegree v)

private theorem quartic_cut_size_of_odd_block {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) (hConn : G.Connected)
    (B S : Finset (Fin n)) (hS : S.Nonempty) (hDisj : Disjoint B S) (hOdd : Odd B.card)
    (hOutside : ∀ v ∈ B, ∀ w, G.Adj v w → w ∉ B → w ∈ S) :
    9 ≤ B.card + 2 * ∑ v ∈ B, (cutNeighbors G S v).card := by
  classical
  let H := G.induce (B : Set (Fin n))
  let cut := ∑ v ∈ B, (cutNeighbors G S v).card
  have hBalance : 4*B.card = cut + 2*H.edgeFinset.card := by
    rw [← sum_inner_degree G B]
    unfold cut
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ B, G.degree v := by simp [hReg,Nat.mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← G.card_neighborFinset_eq_degree]
        have hUnion : cutNeighbors G S v ∪ cutNeighbors G B v = G.neighborFinset v := by
          ext w
          rw [G.mem_neighborFinset]
          simp only [cutNeighbors,Finset.mem_union,Finset.mem_filter]
          constructor
          · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
          · intro h
            by_cases hw : w ∈ B
            · exact .inr ⟨hw,h⟩
            · exact .inl ⟨hOutside v hv w h hw,h⟩
        have hApart : Disjoint (cutNeighbors G S v) (cutNeighbors G B v) :=
          hDisj.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [← hUnion,Finset.card_union_of_disjoint hApart]
  have hPositive : 0 < cut := by
    obtain ⟨s,hs⟩ := hS
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hOdd.pos
    obtain ⟨v,hv,w,hw,hvw⟩ := exists_connected_crossing_edge hConn B hu
      (fun h => Finset.disjoint_left.mp hDisj h hs)
    have hMem : w ∈ cutNeighbors G S v := Finset.mem_filter.mpr ⟨hOutside v hv w hvw hw,hvw⟩
    have hLocal : 0 < (cutNeighbors G S v).card := Finset.card_pos.mpr ⟨w,hMem⟩
    change 0 < ∑ x ∈ B, (cutNeighbors G S x).card
    exact lt_of_lt_of_le hLocal (Finset.single_le_sum
      (f := fun x => (cutNeighbors G S x).card) (fun _ _ => Nat.zero_le _) hv)
  have hInternal : H.edgeFinset.card ≤ B.card.choose 2 := by
    simpa [H] using H.card_edgeFinset_le_card_choose_two
  change 9 ≤ B.card + 2*cut
  by_cases hOne : B.card = 1
  · rw [hOne] at hInternal
    change H.edgeFinset.card ≤ 0 at hInternal
    omega
  by_cases hThree : B.card = 3
  · rw [hThree] at hInternal
    change H.edgeFinset.card ≤ 3 at hInternal
    omega
  obtain ⟨k,hOdd⟩ := hOdd
  omega

private theorem cut_neighbor_sum_symmetric {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A S : Finset (Fin n)) :
    (∑ v ∈ A, (cutNeighbors G S v).card) = ∑ v ∈ S, (cutNeighbors G A v).card := by
  classical
  simp only [cutNeighbors, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : G.Adj v w
  · simp [h,h.symm]
  · simp [h,show ¬ G.Adj w v from fun h' => h h'.symm]

theorem quartic_odd_block_budget {n : ℕ} {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (hConn : G.Connected) (S : Finset (Fin n)) (hS : S.Nonempty)
    (U : Finset ι) (blocks : ι → Finset (Fin n))
    (hDisj : Set.PairwiseDisjoint (↑U : Set ι) blocks)
    (hApart : ∀ i ∈ U, Disjoint (blocks i) S)
    (hOdd : ∀ i ∈ U, Odd (blocks i).card)
    (hOutside : ∀ i ∈ U, ∀ v ∈ blocks i, ∀ w, G.Adj v w → w ∉ blocks i → w ∈ S) :
    9*U.card ≤ n + 7*S.card := by
  classical
  let A := U.biUnion blocks
  have hDisjoint : Disjoint A S := by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hApart i hi) hvi hs
  have hVert := Finset.card_le_univ (A ∪ S)
  rw [Finset.card_union_of_disjoint hDisjoint,Fintype.card_fin] at hVert
  have hSumCard : A.card = ∑ i ∈ U, (blocks i).card := Finset.card_biUnion hDisj
  have hSumCut : (∑ i ∈ U, ∑ v ∈ blocks i, (cutNeighbors G S v).card) ≤ 4*S.card := by
    rw [← Finset.sum_biUnion hDisj]
    change (∑ v ∈ A, (cutNeighbors G S v).card) ≤ _
    rw [cut_neighbor_sum_symmetric]
    calc
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v _ => by
        rw [cut_neighbors_eq_inter, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
      _ = _ := by simp [hReg,Nat.mul_comm]
  have hBudget := Finset.sum_le_sum (s := U)
    (fun i hi => quartic_cut_size_of_odd_block G hReg hConn (blocks i) S hS
      (hApart i hi) (hOdd i hi) (hOutside i hi))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hBudget
  omega

#print axioms quartic_odd_block_budget

end WeissExecutableCount
