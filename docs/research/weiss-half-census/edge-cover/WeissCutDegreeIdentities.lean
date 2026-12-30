import WeissQuarticCutBudget

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

def crossDegreeSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : ℕ :=
  ∑ v ∈ A, (G.neighborFinset v ∩ B).card

theorem cross_degree_sum_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : crossDegreeSum G A B = crossDegreeSum G B A := by
  classical
  have hFilter (v : Fin n) (S : Finset (Fin n)) :
      G.neighborFinset v ∩ S = S.filter (G.Adj v) := by
    ext u
    simp [Finset.mem_inter,and_comm]
  simp only [crossDegreeSum,hFilter,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj u v
  · simp [h,h.symm]
  · simp [h,show ¬ G.Adj v u from fun h' => h h'.symm]

theorem inner_degree_sum_eq_twice_edges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) :
    crossDegreeSum G A A = 2*(G.induce (A : Set (Fin n))).edgeFinset.card := by
  classical
  let H := G.induce (A : Set (Fin n))
  have hDegree (v : A) : (G.neighborFinset v ∩ A).card = H.degree v := by
    have h := congrArg Finset.card (G.map_neighborFinset_induce (s := (A : Set (Fin n))) v)
    simpa only [Finset.card_map,card_neighborFinset_eq_degree,← SimpleGraph.ncard_neighborSet,
      Finset.toFinset_coe,H] using h.symm
  unfold crossDegreeSum
  rw [← H.sum_degrees_eq_twice_card_edges,Finset.univ_eq_attach,← Finset.sum_attach]
  exact Finset.sum_congr rfl (fun v _ => hDegree v)

theorem degree_sum_split {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n))
    (hAll : A ∪ B = Finset.univ) (hApart : Disjoint A B) :
    2*(G.induce (A : Set (Fin n))).edgeFinset.card + crossDegreeSum G A B =
      ∑ v ∈ A, G.degree v := by
  classical
  rw [← inner_degree_sum_eq_twice_edges]
  unfold crossDegreeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hCover : G.neighborFinset v ∩ A ∪ G.neighborFinset v ∩ B = G.neighborFinset v := by
    rw [← Finset.inter_union_distrib_left,hAll,Finset.inter_univ]
  have hDisj : Disjoint (G.neighborFinset v ∩ A) (G.neighborFinset v ∩ B) :=
    hApart.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hDisj,hCover,G.card_neighborFinset_eq_degree]

theorem regular_degree_sum_split {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hReg : ∀ v, G.degree v = d) (A B : Finset (Fin n))
    (hAll : A ∪ B = Finset.univ) (hApart : Disjoint A B) :
    2*(G.induce (A : Set (Fin n))).edgeFinset.card + crossDegreeSum G A B = d*A.card := by
  simpa [hReg,Nat.mul_comm] using degree_sum_split G A B hAll hApart

theorem induced_edge_count_insert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (v : Fin n) (hv : v ∉ A) :
    (G.induce (↑(insert v A) : Set (Fin n))).edgeFinset.card =
      (G.induce (A : Set (Fin n))).edgeFinset.card + (G.neighborFinset v ∩ A).card := by
  classical
  have hDiags : (G.neighborFinset v ∩ ({v} : Finset (Fin n))).card = 0 := by
    have hEmpty : G.neighborFinset v ∩ ({v} : Finset (Fin n)) = ∅ := by
      ext w
      simp
    rw [hEmpty,Finset.card_empty]
  have hUnion (w : Fin n) :
      (G.neighborFinset w ∩ insert v A).card =
        (G.neighborFinset w ∩ A).card + (G.neighborFinset w ∩ ({v} : Finset (Fin n))).card := by
    have hSet : G.neighborFinset w ∩ insert v A =
        G.neighborFinset w ∩ A ∪ G.neighborFinset w ∩ ({v} : Finset (Fin n)) := by
      ext u
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
      tauto
    rw [hSet,Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro u hu hx
    have he := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
    exact hv (he ▸ (Finset.mem_inter.mp hu).2)
  have hCross : (∑ w ∈ A, (G.neighborFinset w ∩ ({v} : Finset (Fin n))).card) =
      (G.neighborFinset v ∩ A).card := by
    have h := cross_degree_sum_comm G A {v}
    simpa only [crossDegreeSum,Finset.sum_singleton] using h
  have hBig := inner_degree_sum_eq_twice_edges G (insert v A)
  have hSmall := inner_degree_sum_eq_twice_edges G A
  unfold crossDegreeSum at hBig hSmall
  rw [Finset.sum_insert hv] at hBig
  simp only [hUnion,hDiags,add_zero,Finset.sum_add_distrib] at hBig
  omega

#print axioms regular_degree_sum_split
#print axioms induced_edge_count_insert

end WeissExecutableCount
