import WeissQuarticFourCycle
import WeissCutDegreeIdentities

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem quartic_eleven_dense_five_of_square (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (A : Finset (Fin 11)) (hSize : A.card = 4)
    (hInside : ∀ v ∈ A, 2 ≤ (G.neighborFinset v ∩ A).card)
    (hReg : ∀ v ∈ A, G.degree v = 4) :
    ∃ W : Finset (Fin 11), W.card = 5 ∧ 6 ≤ (G.induce (W : Set (Fin 11))).edgeFinset.card := by
  classical
  let B : Finset (Fin 11) := Finset.univ \ A
  let e := (G.induce (A : Set (Fin 11))).edgeFinset.card
  have hAll : A ∪ B = Finset.univ := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hApart : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  have hSizeB : B.card = 7 := by
    have h := congrArg Finset.card hAll
    rw [Finset.card_union_of_disjoint hApart,hSize,Finset.card_univ,Fintype.card_fin] at h
    omega
  have hESum := degree_sum_split G A B hAll hApart
  rw [cross_degree_sum_comm G A B,
    show (∑ v ∈ A, G.degree v) = ∑ _ ∈ A, (4 : ℕ) from Finset.sum_congr rfl hReg,
    Finset.sum_const,Nat.nsmul_eq_mul,hSize] at hESum
  change 2*e + crossDegreeSum G B A = 16 at hESum
  have hLower : 4 ≤ e := by
    have hTwice := inner_degree_sum_eq_twice_edges G A
    have hLe : (∑ _ ∈ A, (2 : ℕ)) ≤ crossDegreeSum G A A :=
      Finset.sum_le_sum hInside
    rw [hTwice,Finset.sum_const,Nat.nsmul_eq_mul,hSize] at hLe
    change 8 ≤ 2*e at hLe
    omega
  have hUpper : e ≤ 6 := by
    have h := (G.induce (A : Set (Fin 11))).card_edgeFinset_le_card_choose_two
    have hCard : Fintype.card (A : Set (Fin 11)) = 4 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset,hSize]
    rw [hCard] at h
    exact h
  have hExists : ∃ v ∈ B, 6 ≤ e + (G.neighborFinset v ∩ A).card := by
    by_contra! hNone
    by_cases hFive : 5 ≤ e
    · have hZero (v) (hv : v ∈ B) : (G.neighborFinset v ∩ A).card ≤ 0 := by
        have h := hNone v hv
        omega
      have hCut : crossDegreeSum G B A ≤ 0 := by
        have h : crossDegreeSum G B A ≤ ∑ _ ∈ B, (0 : ℕ) := Finset.sum_le_sum hZero
        simpa using h
      omega
    · have hOne (v) (hv : v ∈ B) : (G.neighborFinset v ∩ A).card ≤ 1 := by
        have h := hNone v hv
        omega
      have hCut : crossDegreeSum G B A ≤ 7 := by
        have h : crossDegreeSum G B A ≤ ∑ _ ∈ B, (1 : ℕ) := Finset.sum_le_sum hOne
        simpa [hSizeB] using h
      omega
  obtain ⟨v,hv,hDense⟩ := hExists
  have hNot : v ∉ A := (Finset.mem_sdiff.mp hv).2
  refine ⟨insert v A,by rw [Finset.card_insert_of_notMem hNot,hSize],?_⟩
  rw [induced_edge_count_insert G A v hNot]
  exact hDense

theorem quartic_eleven_dense_five_vertices (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ W : Finset (Fin 11), W.card = 5 ∧ 6 ≤ (G.induce (W : Set (Fin 11))).edgeFinset.card := by
  obtain ⟨A,hSize,hInside⟩ := quartic_eleven_square_vertices G hReg
  exact quartic_eleven_dense_five_of_square G A hSize hInside (fun v _ => hReg v)

theorem quartic_eleven_dense_partition (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ A B : Finset (Fin 11), A ∪ B = Finset.univ ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 6 ∧
      6 ≤ (G.induce (A : Set (Fin 11))).edgeFinset.card ∧
      8 ≤ (G.induce (B : Set (Fin 11))).edgeFinset.card := by
  classical
  obtain ⟨A,hSizeA,hDenseA⟩ := quartic_eleven_dense_five_vertices G hReg
  let B : Finset (Fin 11) := Finset.univ \ A
  have hAll : A ∪ B = Finset.univ := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hApart : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  have hSizeB : B.card = 6 := by
    have h := congrArg Finset.card hAll
    rw [Finset.card_union_of_disjoint hApart,hSizeA,Finset.card_univ,Fintype.card_fin] at h
    omega
  have hA := regular_degree_sum_split G 4 hReg A B hAll hApart
  have hB := regular_degree_sum_split G 4 hReg B A (by rw [Finset.union_comm,hAll]) hApart.symm
  rw [cross_degree_sum_comm G A B,hSizeA] at hA
  rw [hSizeB] at hB
  exact ⟨A,B,hAll,hApart,hSizeA,hSizeB,hDenseA,by omega⟩

#print axioms quartic_eleven_dense_partition

end WeissExecutableCount
