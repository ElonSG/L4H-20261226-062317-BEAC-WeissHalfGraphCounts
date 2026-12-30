import WeissElevenTwoLowSquare
import WeissQuarticElevenDenseBlocks

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem dense_partition_of_two_degree_three (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hDegree : ∀ v, G.degree v = 3 ∨ G.degree v = 4)
    (hLow : (Finset.univ.filter fun v => G.degree v = 3).card = 2) :
    ∃ A B : Finset (Fin 11), A ∪ B = Finset.univ ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 6 ∧
      6 ≤ (G.induce (A : Set (Fin 11))).edgeFinset.card ∧
      7 ≤ (G.induce (B : Set (Fin 11))).edgeFinset.card := by
  classical
  obtain ⟨W,hW,hInternal,hRegular⟩ := square_with_degree_four_vertices_of_two_degree_three
    G hDegree hLow
  obtain ⟨A,hSizeA,hDenseA⟩ := quartic_eleven_dense_five_of_square G W hW hInternal hRegular
  let B : Finset (Fin 11) := Finset.univ \ A
  have hAll : A ∪ B = Finset.univ := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hApart : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  have hSizeB : B.card = 6 := by
    have h := congrArg Finset.card hAll
    rw [Finset.card_union_of_disjoint hApart,hSizeA,Finset.card_univ,Fintype.card_fin] at h
    omega
  have hA := degree_sum_split G A B hAll hApart
  have hB := degree_sum_split G B A (by rw [Finset.union_comm,hAll]) hApart.symm
  rw [cross_degree_sum_comm G A B] at hA
  let deficit (v : Fin 11) := 4-G.degree v
  have hMax (v : Fin 11) : G.degree v ≤ 4 := by rcases hDegree v with h | h <;> omega
  have hDefSum : (∑ v : Fin 11, deficit v) = 2 := by
    rw [← hLow,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun v _ => by rcases hDegree v with h | h <;> simp [deficit,h])
  have hSplit : (∑ v ∈ A, deficit v) + (∑ v ∈ B, deficit v) = 2 := by
    rw [← Finset.sum_union hApart,hAll]
    exact hDefSum
  have hNorm (S : Finset (Fin 11)) :
      (∑ v ∈ S, G.degree v) + (∑ v ∈ S, deficit v) = 4*S.card := by
    rw [← Finset.sum_add_distrib]
    have hSum : (∑ v ∈ S, (G.degree v + deficit v)) = ∑ _ ∈ S, (4 : ℕ) :=
      Finset.sum_congr rfl (fun v _ => Nat.add_sub_of_le (hMax v))
    rw [hSum]
    simp [Nat.mul_comm]
  have h1 := hNorm A
  have h2 := hNorm B
  rw [hSizeA] at h1
  rw [hSizeB] at h2
  exact ⟨A,B,hAll,hApart,hSizeA,hSizeB,hDenseA,by omega⟩

#print axioms dense_partition_of_two_degree_three

end WeissExecutableCount
