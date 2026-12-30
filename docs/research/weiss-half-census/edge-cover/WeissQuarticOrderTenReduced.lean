import WeissQuarticOrderEleven
import WeissElevenNonregularProfiles
import WeissElevenDensePartitionExclusion
import WeissElevenTwoLowDense

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

theorem half_degree_at_most_four_order_le_ten_of_partition_bounds
    (hFive : ∀ E : Finset (Sym2 (Fin 5)), E ⊆ edges → (∀ v, (graph E).degree v ≤ 4) →
      6 ≤ E.card → degreeFourTemplateEnergy E ≤ 553250)
    (hSixSeven : ∀ E : Finset (Sym2 (Fin 6)), E ⊆ edges → (∀ v, (graph E).degree v ≤ 4) →
      7 ≤ E.card → degreeFourTemplateEnergy E ≤ 7923444)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) : n ≤ 10 := by
  have hEleven := half_degree_at_most_four_order_le_eleven G hHalf hMax
  by_contra! hNot
  have hEq : n = 11 := by omega
  subst n
  have hPartition : ∃ A B : Finset (Fin 11),
      A ∪ B = Finset.univ ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 6 ∧
      6 ≤ (G.induce (A : Set (Fin 11))).edgeFinset.card ∧
      7 ≤ (G.induce (B : Set (Fin 11))).edgeFinset.card := by
    rcases half_eleven_degree_four_profile G hHalf hMax with hReg | ⟨hDegree,hLow⟩
    · obtain ⟨A,B,hAll,hDisj,hSizeA,hSizeB,hDenseA,hDenseB⟩ :=
        quartic_eleven_dense_partition G hReg
      exact ⟨A,B,hAll,hDisj,hSizeA,hSizeB,hDenseA,(by omega)⟩
    · exact dense_partition_of_two_degree_three G hDegree hLow
  obtain ⟨A,B,hAll,hDisj,hSizeA,hSizeB,hDenseA,hDenseB⟩ := hPartition
  exact no_half_order_eleven_of_dense_partition_bounds G hMax A B
    hAll hDisj hSizeA hSizeB hDenseA hDenseB hFive hSixSeven hHalf

#print axioms half_degree_at_most_four_order_le_ten_of_partition_bounds

end WeissExecutableCount
