import WeissQuarticNonregular
import WeissQuarticNearPerfect
import WeissSubgraphMatchingPairs

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem half_degree_at_most_four_order_le_thirteen {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) : n ≤ 13 := by
  classical
  by_contra! hn
  have hOrder : 14 ≤ n := by omega
  have hReg := half_quartic_at_least_fourteen_is_regular hOrder G hHalf hMax
  have hConn := weiss_half_connected hHalf
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  have hSeven (M : Finset (Fin n × Fin n)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n)))) (hSize : 7 ≤ M.card) : False := by
    have hEnough : 7 ≤ M.card + low.card := by omega
    exact (not_le_of_gt (quartic_ratio_below_half_squared_of_seven hOrder hEnough))
      (quartic_half_matching_ratio_by_low_degree (by omega) G hHalf hMax M hAdj hDisj)
  by_cases hLarge : 17 ≤ n
  · have hEdgeTwice : 2 * G.edgeFinset.card = 4*n := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simp [hReg,Nat.mul_comm]
    have hBudget : 7*4 < G.edgeFinset.card := by omega
    obtain ⟨M,hCard,hAdj,hDisj⟩ := quartic_matching_exists_of_edge_budget G hMax hBudget
    have hEnough : 5 ≤ M.card + low.card := by omega
    exact (not_le_of_gt (quartic_ratio_below_half_squared_of_five_at_large_order hLarge hEnough))
      (quartic_half_matching_ratio_by_low_degree (by omega) G hHalf hMax M hAdj hDisj)
  by_cases heven : Even n
  · obtain ⟨H,hMatch⟩ := quartic_connected_even_small_perfect_matching (by omega) heven G hReg hConn
    obtain ⟨M,hCard,hAdj,hDisj⟩ := matching_pairs_of_subgraph G H hMatch.1
    rw [Subgraph.isSpanning_iff.mp hMatch.2,Set.ncard_univ,Nat.card_fin] at hCard
    exact hSeven M hAdj hDisj (by omega)
  · obtain ⟨H,hMatch,hVerts⟩ :=
      quartic_connected_odd_small_near_perfect_matching (by omega) (Nat.not_even_iff_odd.mp heven) G hReg hConn
    obtain ⟨M,hCard,hAdj,hDisj⟩ := matching_pairs_of_subgraph G H hMatch
    exact hSeven M hAdj hDisj (by omega)

#print axioms half_degree_at_most_four_order_le_thirteen

end WeissExecutableCount
