import WeissQuarticEvenPerfect
import WeissMatchingEdgeCover
import WeissSubgraphMatchingPairs

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem half_order_twelve_excludes_two_degree_three
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hDegree : ∀ v, G.degree v = 3 ∨ G.degree v = 4)
    (hLow : (Finset.univ.filter fun v => G.degree v = 3).card = 2) : False := by
  classical
  let low (v : Fin 12) : ℕ := if G.degree v = 3 then 1 else 0
  have hSumLow : (∑ v : Fin 12, low v) = 2 := by
    rw [← hLow,Finset.card_eq_sum_ones,Finset.sum_filter]
  have hDeficit : (∑ v : Fin 12, (4-G.degree v)) = 2 := by
    rw [← hSumLow]
    apply Finset.sum_congr rfl
    intro v _
    rcases hDegree v with h | h <;> simp [low,h]
  have hMax (v : Fin 12) : G.degree v ≤ 4 := by rcases hDegree v with h | h <;> omega
  obtain ⟨F,hPerfect⟩ := degree_four_even_perfect_matching_of_deficit_bound G hMax
    (by rw [hDeficit]; decide) (by decide) (weiss_half_connected hHalf)
  obtain ⟨M,hCard,hAdj,hDisj⟩ := matching_pairs_of_subgraph G F hPerfect.1
  have hSize : M.card = 6 := by
    rw [Subgraph.isSpanning_iff.mp hPerfect.2,Set.ncard_univ,Nat.card_fin] at hCard
    omega
  let pairs (p : Fin 12 × Fin 12) : Finset (Fin 12) := {p.1,p.2}
  let used := M.biUnion pairs
  have hUsed : used = Finset.univ := by
    have hU : used.card = 12 := by
      rw [Finset.card_biUnion hDisj]
      calc
        _ = ∑ _ ∈ M, (2 : ℕ) := Finset.sum_congr rfl (fun p hp =>
          Finset.card_pair (G.ne_of_adj (hAdj p hp)))
        _ = _ := by simp [hSize]
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hU,Finset.card_univ,Fintype.card_fin]
  let q (p : Fin 12 × Fin 12) := low p.1 + low p.2
  let cost (p : Fin 12 × Fin 12) := mergeCoverSquaredBound (G.degree p.1-1) (G.degree p.2-1)-1
  have hCount : (∑ p ∈ M, q p) = 2 := by
    rw [← hSumLow,← hUsed,Finset.sum_biUnion hDisj]
    exact Finset.sum_congr rfl (fun p hp => (Finset.sum_pair (G.ne_of_adj (hAdj p hp))).symm)
  have hCost (p : Fin 12 × Fin 12) : cost p * 20^(q p) ≤ 210 * 9^(q p) := by
    rcases hDegree p.1 with ha | ha <;> rcases hDegree p.2 with hb | hb <;>
      norm_num [cost,q,low,mergeCoverSquaredBound,ha,hb]
  have hBound : (∏ p ∈ M, cost p) * 20^2 ≤ 210^6 * 9^2 := by
    calc
      _ = ∏ p ∈ M, cost p * 20^(q p) := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hCount]
      _ ≤ ∏ p ∈ M, 210 * 9^(q p) := Finset.prod_le_prod (fun p _ => hCost p)
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,hSize,Finset.prod_pow_eq_pow_sum,hCount]
  have hEdge : G.edgeFinset.card = 23 := by
    have hDegreeSum : (∑ v : Fin 12, G.degree v) + (∑ v : Fin 12, (4-G.degree v)) = 48 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _ : Fin 12, (4 : ℕ) := Finset.sum_congr rfl
          (fun v _ => Nat.add_sub_of_le (hMax v))
        _ = _ := by decide
    rw [G.sum_degrees_eq_twice_card_edges,hDeficit] at hDegreeSum
    omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hHalf' := (half_iff G.edgeFinset (fun _ he => G.not_isDiag_of_mem_edgeFinset he)).mpr
    (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq,hEdge] at hHalf'
  have hVal : connectedCount G.edgeFinset = 4194304 := by
    norm_num at hHalf'
    omega
  have hScore := connected_count_sq_le_matching_boundary_product (by decide : 2 < 12) G M hAdj hDisj
  change (connectedCount G.edgeFinset)^2 ≤ (∏ p ∈ M, cost p) *
    ∏ v ∈ Finset.univ \ used, (2^G.degree v-1) at hScore
  rw [hVal,hUsed,Finset.sdiff_self,Finset.prod_empty,mul_one] at hScore
  have hLower := Nat.mul_le_mul_right (20^2) hScore
  norm_num at hLower hBound
  omega

#print axioms half_order_twelve_excludes_two_degree_three

end WeissExecutableCount
