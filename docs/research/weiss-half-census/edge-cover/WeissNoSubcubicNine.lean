import WeissEdgeCoverAdjacentBound
import WeissSubcubicNineReduction
import WeissNoSubcubicTen

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem no_subcubic_half_order_nine (G : SimpleGraph (Fin 9))
    [DecidableRel G.Adj] (hDegree : ∀ v, G.degree v ≤ 3) : ¬ weissHalf G := by
  classical
  intro hHalf
  obtain ⟨u, hTwo, hOthers⟩ := half_subcubic_order_nine_degrees G hHalf hDegree
  have hNonempty : (G.neighborFinset u).Nonempty := by
    exact Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hTwo]; decide)
  obtain ⟨v, hvSet⟩ := hNonempty
  have hAdj : G.Adj u v := (G.mem_neighborFinset u v).mp hvSet
  have hNe := G.ne_of_adj hAdj
  have hThree := hOthers v hNe.symm
  let remainder := ((Finset.univ : Finset (Fin 9)).erase u).erase v
  have hvMem : v ∈ (Finset.univ : Finset (Fin 9)).erase u := by simp [hNe.symm]
  have hRemCard : remainder.card = 7 := by
    unfold remainder
    rw [Finset.card_erase_of_mem hvMem, Finset.card_erase_of_mem (Finset.mem_univ u)]
    decide
  have hRemaining : (∏ w ∈ remainder, (2^(G.degree w)-1 : ℕ)) = 7^7 := by
    calc
      _ = ∏ _ ∈ remainder, 7 := by
        apply Finset.prod_congr rfl
        intro w hw
        have hwNe := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        norm_num [hOthers w hwNe]
      _ = _ := by rw [Finset.prod_const, hRemCard]
  have hCount := connected_count_sq_le_adjacent_degree_product (by decide : 1 < 9) G hAdj
  change (connectedCount G.edgeFinset)^2 ≤
    mergeCoverSquaredBound (G.degree u - 1) (G.degree v - 1) *
      ∏ w ∈ remainder, (2^(G.degree w) - 1) at hCount
  rw [hTwo, hThree, hRemaining] at hCount
  have hSum := G.sum_degrees_eq_twice_card_edges
  have hRestSum : (∑ w ∈ (Finset.univ : Finset (Fin 9)).erase u, G.degree w) = 24 := by
    calc
      _ = ∑ _ ∈ (Finset.univ : Finset (Fin 9)).erase u, 3 :=
        Finset.sum_congr rfl (fun w hw => hOthers w (Finset.mem_erase.mp hw).1)
      _ = 24 := by simp [Finset.card_erase_of_mem]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), hRestSum, hTwo] at hSum
  have hCard : G.edgeFinset.card = 13 := by omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeFinset he
  have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half, decide_eq_true_eq, hCard] at hHalf'
  have hExact : connectedCount G.edgeFinset = 4096 := by norm_num at hHalf'; omega
  norm_num [hExact, mergeCoverSquaredBound] at hCount

theorem half_subcubic_order_le_eight {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hDegree : ∀ v, G.degree v ≤ 3) : n ≤ 8 := by
  have hUpper := half_subcubic_order_le_nine G hHalf hDegree
  by_contra! hLarge
  have hn : n = 9 := by omega
  subst n
  exact no_subcubic_half_order_nine G hDegree hHalf

#print axioms no_subcubic_half_order_nine
#print axioms half_subcubic_order_le_eight

end WeissExecutableCount
