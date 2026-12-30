import WeissEdgeCoverAdjacentBound
import WeissSubcubicTenReduction

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem cube_edge_pair_bound (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hCube : ∀ v, G.degree v = 3) : (connectedCount G.edgeFinset)^2 ≤ 43*7^8 := by
  classical
  let u : Fin 10 := 0
  have hNonempty : (G.neighborFinset u).Nonempty := by
    exact Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hCube]; decide)
  obtain ⟨v, hvSet⟩ := hNonempty
  have hAdj : G.Adj u v := (G.mem_neighborFinset u v).mp hvSet
  have hNe := G.ne_of_adj hAdj
  let remainder := ((Finset.univ : Finset (Fin 10)).erase u).erase v
  have hvMem : v ∈ (Finset.univ : Finset (Fin 10)).erase u := by simp [hNe.symm]
  have hRemCard : remainder.card = 8 := by
    unfold remainder
    rw [Finset.card_erase_of_mem hvMem, Finset.card_erase_of_mem (Finset.mem_univ u)]
    decide
  have hCount := connected_count_sq_le_adjacent_degree_product (by decide : 1 < 10) G hAdj
  simp only [hCube] at hCount
  change (connectedCount G.edgeFinset)^2 ≤ mergeCoverSquaredBound 2 2 *
    ∏ _ ∈ remainder, (7 : ℕ) at hCount
  rw [Finset.prod_const, hRemCard] at hCount
  exact hCount

theorem no_subcubic_half_order_ten (G : SimpleGraph (Fin 10))
    [DecidableRel G.Adj] (hDegree : ∀ v, G.degree v ≤ 3) : ¬ weissHalf G := by
  intro hHalf
  have hCube := half_subcubic_order_ten_is_cubic G hHalf hDegree
  have hBound := cube_edge_pair_bound G hCube
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp [hCube] at hSum
  have hCard : G.edgeFinset.card = 15 := by omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeFinset he
  have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq,hCard] at hHalf'
  have hExact : connectedCount G.edgeFinset = 16384 := by norm_num at hHalf'; omega
  norm_num [hExact] at hBound

#print axioms no_subcubic_half_order_ten

theorem half_subcubic_order_le_nine {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hDegree : ∀ v, G.degree v ≤ 3) :
    n ≤ 9 := by
  have hUpper := half_subcubic_order_le_ten G hHalf hDegree
  by_contra! hLarge
  have hn : n = 10 := by omega
  subst n
  exact no_subcubic_half_order_ten G hDegree hHalf

#print axioms half_subcubic_order_le_nine

end WeissExecutableCount
