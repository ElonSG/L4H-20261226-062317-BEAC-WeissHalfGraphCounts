import WeissMatchingEdgeCover
import WeissMatchingSelection
import WeissSubcubicSmallProfile

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private theorem connected_count_sq_le_two_edge_product {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hSub : ∀ w, G.degree w ≤ 3)
    {u v x y : Fin n} (hUV : G.Adj u v) (hXY : G.Adj x y)
    (hPair : Disjoint ({u,v} : Finset (Fin n)) {x,y}) :
    (connectedCount G.edgeFinset)^2 ≤
      (mergeCoverSquaredBound (G.degree u-1) (G.degree v-1)-1) *
      (mergeCoverSquaredBound (G.degree x-1) (G.degree y-1)-1) * 7^(n-4) := by
  classical
  let p : Fin n × Fin n := (u,v)
  let q : Fin n × Fin n := (x,y)
  let M : Finset (Fin n × Fin n) := {p,q}
  have hpq : p ≠ q := by
    intro eq
    have hueq : u = x := congrArg Prod.fst eq
    exact Finset.disjoint_left.mp hPair (Finset.mem_insert_self u {v})
      (hueq.symm ▸ (Finset.mem_insert_self x ({y} : Finset (Fin n))))
  have hM (r : Fin n × Fin n) (hr : r ∈ M) : r = p ∨ r = q := by simpa [M] using hr
  have hAdj (r : Fin n × Fin n) (hr : r ∈ M) : G.Adj r.1 r.2 := by
    obtain rfl | rfl := hM r hr
    · exact hUV
    · exact hXY
  have hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun r => ({r.1,r.2} : Finset (Fin n))) := by
    intro r hr s hs hNe
    obtain rfl | rfl := hM r hr <;> obtain rfl | rfl := hM s hs
    · exact (hNe rfl).elim
    · exact hPair
    · exact hPair.symm
    · exact (hNe rfl).elim
  let R := Finset.univ \ M.biUnion (fun r => ({r.1,r.2} : Finset (Fin n)))
  have hR : R.card = n-4 := by
    have hCard := remaining_matching_card G M hAdj hDisj
    simpa [R, M, hpq, Finset.card_pair] using hCard
  have hFactor : (∏ r ∈ M, (mergeCoverSquaredBound (G.degree r.1-1) (G.degree r.2-1)-1)) =
      (mergeCoverSquaredBound (G.degree u-1) (G.degree v-1)-1) *
      (mergeCoverSquaredBound (G.degree x-1) (G.degree y-1)-1) := by
    rw [show M = insert p {q} from rfl, Finset.prod_insert (by simpa only [Finset.mem_singleton] using hpq),
      Finset.prod_singleton]
  have hRest : (∏ w ∈ R, (2^G.degree w-1 : ℕ)) ≤ 7^(n-4) := by
    rw [← hR, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun w _ => by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hSub w)
      norm_num at h
      omega)
  have hCount := connected_count_sq_le_matching_boundary_product hn G M hAdj hDisj
  change _ ≤ (∏ r ∈ M, (mergeCoverSquaredBound (G.degree r.1-1) (G.degree r.2-1)-1)) *
    ∏ w ∈ R, (2^G.degree w-1) at hCount
  rw [hFactor] at hCount
  exact hCount.trans (Nat.mul_le_mul_left _ hRest)

theorem half_subcubic_order_six_is_cubic (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hHalf : weissHalf G) (hSub : ∀ w, G.degree w ≤ 3) : ∀ w, G.degree w = 3 := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v = 2)
  obtain ⟨hCases, hCubic, hEdges⟩ := half_subcubic_order_six_profiles G hHalf hSub
  change low.card = 0 ∨ low.card = 2 at hCases
  change ∀ w ∉ low, G.degree w = 3 at hCubic
  change 2*G.edgeFinset.card = 18-low.card at hEdges
  rcases hCases with hZero | hTwo
  · intro w
    apply hCubic
    rw [Finset.card_eq_zero.mp hZero]
    exact Finset.notMem_empty w
  · exfalso
    have hEight : G.edgeFinset.card = 8 := by omega
    have hGraph : graph G.edgeFinset = G := by
      rw [graph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
      fun _ he => G.not_isDiag_of_mem_edgeFinset he
    have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
    rw [half, decide_eq_true_eq, hEight] at hHalf'
    have hExact : connectedCount G.edgeFinset = 128 := by norm_num at hHalf'; omega
    obtain ⟨u, v, huv, hLow⟩ := Finset.card_eq_two.mp hTwo
    have hdU : G.degree u = 2 := (Finset.mem_filter.mp (show u ∈ low by simp [hLow])).2
    have hdV : G.degree v = 2 := (Finset.mem_filter.mp (show v ∈ low by simp [hLow])).2
    by_cases hUV : G.Adj u v
    · let p : Fin 6 × Fin 6 := (u,v)
      have hAdj : ∀ r ∈ ({p} : Finset (Fin 6 × Fin 6)), G.Adj r.1 r.2 := by
        intro r hr
        rw [Finset.mem_singleton.mp hr]
        exact hUV
      have hDisj : Set.PairwiseDisjoint (↑({p} : Finset (Fin 6 × Fin 6)) : Set (Fin 6 × Fin 6))
          (fun r => ({r.1,r.2} : Finset (Fin 6))) := by
        intro r hr s hs hNe
        exact (hNe ((Finset.mem_singleton.mp hr).trans (Finset.mem_singleton.mp hs).symm)).elim
      have hRoom : (∑ r ∈ ({p} : Finset (Fin 6 × Fin 6)),
          (G.degree r.1 + G.degree r.2 - 1)) < G.edgeFinset.card := by
        rw [Finset.sum_singleton, hEight]
        change G.degree u + G.degree v - 1 < 8
        norm_num [hdU, hdV]
      obtain ⟨q, hq, hAdj', hDisj'⟩ := extend_matching_of_card_bound G {p} hAdj hDisj hRoom
      have hPQ : Disjoint ({u,v} : Finset (Fin 6)) {q.1,q.2} :=
        hDisj' (by simp : p ∈ insert q ({p} : Finset (Fin 6 × Fin 6)))
          (Finset.mem_insert_self _ _) (fun eq => hq (Finset.mem_singleton.mpr eq.symm))
      have hdX : G.degree q.1 = 3 := hCubic _ (fun hm =>
        Finset.disjoint_left.mp hPQ (hLow ▸ hm) (Finset.mem_insert_self _ _))
      have hdY : G.degree q.2 = 3 := hCubic _ (fun hm =>
        Finset.disjoint_left.mp hPQ (hLow ▸ hm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have h := connected_count_sq_le_two_edge_product (by decide : 2 < 6) G hSub hUV
        (hAdj' q (Finset.mem_insert_self _ _)) hPQ
      norm_num [hExact, hdU, hdV, hdX, hdY, mergeCoverSquaredBound] at h
    · obtain ⟨x, hx⟩ : (G.neighborFinset u).Nonempty :=
        Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hdU]; decide)
      have hUX : G.Adj u x := (G.mem_neighborFinset u x).mp hx
      have hux := G.ne_of_adj hUX
      have hxv : x ≠ v := fun eq => hUV (eq ▸ hUX)
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset (Fin 6)).card < (G.neighborFinset v).card by
          rw [G.card_neighborFinset_eq_degree, hdV, Finset.card_singleton]
          decide)
      have hVY : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      have hvy := G.ne_of_adj hVY
      have hyu : y ≠ u := fun eq => hUV (show G.Adj v u from eq ▸ hVY).symm
      have hxy : x ≠ y := fun eq => hyx (Finset.mem_singleton.mpr eq.symm)
      have hdX : G.degree x = 3 := hCubic _ (by simp [hLow, hux.symm, hxv])
      have hdY : G.degree y = 3 := hCubic _ (by simp [hLow, hyu, hvy.symm])
      have hPairs : Disjoint ({u,x} : Finset (Fin 6)) {v,y} := by
        apply Finset.disjoint_left.mpr
        intro w hW hW'
        obtain rfl | rfl := (show w = u ∨ w = x by simpa using hW)
        · simp [huv, hyu.symm] at hW'
        · simp [hxv, hxy] at hW'
      have h := connected_count_sq_le_two_edge_product (by decide : 2 < 6) G hSub hUX hVY hPairs
      norm_num [hExact, hdU, hdV, hdX, hdY, mergeCoverSquaredBound] at h

#print axioms half_subcubic_order_six_is_cubic

end WeissExecutableCount
