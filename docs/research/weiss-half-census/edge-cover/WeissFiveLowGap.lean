import WeissMatchingEdgeCover
import WeissMatchingSelection
import WeissSubcubicSmallProfile

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private theorem five_degree_arithmetic (a b c d e : ℕ)
    (ha : 2 ≤ a ∧ a ≤ 3) (hb : 2 ≤ b ∧ b ≤ 3) (hc : 2 ≤ c ∧ c ≤ 3)
    (hd : 2 ≤ d ∧ d ≤ 3) (he : 2 ≤ e ∧ e ≤ 3) (hSum : a+b+c+d+e = 12) :
    (mergeCoverSquaredBound (a-1) (b-1)-1) * (mergeCoverSquaredBound (c-1) (d-1)-1) *
      (2^e-1) < 1024 := by
  obtain ⟨haLow,haHigh⟩ := ha
  obtain ⟨hbLow,hbHigh⟩ := hb
  obtain ⟨hcLow,hcHigh⟩ := hc
  obtain ⟨hdLow,hdHigh⟩ := hd
  obtain ⟨heLow,heHigh⟩ := he
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    interval_cases d <;> interval_cases e <;> norm_num at hSum <;> norm_num [mergeCoverSquaredBound]

theorem half_subcubic_order_five_has_one_degree_two
    (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hSub : ∀ w, G.degree w ≤ 3) :
    (Finset.univ.filter (fun v => G.degree v = 2)).card = 1 := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v = 2)
  obtain ⟨hUpper, _, hEdges, hProduct⟩ :=
    subcubic_degrees_and_edge_product (by decide : 2 < 5) G hHalf hSub
  change low.card ≤ 5 at hUpper
  change 2*G.edgeFinset.card = 15-low.card at hEdges
  change (8:ℕ)^(5-low.card)*4^low.card ≤ 4*(7^(5-low.card)*3^low.card) at hProduct
  have hCases : low.card = 1 ∨ low.card = 3 := by
    generalize h : low.card = k at hUpper hEdges hProduct ⊢
    interval_cases k <;> norm_num at hProduct <;> omega
  rcases hCases with hOne | hThree
  · exact hOne
  · exfalso
    have hSix : G.edgeFinset.card = 6 := by omega
    have hMin (w : Fin 5) : 2 ≤ G.degree w :=
      half_degree_at_least_two (by decide : 2 < 5) G hHalf w
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < low.card by omega)
    have hTwo : G.degree u = 2 := (Finset.mem_filter.mp hu).2
    obtain ⟨v, hv⟩ : (G.neighborFinset u).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hTwo]; decide)
    have hUV : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    let p : Fin 5 × Fin 5 := (u,v)
    have hAdj (r : Fin 5 × Fin 5) (hr : r ∈ ({p} : Finset (Fin 5 × Fin 5))) :
        G.Adj r.1 r.2 := by
      rw [Finset.mem_singleton.mp hr]
      exact hUV
    have hDisj : Set.PairwiseDisjoint (↑({p} : Finset (Fin 5 × Fin 5)) : Set (Fin 5 × Fin 5))
        (fun r => ({r.1,r.2} : Finset (Fin 5))) := by
      intro r hr s hs hNe
      exact (hNe ((Finset.mem_singleton.mp hr).trans (Finset.mem_singleton.mp hs).symm)).elim
    have hRoom : (∑ r ∈ ({p} : Finset (Fin 5 × Fin 5)), (G.degree r.1 + G.degree r.2 - 1)) <
        G.edgeFinset.card := by
      rw [Finset.sum_singleton, hSix]
      change G.degree u + G.degree v - 1 < 6
      have hV := hSub v
      omega
    obtain ⟨q, hq, hAdj', hDisj'⟩ := extend_matching_of_card_bound G {p} hAdj hDisj hRoom
    let M := insert q ({p} : Finset (Fin 5 × Fin 5))
    have hpMem : p ∈ M := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hqMem : q ∈ M := Finset.mem_insert_self _ _
    have hqp : q ≠ p := fun h => hq (Finset.mem_singleton.mpr h)
    have hPair : Disjoint ({q.1,q.2} : Finset (Fin 5)) {u,v} := hDisj' hqMem hpMem hqp
    let used := M.biUnion (fun r => ({r.1,r.2} : Finset (Fin 5)))
    let R := (Finset.univ : Finset (Fin 5)) \ used
    have hUsed : used = ({q.1,q.2} : Finset (Fin 5)) ∪ {u,v} := by
      simp [used, M, p]
    have hR : R.card = 1 := by
      have hRemain := remaining_matching_card G M hAdj' hDisj'
      simpa [R, used, M, Finset.card_insert_of_notMem hq] using hRemain
    obtain ⟨z,hZ⟩ := Finset.card_eq_one.mp hR
    have hApart : Disjoint used R := Finset.disjoint_left.mpr
      (fun _ hu' hr => (Finset.mem_sdiff.mp hr).2 hu')
    have hAll : used ∪ R = (Finset.univ : Finset (Fin 5)) := by
      rw [Finset.union_comm]
      exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hSum := G.sum_degrees_eq_twice_card_edges
    rw [← hAll, Finset.sum_union hApart, hUsed, Finset.sum_union hPair,
      Finset.sum_pair (G.ne_of_adj (hAdj' q hqMem)), Finset.sum_pair (G.ne_of_adj hUV),
      hZ, Finset.sum_singleton, hSix] at hSum
    have hArithmetic := five_degree_arithmetic (G.degree q.1) (G.degree q.2)
      (G.degree u) (G.degree v) (G.degree z) ⟨hMin _,hSub _⟩ ⟨hMin _,hSub _⟩
      ⟨hMin _,hSub _⟩ ⟨hMin _,hSub _⟩ ⟨hMin _,hSub _⟩ (by omega)
    have h := connected_count_sq_le_matching_boundary_product (by decide : 2 < 5) G M hAdj' hDisj'
    change _ ≤ (∏ r ∈ M, (mergeCoverSquaredBound (G.degree r.1-1) (G.degree r.2-1)-1)) *
      ∏ w ∈ R, (2^G.degree w-1) at h
    rw [show M = insert q {p} from rfl, Finset.prod_insert hq, Finset.prod_singleton,
      hZ, Finset.prod_singleton] at h
    have hGraph : graph G.edgeFinset = G := by
      rw [graph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
      fun _ he => G.not_isDiag_of_mem_edgeFinset he
    have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
    rw [half, decide_eq_true_eq, hSix] at hHalf'
    have hExact : connectedCount G.edgeFinset = 32 := by norm_num at hHalf'; omega
    have hContr := h.trans_lt hArithmetic
    norm_num [hExact] at hContr

#print axioms half_subcubic_order_five_has_one_degree_two

end WeissExecutableCount
