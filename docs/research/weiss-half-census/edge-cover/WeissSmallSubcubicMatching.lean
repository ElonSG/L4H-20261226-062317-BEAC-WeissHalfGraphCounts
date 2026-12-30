import WeissMatchingEdgeCover
import WeissMatchingSelection
import WeissSmallSubcubicDegree
import WeissNoSubcubicNine

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private theorem half_connected_count_eq {n m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hM : G.edgeFinset.card = m+1) :
    connectedCount G.edgeFinset = 2^m := by
  have hGraph : graph G.edgeFinset = G := by
    rw [graph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeFinset he
  have hCount := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half, decide_eq_true_eq, hM, pow_succ, Nat.mul_comm (2^m)] at hCount
  omega

private theorem subcubic_unmatched_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hSub : ∀ v, G.degree v ≤ 3) (R : Finset (Fin n)) :
    (∏ v ∈ R, (2^G.degree v - 1 : ℕ)) ≤ 7^R.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun v _ => by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hSub v)
    norm_num at h
    omega)

private theorem subcubic_unmatched_with_degree_two_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hSub : ∀ v, G.degree v ≤ 3) (R : Finset (Fin n))
    {w : Fin n} (hw : w ∈ R) (hTwo : G.degree w = 2) :
    (∏ v ∈ R, (2^G.degree v - 1 : ℕ)) ≤ 3*7^(R.card-1) := by
  rw [← Finset.prod_erase_mul _ _ hw, hTwo]
  change (∏ v ∈ R.erase w, (2^G.degree v - 1 : ℕ)) * 3 ≤ 3*7^(R.card-1)
  rw [Nat.mul_comm _ 3]
  simpa only [Finset.card_erase_of_mem hw] using
    Nat.mul_le_mul_left 3 (subcubic_unmatched_bound G hSub (R.erase w))

theorem no_subcubic_half_order_seven (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hSub : ∀ v, G.degree v ≤ 3) : ¬ weissHalf G := by
  classical
  intro hHalf
  let low := Finset.univ.filter (fun v => G.degree v = 2)
  have profile := small_subcubic_half_degree_profile (by decide : 7 ≤ 7) G hHalf hSub
  change low.card ≤ 2 ∧ (∀ v, v ∉ low → G.degree v = 3) ∧
    2*G.edgeFinset.card = 3*7-low.card at profile
  obtain ⟨hLow, hCubic, hEdges⟩ := profile
  have hOne : low.card = 1 := by omega
  have hTen : G.edgeFinset.card = 10 := by omega
  obtain ⟨u, huSet⟩ := Finset.card_eq_one.mp hOne
  have hTwo : G.degree u = 2 :=
    (Finset.mem_filter.mp (show u ∈ low by simp [huSet])).2
  have hOther (v : Fin 7) (hv : v ≠ u) : G.degree v = 3 :=
    hCubic v (by simpa only [huSet, Finset.mem_singleton] using hv)
  obtain ⟨v, hvSet⟩ : (G.neighborFinset u).Nonempty :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hTwo]; decide)
  have hUV : G.Adj u v := (G.mem_neighborFinset u v).mp hvSet
  have huv := G.ne_of_adj hUV
  let p : Fin 7 × Fin 7 := (u,v)
  have hAdjP : ∀ t ∈ ({p} : Finset (Fin 7 × Fin 7)), G.Adj t.1 t.2 := by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact hUV
  have hDisjP : Set.PairwiseDisjoint (↑({p} : Finset (Fin 7 × Fin 7)) : Set (Fin 7 × Fin 7))
      (fun t => ({t.1,t.2} : Finset (Fin 7))) := by
    intro t ht w hw h
    exact (h ((Finset.mem_singleton.mp ht).trans (Finset.mem_singleton.mp hw).symm)).elim
  have hExtend : (∑ t ∈ ({p} : Finset (Fin 7 × Fin 7)),
      (G.degree t.1 + G.degree t.2 - 1)) < G.edgeFinset.card := by
    rw [Finset.sum_singleton, hTen]
    change G.degree u + G.degree v - 1 < 10
    rw [hTwo, hOther v huv.symm]
    decide
  obtain ⟨q, hq, hAdj, hDisj⟩ := extend_matching_of_card_bound G {p} hAdjP hDisjP hExtend
  have hp : p ∈ insert q ({p} : Finset (Fin 7 × Fin 7)) := by simp
  have hqMem : q ∈ insert q ({p} : Finset (Fin 7 × Fin 7)) := by simp
  have hqp : q ≠ p := fun h => hq (Finset.mem_singleton.mpr h)
  have hAvoid := hDisj hqMem hp hqp
  have hqFirst : q.1 ≠ u := fun h =>
    Finset.disjoint_left.mp hAvoid (Finset.mem_insert_self _ _)
      (h.symm ▸ (Finset.mem_insert_self u ({v} : Finset (Fin 7))))
  have hqSecond : q.2 ≠ u := fun h =>
    Finset.disjoint_left.mp hAvoid (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (h.symm ▸ (Finset.mem_insert_self u ({v} : Finset (Fin 7))))
  have hMatch := connected_count_sq_le_matching_product (by decide : 1 < 7) G (insert q {p}) hAdj hDisj
  have hRem := remaining_matching_card G (insert q {p}) hAdj hDisj
  rw [Finset.card_insert_of_notMem hq, Finset.card_singleton] at hRem
  have hFactor : (∏ t ∈ insert q ({p} : Finset (Fin 7 × Fin 7)),
      mergeCoverSquaredBound (G.degree t.1 - 1) (G.degree t.2 - 1)) = 43*17 := by
    rw [Finset.prod_insert hq, Finset.prod_singleton, hOther _ hqFirst, hOther _ hqSecond]
    change mergeCoverSquaredBound (3-1) (3-1) * mergeCoverSquaredBound
      (G.degree u - 1) (G.degree v - 1) = 43*17
    norm_num [mergeCoverSquaredBound, hTwo, hOther v huv.symm]
  rw [hFactor] at hMatch
  have hRest := subcubic_unmatched_bound G hSub
    (Finset.univ \ (insert q ({p} : Finset (Fin 7 × Fin 7))).biUnion (fun t => {t.1,t.2}))
  rw [hRem] at hRest
  have hTotal := hMatch.trans (Nat.mul_le_mul_left (43*17) hRest)
  have hExact := half_connected_count_eq G hHalf (show G.edgeFinset.card = 9+1 from hTen)
  norm_num [hExact] at hTotal

theorem no_subcubic_half_order_eight (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hSub : ∀ v, G.degree v ≤ 3) : ¬ weissHalf G := by
  classical
  intro hHalf
  let low := Finset.univ.filter (fun v => G.degree v = 2)
  have profile := small_subcubic_half_degree_profile (by decide : 7 ≤ 8) G hHalf hSub
  change low.card ≤ 2 ∧ (∀ v, v ∉ low → G.degree v = 3) ∧
    2*G.edgeFinset.card = 3*8-low.card at profile
  obtain ⟨hLow, hCubic, hEdges⟩ := profile
  have hCases : low.card = 0 ∨ low.card = 2 := by omega
  rcases hCases with hEmpty | hTwoCard
  · have hTwelve : G.edgeFinset.card = 12 := by omega
    have hCube (v : Fin 8) : G.degree v = 3 := by
      apply hCubic
      rw [Finset.card_eq_zero.mp hEmpty]
      simp
    obtain ⟨M, hCard, hAdj, hDisj⟩ := bounded_degree_matching_exists (k := 2) G hSub (by omega)
    have hR := remaining_matching_card G M hAdj hDisj
    have hBound := connected_count_sq_le_matching_product (by decide : 1 < 8) G M hAdj hDisj
    have hFactor : (∏ p ∈ M, mergeCoverSquaredBound (G.degree p.1-1) (G.degree p.2-1)) = 43^3 := by
      simp only [hCube]
      norm_num [mergeCoverSquaredBound, Finset.prod_const, hCard]
    have hRest := subcubic_unmatched_bound G hSub
      (Finset.univ \ M.biUnion (fun p => {p.1,p.2}))
    rw [hR, hCard] at hRest
    rw [hFactor] at hBound
    have hTotal := hBound.trans (Nat.mul_le_mul_left (43^3) hRest)
    have hExact := half_connected_count_eq G hHalf (show G.edgeFinset.card = 11+1 from hTwelve)
    norm_num [hExact] at hTotal
  · have hEleven : G.edgeFinset.card = 11 := by omega
    have hNonempty : low.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hNonempty
    have hTwo : G.degree u = 2 := (Finset.mem_filter.mp hu).2
    obtain ⟨v, hvSet⟩ : (G.neighborFinset u).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hTwo]; decide)
    have hUV : G.Adj u v := (G.mem_neighborFinset u v).mp hvSet
    have huv := G.ne_of_adj hUV
    let R := ((Finset.univ : Finset (Fin 8)).erase u).erase v
    have hvR : v ∈ (Finset.univ : Finset (Fin 8)).erase u := by simp [huv.symm]
    have hR : R.card = 6 := by
      unfold R
      rw [Finset.card_erase_of_mem hvR, Finset.card_erase_of_mem (Finset.mem_univ u)]
      decide
    have hBound := connected_count_sq_le_adjacent_degree_product (by decide : 1 < 8) G hUV
    change (connectedCount G.edgeFinset)^2 ≤ mergeCoverSquaredBound (G.degree u-1) (G.degree v-1) *
      ∏ w ∈ R, (2^G.degree w - 1) at hBound
    have hExact := half_connected_count_eq G hHalf (show G.edgeFinset.card = 10+1 from hEleven)
    by_cases hv : v ∈ low
    · have hvTwo := (Finset.mem_filter.mp hv).2
      have hRest := subcubic_unmatched_bound G hSub R
      rw [hR] at hRest
      have hFactor : mergeCoverSquaredBound (G.degree u-1) (G.degree v-1) = 7 := by
        norm_num [mergeCoverSquaredBound, hTwo, hvTwo]
      rw [hFactor] at hBound
      have hTotal := hBound.trans (Nat.mul_le_mul_left 7 hRest)
      norm_num [hExact] at hTotal
    · have hvThree := hCubic v hv
      obtain ⟨w, hw, hwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({u} : Finset (Fin 8)).card < low.card by simp [hTwoCard])
      have hwu : w ≠ u := by simpa only [Finset.mem_singleton] using hwNot
      have hwv : w ≠ v := fun eq => hv (eq ▸ hw)
      have hwR : w ∈ R := by simp [R, hwu, hwv]
      have hwTwo := (Finset.mem_filter.mp hw).2
      have hRest := subcubic_unmatched_with_degree_two_bound G hSub R hwR hwTwo
      rw [hR] at hRest
      have hFactor : mergeCoverSquaredBound (G.degree u-1) (G.degree v-1) = 17 := by
        norm_num [mergeCoverSquaredBound, hTwo, hvThree]
      rw [hFactor] at hBound
      have hTotal := hBound.trans (Nat.mul_le_mul_left 17 hRest)
      norm_num [hExact] at hTotal

theorem half_subcubic_order_le_six {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hHalf : weissHalf G) (hSub : ∀ v, G.degree v ≤ 3) : n ≤ 6 := by
  have hEight := half_subcubic_order_le_eight G hHalf hSub
  by_contra! hLarge
  have hCases : n = 7 ∨ n = 8 := by omega
  rcases hCases with rfl | rfl
  · exact no_subcubic_half_order_seven G hSub hHalf
  · exact no_subcubic_half_order_eight G hSub hHalf

#print axioms no_subcubic_half_order_seven
#print axioms no_subcubic_half_order_eight
#print axioms half_subcubic_order_le_six

end WeissExecutableCount
