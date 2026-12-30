import WeissQuarticThresholds
import WeissQuarticNearPerfect
import WeissQuarticMatching
import WeissNearMatchingCoversVertex

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private theorem degree_profile_quartic_count {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hMin : ∀ v, 2 ≤ G.degree v) (hMax : ∀ v, G.degree v ≤ 4) :
    let low := Finset.univ.filter (fun v => G.degree v < 4)
    let two := Finset.univ.filter (fun v => G.degree v = 2)
    let three := Finset.univ.filter (fun v => G.degree v = 3)
    low.card = two.card+three.card ∧
      (∑ v : Fin n, (4-G.degree v)) = 2*two.card+three.card := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  let two := Finset.univ.filter (fun v => G.degree v = 2)
  let three := Finset.univ.filter (fun v => G.degree v = 3)
  have hLow : low = two ∪ three := by
    ext v
    simp only [low,two,three,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have := hMin v
    omega
  have hApart : Disjoint two three := Finset.disjoint_left.mpr (fun _ h₂ h₃ => by
    have hA := (Finset.mem_filter.mp h₂).2
    have hB := (Finset.mem_filter.mp h₃).2
    omega)
  change low.card = two.card+three.card ∧
    (∑ v : Fin n, (4-G.degree v)) = 2*two.card+three.card
  refine ⟨by rw [hLow,Finset.card_union_of_disjoint hApart],?_⟩
  calc
    _ = ∑ v : Fin n, ((if G.degree v = 2 then 2 else 0)+(if G.degree v = 3 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      have h₁ := hMin v
      have h₂ := hMax v
      generalize G.degree v = d at *
      interval_cases d <;> decide
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,
        Finset.sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
      change two.card * 2 + three.card * 1 = 2*two.card+three.card
      simp [Nat.mul_comm]

private theorem profile_ratio_eleven (m t u a b : ℕ)
    (hCases : (4 ≤ m ∧ 6 ≤ t+u) ∨
      (4 ≤ m ∧ 5 ≤ t+u ∧ 1 ≤ t) ∨
      (4 ≤ m ∧ 2 ≤ t) ∨
      (5 ≤ m ∧ 1 ≤ t ∧ 2 ≤ u) ∨
      (5 ≤ m ∧ 1 ≤ t ∧ 1 ≤ a) ∨
      (5 ≤ m ∧ 4 ≤ u ∧ 3 ≤ b)) :
    (15/16 : ℚ)^11*(14/15)^(m+u)*(4/5)^t*(6/7)^a*(24/25)^b < 1/4 := by
  have hMono (i j k l i' j' k' l' : ℕ) (hi : i' ≤ i) (hj : j' ≤ j)
      (hk : k' ≤ k) (hl : l' ≤ l) :
      (15/16 : ℚ)^11*(14/15)^i*(4/5)^j*(6/7)^k*(24/25)^l ≤
      (15/16 : ℚ)^11*(14/15)^i'*(4/5)^j'*(6/7)^k'*(24/25)^l' := by
    apply mul_le_mul _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (by positivity) (by positivity)
    apply mul_le_mul _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity) (by positivity)
    apply mul_le_mul _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi) (by positivity)
  have hRefactor :
      (15/16 : ℚ)^11*(14/15)^(m+u)*(4/5)^t*(6/7)^a*(24/25)^b =
        (15/16 : ℚ)^11*(14/15)^(m+u+t)*(4/5)^0*(6/7)^(t+a)*(24/25)^b := by
    rw [show (4/5 : ℚ) = (14/15)*(6/7) by norm_num,mul_pow,
      pow_add (14/15 : ℚ) (m+u) t,pow_add (6/7 : ℚ) t a,pow_zero]
    ring
  rcases hCases with h | h | h | h | h | h
  · rw [hRefactor]
    exact (hMono _ _ _ _ 10 0 0 0 (by omega) (by omega) (by omega) (by omega)).trans_lt (by norm_num)
  · rw [hRefactor]
    exact (hMono _ _ _ _ 9 0 1 0 (by omega) (by omega) (by omega) (by omega)).trans_lt (by norm_num)
  · exact (hMono _ _ _ _ 4 2 0 0 (by omega) (by omega) (by omega) (by omega)).trans_lt (by norm_num)
  · exact (hMono _ _ _ _ 7 1 0 0 (by omega) (by omega) (by omega) (by omega)).trans_lt (by norm_num)
  · exact (hMono _ _ _ _ 5 1 1 0 (by omega) (by omega) (by omega) (by omega)).trans_lt (by norm_num)
  · exact (hMono _ _ _ _ 9 0 0 3 (by omega) (by omega) (by omega) (by omega)).trans_lt (by norm_num)

theorem half_eleven_degree_four_profile (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hMax : ∀ v, G.degree v ≤ 4) :
      (∀ v, G.degree v = 4) ∨
        ((∀ v, G.degree v = 3 ∨ G.degree v = 4) ∧
          (Finset.univ.filter fun v => G.degree v = 3).card = 2) := by
  classical
  by_cases hReg : ∀ v, G.degree v = 4
  · exact .inl hReg
  right
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  let two := Finset.univ.filter (fun v => G.degree v = 2)
  let three := Finset.univ.filter (fun v => G.degree v = 3)
  let D := ∑ v : Fin 11, (4-G.degree v)
  have hMin (v : Fin 11) : 2 ≤ G.degree v := half_degree_at_least_two (by decide) G hHalf v
  obtain ⟨hLow,hDef⟩ := degree_profile_quartic_count G hMin hMax
  change low.card = two.card+three.card at hLow
  change D = 2*two.card+three.card at hDef
  have hBal : 44 = 2*G.edgeFinset.card+D := by
    unfold D
    rw [← G.sum_degrees_eq_twice_card_edges,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin 11, (4 : ℕ) := by simp
      _ = _ := Finset.sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hMax v)).symm)
  have hPos : 0 < low.card := by
    push Not at hReg
    obtain ⟨v,hv⟩ := hReg
    exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hMax v) hv⟩⟩
  have hLarge (M : Finset (Fin 11 × Fin 11)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin 11 × Fin 11))
        (fun p => ({p.1,p.2} : Finset (Fin 11)))) (h : 10 ≤ M.card+low.card) : False := by
    have hh := quartic_half_matching_ratio_by_low_degree (by decide) G hHalf hMax M hAdj hDisj
    change (1/4 : ℚ) ≤ (15/16)^11*(14/15)^(M.card+low.card) at hh
    have hUpper : (15/16 : ℚ)^11*(14/15)^(M.card+low.card) ≤ (15/16)^11*(14/15)^10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)
    norm_num at hUpper hh
    linarith
  have hSix : low.card ≤ 6 := by
    by_contra! h
    by_cases hTen : 10 ≤ low.card
    · exact hLarge ∅ (by simp) (by simp [Set.PairwiseDisjoint]) (by simpa using hTen)
    · have hBudget : 7*(9-low.card) < G.edgeFinset.card := by omega
      obtain ⟨M,hCard,hAdj,hDisj⟩ := quartic_matching_exists_of_edge_budget G hMax hBudget
      exact hLarge M hAdj hDisj (by omega)
  have hTest (M : Finset (Fin 11 × Fin 11)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin 11 × Fin 11))
        (fun p => ({p.1,p.2} : Finset (Fin 11))))
      (hCases : (4 ≤ M.card ∧ 6 ≤ two.card+three.card) ∨
        (4 ≤ M.card ∧ 5 ≤ two.card+three.card ∧ 1 ≤ two.card) ∨
        (4 ≤ M.card ∧ 2 ≤ two.card) ∨
        (5 ≤ M.card ∧ 1 ≤ two.card ∧ 2 ≤ three.card) ∨
        (5 ≤ M.card ∧ 1 ≤ two.card ∧ 1 ≤ (matchingUsedVertices M ∩ two).card) ∨
        (5 ≤ M.card ∧ 4 ≤ three.card ∧ 3 ≤ (matchingUsedVertices M ∩ three).card)) : False := by
    have hBound := profile_ratio_eleven _ _ _ _ _ hCases
    exact (not_le_of_gt hBound) (quartic_half_matching_ratio_by_matched_profiles (by decide)
      G hHalf hMax M hAdj hDisj)
  obtain ⟨F,hMatch,hVerts⟩ := degree_four_odd_matching_misses_at_most_three G hMax
    (by change 11+2*D < 47; omega) (by decide) (weiss_half_connected hHalf)
  obtain ⟨M,hM,hAdj,hDisj⟩ := matching_pairs_of_subgraph G F hMatch
  have hSmaller : low.card ≤ 4 ∧ two.card ≤ 1 := by
    constructor
    · by_contra! h
      by_cases hF : 6 ≤ low.card
      · exact hTest M hAdj hDisj (.inl ⟨by omega,by omega⟩)
      · have hTwo : 1 ≤ two.card := by omega
        exact hTest M hAdj hDisj (.inr (.inl ⟨by omega,by omega,hTwo⟩))
    · by_contra! h
      exact hTest M hAdj hDisj (.inr (.inr (.inl ⟨by omega,h⟩)))
  obtain ⟨F',hMatch',hVerts'⟩ := degree_four_connected_odd_near_perfect_matching G hMax
    (by change 11+2*D < 27; omega) (by decide) (weiss_half_connected hHalf)
  obtain ⟨M',hM',hAdj',hDisj'⟩ := matching_pairs_of_subgraph G F' hMatch'
  have hSizeM : M'.card = 5 := by omega
  have hNoTwo : two.card = 0 := by
    by_contra! h
    by_cases hThree : 2 ≤ three.card
    · exact hTest M' hAdj' hDisj' (.inr (.inr (.inr (.inl ⟨by omega,by omega,hThree⟩))))
    have hTwoPos : 0 < two.card := by omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hTwoPos
    have hU : G.degree u = 2 := (Finset.mem_filter.mp hu).2
    have hNeighbor : 0 < (G.neighborFinset u).card := by rw [G.card_neighborFinset_eq_degree,hU]; decide
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hNeighbor
    obtain ⟨N,hN,hCover,hAdjN,hDisjN⟩ := near_matching_can_cover_vertex G u v
      ((G.mem_neighborFinset u v).mp hv) M' (by omega) hAdj' hDisj'
    have hMatched : 1 ≤ (matchingUsedVertices N ∩ two).card :=
      Finset.card_pos.mpr ⟨u,Finset.mem_inter.mpr ⟨hCover,hu⟩⟩
    exact hTest N hAdjN hDisjN (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,hMatched⟩)))))
  have hThreeOnly : three.card = 2 := by
    by_contra! h
    have hFour : three.card = 4 := by omega
    have hUsed := matching_used_vertices_card G M' hAdj' hDisj'
    have hUnion := Finset.card_le_univ (matchingUsedVertices M' ∪ three)
    rw [Fintype.card_fin] at hUnion
    have hInter := Finset.card_union_add_card_inter (matchingUsedVertices M') three
    have hMatched : 3 ≤ (matchingUsedVertices M' ∩ three).card := by omega
    exact hTest M' hAdj' hDisj' (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,hMatched⟩)))))
  refine ⟨fun v => ?_,hThreeOnly⟩
  have hNo : G.degree v ≠ 2 := by
    intro h
    have hMem : v ∈ two := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have := Finset.card_pos.mpr ⟨v,hMem⟩
    omega
  have hMin' := hMin v
  have hMax' := hMax v
  omega

#print axioms half_eleven_degree_four_profile

end WeissExecutableCount
