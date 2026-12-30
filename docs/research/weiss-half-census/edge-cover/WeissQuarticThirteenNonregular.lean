import WeissQuarticNearPerfect
import WeissQuarticThresholds
import WeissQuarticMatching
import WeissSubgraphMatchingPairs
import WeissNoLeaf

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private theorem ratio_at_thirteen_of_eight {m : ℕ} (hm : 8 ≤ m) :
    (15/16 : ℚ)^13 * (14/15)^m < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^13 * (14/15)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
    _ < _ := by norm_num

private theorem ratio_at_thirteen_of_six_with_degree_two {m : ℕ} (hm : 6 ≤ m) :
    (15/16 : ℚ)^13 * (14/15)^m * (4/5) < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^13 * (14/15)^6 * (4/5) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
    _ < _ := by norm_num

theorem half_degree_four_order_thirteen_is_regular (G : SimpleGraph (Fin 13))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hMax : ∀ v, G.degree v ≤ 4) :
    ∀ v, G.degree v = 4 := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  let deficit (v : Fin 13) := 4-G.degree v
  let D := ∑ v : Fin 13, deficit v
  have hMin (v : Fin 13) : 2 ≤ G.degree v :=
    half_degree_at_least_two (by decide : 2 < 13) G hHalf v
  have hEight (M : Finset (Fin 13 × Fin 13)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin 13 × Fin 13))
        (fun p => ({p.1,p.2} : Finset (Fin 13)))) (hSize : 8 ≤ M.card + low.card) : False :=
    (not_le_of_gt (ratio_at_thirteen_of_eight hSize))
      (quartic_half_matching_ratio_by_low_degree (by decide) G hHalf hMax M hAdj hDisj)
  have hSix (M : Finset (Fin 13 × Fin 13)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin 13 × Fin 13))
        (fun p => ({p.1,p.2} : Finset (Fin 13)))) (hSize : 6 ≤ M.card)
      {v : Fin 13} (hTwo : G.degree v = 2) : False :=
    (not_le_of_gt (ratio_at_thirteen_of_six_with_degree_two hSize))
      (quartic_half_matching_ratio_of_degree_two (by decide) G hHalf hMax M hAdj hDisj hTwo)
  have hBalance : 52 = 2*G.edgeFinset.card + D := by
    unfold D
    rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin 13, (4 : ℕ) := by simp
      _ = _ := Finset.sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hMax v)).symm)
  have hDeficit : D = ∑ v ∈ low, deficit v := by
    unfold low D
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : G.degree v < 4
    · simp [h]
    · have hEq : G.degree v = 4 := by have hh := hMax v; omega
      simp [deficit,hEq]
  have hSmallDeficit : D ≤ 2*low.card := by
    rw [hDeficit]
    calc
      _ ≤ ∑ _ ∈ low, (2 : ℕ) := Finset.sum_le_sum (fun v _ => by
        have h := hMin v
        dsimp only [deficit]
        omega)
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  intro u
  by_contra hNot
  have huLow : u ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hMax u) hNot⟩
  have hLowPos : 0 < low.card := Finset.card_pos.mpr ⟨u,huLow⟩
  by_cases hEightLow : 8 ≤ low.card
  · exact hEight ∅ (by simp) (by simp [Set.PairwiseDisjoint]) (by simpa using hEightLow)
  by_cases hFourLow : 4 ≤ low.card
  · have hBudget : 7*(7-low.card) < G.edgeFinset.card := by omega
    obtain ⟨M,hCard,hAdj,hDisj⟩ := quartic_matching_exists_of_edge_budget G hMax hBudget
    exact hEight M hAdj hDisj (by omega)
  have hSmall : 13 + 2 * (∑ v : Fin 13, (4-G.degree v)) < 27 := by
    change 13 + 2*D < 27
    omega
  obtain ⟨H,hMatch,hVerts⟩ := degree_four_connected_odd_near_perfect_matching
    G hMax hSmall (by decide : Odd 13) (weiss_half_connected hHalf)
  obtain ⟨M,hCard,hAdj,hDisj⟩ := matching_pairs_of_subgraph G H hMatch
  by_cases hTwoLow : 2 ≤ low.card
  · exact hEight M hAdj hDisj (by omega)
  have hTwo : ∃ v, G.degree v = 2 := by
    by_contra! hNo
    have hDegree (v) (hv : v ∈ low) : G.degree v = 3 := by
      have hLt := (Finset.mem_filter.mp hv).2
      have hMin' := hMin v
      have hNe := hNo v
      omega
    have hD : D = low.card := by
      rw [hDeficit]
      calc
        _ = ∑ _ ∈ low, (1 : ℕ) := Finset.sum_congr rfl
          (fun v hv => by simp [deficit,hDegree v hv])
        _ = _ := by simp
    omega
  obtain ⟨v,hv⟩ := hTwo
  exact hSix M hAdj hDisj (by omega) hv

#print axioms half_degree_four_order_thirteen_is_regular

end WeissExecutableCount
