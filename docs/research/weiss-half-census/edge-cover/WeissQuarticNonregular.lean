import WeissQuarticThresholds
import WeissQuarticMatching
import WeissNoLeaf

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem half_quartic_at_least_fourteen_is_regular {n : ℕ} (hn : 14 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) : ∀ v, G.degree v = 4 := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  let deficit (v : Fin n) := 4 - G.degree v
  have hMin (v : Fin n) : 2 ≤ G.degree v :=
    half_degree_at_least_two (by omega) G hHalf v
  have hSeven (M : Finset (Fin n × Fin n)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n)))) (hSize : 7 ≤ M.card + low.card) : False :=
    (not_le_of_gt (quartic_ratio_below_half_squared_of_seven hn hSize))
      (quartic_half_matching_ratio_by_low_degree (by omega) G hHalf hMax M hAdj hDisj)
  have hFour (M : Finset (Fin n × Fin n)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n)))) (hSize : 4 ≤ M.card)
      {v : Fin n} (hTwo : G.degree v = 2) : False :=
    (not_le_of_gt (quartic_ratio_below_half_squared_of_four_with_degree_two hn hSize))
      (quartic_half_matching_ratio_of_degree_two (by omega) G hHalf hMax M hAdj hDisj hTwo)
  have hBalance : 4*n = 2*G.edgeFinset.card + ∑ v : Fin n, deficit v := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, (4 : ℕ) := by simp [Nat.mul_comm]
      _ = _ := Finset.sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hMax v)).symm)
  have hDeficit : (∑ v : Fin n, deficit v) = ∑ v ∈ low, deficit v := by
    unfold low
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : G.degree v < 4
    · simp [h]
    · have hEq : G.degree v = 4 := by have hh := hMax v; omega
      simp [deficit,hEq]
  have hBound : 2*n ≤ G.edgeFinset.card + low.card := by
    have hSmall : (∑ v ∈ low, deficit v) ≤ 2*low.card := by
      calc
        _ ≤ ∑ _ ∈ low, (2 : ℕ) := Finset.sum_le_sum (fun v _ => by
          have h := hMin v
          dsimp only [deficit]
          omega)
        _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    omega
  intro u
  by_contra hNot
  have huLow : u ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hMax u) hNot⟩
  have hLowPos : 0 < low.card := Finset.card_pos.mpr ⟨u,huLow⟩
  by_cases hMany : 7 ≤ low.card
  · exact hSeven ∅ (by simp) (by simp [Set.PairwiseDisjoint]) (by simpa using hMany)
  by_cases hThree : 3 ≤ low.card
  · have hBudget : 7*(6-low.card) < G.edgeFinset.card := by omega
    obtain ⟨M,hCard,hAdj,hDisj⟩ := quartic_matching_exists_of_edge_budget G hMax hBudget
    exact hSeven M hAdj hDisj (by omega)
  by_cases hTwo : ∃ v, G.degree v = 2
  · obtain ⟨v,hv⟩ := hTwo
    have hBudget : 7*3 < G.edgeFinset.card := by omega
    obtain ⟨M,hCard,hAdj,hDisj⟩ := quartic_matching_exists_of_edge_budget G hMax hBudget
    exact hFour M hAdj hDisj (by omega) hv
  have hDegree (v) (hv : v ∈ low) : G.degree v = 3 := by
    have hLess := (Finset.mem_filter.mp hv).2
    have hNotTwo : G.degree v ≠ 2 := fun h => hTwo ⟨v,h⟩
    have hLower := hMin v
    omega
  have hExact : (∑ v : Fin n, deficit v) = low.card := by
    rw [hDeficit]
    calc
      _ = ∑ _ ∈ low, (1 : ℕ) := Finset.sum_congr rfl (fun v hv => by simp [deficit,hDegree v hv])
      _ = _ := by simp
  have hLowTwo : low.card = 2 := by omega
  obtain ⟨x,y,hxy,hxySet⟩ := Finset.card_eq_two.mp hLowTwo
  have hx := hDegree x (by simp [hxySet])
  have hy := hDegree y (by simp [hxySet])
  obtain ⟨M,hCard,hAdj,hDisj⟩ :=
    quartic_five_matching_with_two_degree_three G hMax hxy hx hy (by omega)
  exact hSeven M hAdj hDisj (by omega)

#print axioms half_quartic_at_least_fourteen_is_regular

end WeissExecutableCount
