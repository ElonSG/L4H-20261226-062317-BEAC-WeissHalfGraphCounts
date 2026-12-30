import WeissQuarticTwoDegreeThree
import WeissQuarticNearPerfect
import WeissQuarticThresholds
import WeissQuarticMatching
import WeissNoLeaf

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private theorem ratio_at_twelve_below_quarter {m : ℕ} (hm : 9 ≤ m) :
    (15/16 : ℚ)^12 * (14/15)^m < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^12 * (14/15)^9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
    _ < _ := by norm_num

private theorem ratio_at_twelve_below_quarter_with_degree_two {m : ℕ} (hm : 6 ≤ m) :
    (15/16 : ℚ)^12 * (14/15)^m * (4/5) < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^12 * (14/15)^6 * (4/5) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
          (by positivity)) (by positivity)
    _ < _ := by norm_num

theorem half_degree_four_order_twelve_is_regular (G : SimpleGraph (Fin 12))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hMax : ∀ v, G.degree v ≤ 4) :
    ∀ v, G.degree v = 4 := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  let deficit (v : Fin 12) := 4-G.degree v
  let D := ∑ v : Fin 12, deficit v
  have hMin (v : Fin 12) : 2 ≤ G.degree v :=
    half_degree_at_least_two (by decide : 2 < 12) G hHalf v
  have hNine (M : Finset (Fin 12 × Fin 12)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
      (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin 12 × Fin 12))
        (fun p => ({p.1,p.2} : Finset (Fin 12)))) (hSize : 9 ≤ M.card + low.card) : False :=
    (not_le_of_gt (ratio_at_twelve_below_quarter hSize))
      (quartic_half_matching_ratio_by_low_degree (by decide) G hHalf hMax M hAdj hDisj)
  have hBalance : 48 = 2*G.edgeFinset.card + D := by
    unfold D
    rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin 12, (4 : ℕ) := by simp
      _ = _ := Finset.sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hMax v)).symm)
  have hDeficit : D = ∑ v ∈ low, deficit v := by
    unfold low D
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.degree v < 4
    · simp [h]
    · have hEq : G.degree v = 4 := by have hUpper := hMax v; omega
      simp [deficit,hEq]
  have hSmallDeficit : D ≤ 2*low.card := by
    rw [hDeficit]
    calc
      _ ≤ ∑ _ ∈ low, (2 : ℕ) := Finset.sum_le_sum (fun v _ => by
        have hLower := hMin v
        dsimp only [deficit]
        omega)
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have hNoDegreeTwo (hNone : ∀ v, G.degree v ≠ 2) : D = low.card := by
    rw [hDeficit,Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro v hv
    have hLt := (Finset.mem_filter.mp hv).2
    have hLower := hMin v
    have hNotTwo := hNone v
    dsimp only [deficit]
    omega
  intro v
  by_contra hv
  have hvLow : v ∈ low :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hMax v) hv⟩
  have hLowPos : 0 < low.card := Finset.card_pos.mpr ⟨v,hvLow⟩
  by_cases hMany : 9 ≤ low.card
  · exact hNine ∅ (by simp) (by simp [Set.PairwiseDisjoint]) (by simpa using hMany)
  by_cases hSix : 6 ≤ low.card
  · have hBudget : 7*(8-low.card) < G.edgeFinset.card := by omega
    obtain ⟨M,hCard,hAdj,hDisj⟩ := quartic_matching_exists_of_edge_budget G hMax hBudget
    exact hNine M hAdj hDisj (by omega)
  by_cases hOne : low.card = 1
  · have hvTwo : G.degree v = 2 := by
      by_contra hvTwo
      have hOnly : low = {v} := Finset.card_eq_one.mp hOne |>.elim (fun u hu => by
        have huv : v = u := Finset.mem_singleton.mp (hu ▸ hvLow)
        simpa [huv] using hu)
      have h : D = 1 := by
        rw [hDeficit,hOnly,Finset.sum_singleton]
        have hLower := hMin v
        have hLt := (Finset.mem_filter.mp hvLow).2
        dsimp only [deficit]
        omega
      omega
    obtain ⟨F,hPerfect⟩ := degree_four_even_perfect_matching_of_deficit_bound G hMax
      (by change 12+2*D < 20; omega) (by decide) (weiss_half_connected hHalf)
    obtain ⟨M,hCard,hAdj,hDisj⟩ := matching_pairs_of_subgraph G F hPerfect.1
    rw [Subgraph.isSpanning_iff.mp hPerfect.2,Set.ncard_univ,Nat.card_fin] at hCard
    exact (not_le_of_gt (ratio_at_twelve_below_quarter_with_degree_two (by omega)))
      (quartic_half_matching_ratio_of_degree_two (by decide) G hHalf hMax M hAdj hDisj hvTwo)
  obtain ⟨F,hMatch,hVerts⟩ := degree_four_even_matching_misses_at_most_two G hMax
    (by change 12+2*D < 38; omega) (by decide) (weiss_half_connected hHalf)
  obtain ⟨M,hCard,hAdj,hDisj⟩ := matching_pairs_of_subgraph G F hMatch
  by_cases hFour : 4 ≤ low.card
  · exact hNine M hAdj hDisj (by omega)
  by_cases hSomeTwo : ∃ a, G.degree a = 2
  · obtain ⟨a,ha⟩ := hSomeTwo
    have hA : a ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hOther : (low.erase a).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hA]
      omega
    obtain ⟨b,hB⟩ := hOther
    obtain ⟨hNe,hB⟩ := Finset.mem_erase.mp hB
    have hb := (Finset.mem_filter.mp hB).2
    exact (not_le_of_gt (ratio_at_twelve_below_quarter_with_degree_two (by omega)))
      (quartic_half_matching_ratio_of_two_low_degrees (by decide) G hHalf hMax
        M hAdj hDisj hNe.symm ha hb)
  · push Not at hSomeTwo
    have hD := hNoDegreeTwo hSomeTwo
    have hCount : low.card = 2 := by omega
    have h34 (a : Fin 12) : G.degree a = 3 ∨ G.degree a = 4 := by
      have hLower := hMin a
      have hUpper := hMax a
      have hNotTwo := hSomeTwo a
      omega
    apply half_order_twelve_excludes_two_degree_three G hHalf h34
    rw [← hCount]
    congr 1
    ext a
    simp only [low,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases h34 a with h | h <;> simp [h]

#print axioms half_degree_four_order_twelve_is_regular

end WeissExecutableCount
