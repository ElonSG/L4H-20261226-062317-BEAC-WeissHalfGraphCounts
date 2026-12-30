import WeissQuarticScaling

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private def degreeFourRatio (d : ℕ) : ℚ :=
  ((16 - 2^(4-d) : ℕ) : ℚ) / 16

private theorem quartic_matching_ratio {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    (1/4 : ℚ) ≤ (14/15)^M.card * ∏ v : Fin n, degreeFourRatio (G.degree v) := by
  have hNat := half_quartic_scaled_matching_bound hn G hHalf hMax M hAdj hDisj
  have hCast : (15:ℚ)^M.card * 16^n ≤
      4 * 14^M.card * ((∏ v : Fin n, (16 - 2^(4-G.degree v)) : ℕ) : ℚ) := by
    exact_mod_cast hNat
  simp only [degreeFourRatio, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_pow, ← Nat.cast_prod]
  rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
  simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using hCast

private theorem degree_four_ratio_nonnegative (d : ℕ) : 0 ≤ degreeFourRatio d := by
  unfold degreeFourRatio
  positivity

private theorem degree_four_ratio_low (d : ℕ) (hd : d ≤ 4) :
    degreeFourRatio d ≤ (15/16 : ℚ) * (if d < 4 then 14/15 else 1) := by
  interval_cases d <;> norm_num [degreeFourRatio]

private theorem degree_four_ratio_upper (d : ℕ) (hd : d ≤ 4) :
    degreeFourRatio d ≤ (15/16 : ℚ) := by
  interval_cases d <;> norm_num [degreeFourRatio]

theorem quartic_half_matching_ratio_by_low_degree {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    let low := Finset.univ.filter (fun v => G.degree v < 4)
    (1/4 : ℚ) ≤ (15/16)^n * (14/15)^(M.card + low.card) := by
  let low := Finset.univ.filter (fun v => G.degree v < 4)
  have hProd : (∏ v : Fin n, degreeFourRatio (G.degree v)) ≤
      (15/16 : ℚ)^n * (14/15)^low.card := by
    calc
      _ ≤ ∏ v : Fin n, (15/16 : ℚ) * (if G.degree v < 4 then 14/15 else 1) :=
        Finset.prod_le_prod₀ (fun v _ => degree_four_ratio_nonnegative _) (fun v _ =>
          degree_four_ratio_low _ (hMax v))
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        rw [Finset.prod_ite,Finset.prod_const]
        simp [low]
  calc
    _ ≤ (14/15)^M.card * ∏ v : Fin n, degreeFourRatio (G.degree v) :=
      quartic_matching_ratio hn G hHalf hMax M hAdj hDisj
    _ ≤ (14/15)^M.card * ((15/16)^n * (14/15)^low.card) :=
      mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem quartic_half_matching_ratio_of_degree_two {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) {u : Fin n} (hTwo : G.degree u = 2) :
    (1/4 : ℚ) ≤ (15/16)^n * (14/15)^M.card * (4/5) := by
  have hProd : (∏ v : Fin n, degreeFourRatio (G.degree v)) ≤
      (15/16 : ℚ)^n * (4/5) := by
    calc
      _ ≤ ∏ v : Fin n, (15/16 : ℚ) * (if v = u then 4/5 else 1) := by
        apply Finset.prod_le_prod₀ (fun v _ => degree_four_ratio_nonnegative _)
        intro v hv
        by_cases h : v = u
        · subst v
          norm_num [hTwo,degreeFourRatio]
        · simpa [h] using degree_four_ratio_upper _ (hMax v)
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        simp
  calc
    _ ≤ (14/15)^M.card * ∏ v : Fin n, degreeFourRatio (G.degree v) :=
      quartic_matching_ratio hn G hHalf hMax M hAdj hDisj
    _ ≤ (14/15)^M.card * ((15/16)^n * (4/5)) :=
      mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = _ := by ring

theorem quartic_ratio_below_half_squared_of_seven {n k : ℕ}
    (hn : 14 ≤ n) (hk : 7 ≤ k) : (15/16 : ℚ)^n * (14/15)^k < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^14 * (14/15)^7 := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ < _ := by norm_num

theorem quartic_ratio_below_half_squared_of_four_with_degree_two {n m : ℕ}
    (hn : 14 ≤ n) (hm : 4 ≤ m) : (15/16 : ℚ)^n * (14/15)^m * (4/5) < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^14 * (14/15)^4 * (4/5) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ < _ := by norm_num

theorem quartic_ratio_below_half_squared_of_five_at_large_order {n m : ℕ}
    (hn : 17 ≤ n) (hm : 5 ≤ m) : (15/16 : ℚ)^n * (14/15)^m < 1/4 := by
  calc
    _ ≤ (15/16 : ℚ)^17 * (14/15)^5 := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ < _ := by norm_num

#print axioms quartic_half_matching_ratio_by_low_degree
#print axioms quartic_half_matching_ratio_of_degree_two
#print axioms quartic_ratio_below_half_squared_of_seven
#print axioms quartic_ratio_below_half_squared_of_four_with_degree_two
#print axioms quartic_ratio_below_half_squared_of_five_at_large_order

theorem quartic_half_matching_ratio_of_two_low_degrees {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) {a b : Fin n}
    (hab : a ≠ b) (ha : G.degree a = 2) (hb : G.degree b < 4) :
    (1/4 : ℚ) ≤ (15/16)^n * (14/15)^(M.card+1) * (4/5) := by
  have hProd : (∏ v : Fin n, degreeFourRatio (G.degree v)) ≤
      (15/16 : ℚ)^n * (4/5) * (14/15) := by
    calc
      _ ≤ ∏ v : Fin n, (15/16 : ℚ) *
          (if v = a then 4/5 else 1) * (if v = b then 14/15 else 1) := by
        apply Finset.prod_le_prod₀ (fun v _ => degree_four_ratio_nonnegative _)
        intro v _
        by_cases hA : v = a
        · subst v
          norm_num [ha,hab,degreeFourRatio]
        · by_cases hB : v = b
          · subst v
            simpa [hab.symm,hb] using degree_four_ratio_low _ (hMax b)
          · simpa [hA,hB] using degree_four_ratio_upper _ (hMax v)
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
          Finset.card_univ,Fintype.card_fin]
        simp
  calc
    _ ≤ (14/15)^M.card * ∏ v : Fin n, degreeFourRatio (G.degree v) :=
      quartic_matching_ratio hn G hHalf hMax M hAdj hDisj
    _ ≤ (14/15)^M.card * ((15/16)^n * (4/5) * (14/15)) :=
      mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = _ := by rw [pow_add]; ring

#print axioms quartic_half_matching_ratio_of_two_low_degrees

end WeissExecutableCount
