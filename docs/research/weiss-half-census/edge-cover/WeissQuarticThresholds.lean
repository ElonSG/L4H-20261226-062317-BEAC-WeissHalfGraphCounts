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

theorem quartic_half_matching_ratio_by_degree_counts {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    let two := Finset.univ.filter (fun v => G.degree v = 2)
    let three := Finset.univ.filter (fun v => G.degree v = 3)
    (1/4 : ℚ) ≤ (15/16)^n * (14/15)^(M.card+three.card) * (4/5)^two.card := by
  let two := Finset.univ.filter (fun v => G.degree v = 2)
  let three := Finset.univ.filter (fun v => G.degree v = 3)
  have hLocal (v : Fin n) : degreeFourRatio (G.degree v) =
      (15/16 : ℚ) * (if G.degree v = 3 then 14/15 else 1) *
        (if G.degree v = 2 then 4/5 else 1) := by
    have hMin := half_degree_at_least_two hn G hHalf v
    have hD := hMax v
    generalize G.degree v = d at *
    interval_cases d <;> norm_num [degreeFourRatio]
  have hProd : (∏ v : Fin n, degreeFourRatio (G.degree v)) =
      (15/16 : ℚ)^n * (14/15)^three.card * (4/5)^two.card := by
    simp_rw [hLocal]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    rw [Finset.prod_ite,Finset.prod_ite]
    simp [two,three,Finset.prod_const,div_pow]
  have h := quartic_matching_ratio hn G hHalf hMax M hAdj hDisj
  rw [hProd] at h
  calc
    _ ≤ (14/15 : ℚ)^M.card * ((15/16)^n * (14/15)^three.card * (4/5)^two.card) := h
    _ = _ := by rw [pow_add]; ring

#print axioms quartic_half_matching_ratio_by_degree_counts

theorem quartic_half_matching_ratio_by_matched_profiles {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    let two := Finset.univ.filter (fun v => G.degree v = 2)
    let three := Finset.univ.filter (fun v => G.degree v = 3)
    let used := M.biUnion fun p => ({p.1,p.2} : Finset (Fin n))
    (1/4 : ℚ) ≤ (15/16)^n * (14/15)^(M.card+three.card) * (4/5)^two.card *
      (6/7)^(used ∩ two).card * (24/25)^(used ∩ three).card := by
  classical
  let two := Finset.univ.filter (fun v => G.degree v = 2)
  let three := Finset.univ.filter (fun v => G.degree v = 3)
  let used := M.biUnion fun p => ({p.1,p.2} : Finset (Fin n))
  let R := (Finset.univ : Finset (Fin n)) \ used
  let adjFactor (v : Fin n) : ℚ := (if G.degree v = 2 then 6/7 else 1) *
    (if G.degree v = 3 then 24/25 else 1)
  let single (v : Fin n) : ℚ := ((2^G.degree v-1 : ℕ) : ℚ)/2^G.degree v
  let pair (p : Fin n × Fin n) : ℚ :=
    ((mergeCoverSquaredBound (G.degree p.1-1) (G.degree p.2-1)-1 : ℕ) : ℚ) /
      (2^G.degree p.1 * 2^G.degree p.2)
  have hLocal (p : Fin n × Fin n) :
      pair p ≤ (14/15)*single p.1*single p.2*adjFactor p.1*adjFactor p.2 := by
    have ha := half_degree_at_least_two hn G hHalf p.1
    have hb := half_degree_at_least_two hn G hHalf p.2
    have hA := hMax p.1
    have hB := hMax p.2
    dsimp only [pair,single,adjFactor]
    generalize G.degree p.1 = a at *
    generalize G.degree p.2 = b at *
    interval_cases a <;> interval_cases b <;> norm_num [mergeCoverSquaredBound]
  have hPairNonneg (p : Fin n × Fin n) : 0 ≤ pair p := by unfold pair; positivity
  have hPair (f : Fin n → ℚ) :
      (∏ p ∈ M, f p.1 * f p.2) = ∏ v ∈ used, f v := by
    unfold used
    rw [Finset.prod_biUnion hDisj]
    exact Finset.prod_congr rfl (fun p hp => (Finset.prod_pair (G.ne_of_adj (hAdj p hp))).symm)
  have hUsed : Disjoint used R := Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁)
  have hAll : used ∪ R = Finset.univ := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hUpper : (∏ p ∈ M, pair p) * (∏ v ∈ R, single v) ≤
      (14/15)^M.card * (∏ v : Fin n, single v) * ∏ v ∈ used, adjFactor v := by
    calc
      _ ≤ (∏ p ∈ M, (14/15)*single p.1*single p.2*adjFactor p.1*adjFactor p.2) *
          ∏ v ∈ R, single v :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun p _ => hPairNonneg p)
          (fun p _ => hLocal p)) (by unfold single; positivity)
      _ = (∏ p ∈ M, (14/15)*(single p.1*single p.2)*(adjFactor p.1*adjFactor p.2)) *
          ∏ v ∈ R, single v := by
        congr 1
        exact Finset.prod_congr rfl (fun p _ => by ring)
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,hPair single,
          hPair adjFactor,← hAll,Finset.prod_union hUsed]
        ring
  have hNormSingle : (∏ v : Fin n, single v) =
      (15/16 : ℚ)^n * (14/15)^three.card * (4/5)^two.card := by
    have hD (v : Fin n) : single v = (15/16 : ℚ) * (if G.degree v = 3 then 14/15 else 1) *
        (if G.degree v = 2 then 4/5 else 1) := by
      have hMin := half_degree_at_least_two hn G hHalf v
      have hD := hMax v
      unfold single
      generalize G.degree v = d at *
      interval_cases d <;> norm_num
    simp_rw [hD]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,Finset.prod_ite,Finset.prod_ite]
    simp [two,three,Finset.prod_const,div_pow]
  have hNormAdj : (∏ v ∈ used, adjFactor v) =
      (6/7 : ℚ)^(used ∩ two).card * (24/25)^(used ∩ three).card := by
    unfold adjFactor
    rw [Finset.prod_mul_distrib,Finset.prod_ite,Finset.prod_ite]
    have h₂ : used.filter (fun v => G.degree v = 2) = used ∩ two := by ext v; simp [two]
    have h₃ : used.filter (fun v => G.degree v = 3) = used ∩ three := by ext v; simp [three]
    simp only [h₂,h₃,Finset.prod_const,one_pow,mul_one]
  have hScore : (1/4 : ℚ) ≤ (∏ p ∈ M, pair p) * (∏ v ∈ R, single v) := by
    let C := connectedCount G.edgeFinset
    let P (p : Fin n × Fin n) := mergeCoverSquaredBound (G.degree p.1-1) (G.degree p.2-1)-1
    let X := (∏ p ∈ M, P p) * ∏ v ∈ R, (2^G.degree v-1)
    let D := ∑ v : Fin n, G.degree v
    have hGraph : graph G.edgeFinset = G := by
      rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
    have hHalf' := (half_iff G.edgeFinset (fun _ he => G.not_isDiag_of_mem_edgeFinset he)).mpr
      (hGraph.symm ▸ hHalf)
    rw [half,decide_eq_true_eq] at hHalf'
    change 2*C = 2^G.edgeFinset.card at hHalf'
    have hScale : 2^D = 4*C^2 := by
      unfold D
      rw [G.sum_degrees_eq_twice_card_edges,Nat.mul_comm 2 G.edgeFinset.card,pow_mul,← hHalf']
      ring
    have hSup : C^2 ≤ X := connected_count_sq_le_matching_boundary_product hn G M hAdj hDisj
    have hCast : (C : ℚ)^2 ≤ (X : ℚ) := by exact_mod_cast hSup
    have hNorm : (∏ p ∈ M, pair p)*(∏ v ∈ R, single v) = (X : ℚ)/(2:ℚ)^D := by
      unfold pair single X
      rw [Finset.prod_div_distrib,Finset.prod_div_distrib,div_mul_div_comm]
      push_cast
      rw [hPair (fun v => (2:ℚ)^G.degree v),← Finset.prod_union hUsed,hAll,Finset.prod_pow_eq_pow_sum]
    rw [hNorm,le_div_iff₀ (by positivity)]
    have hScaleQ : (2 : ℚ)^D = 4*(C : ℚ)^2 := by exact_mod_cast hScale
    rw [hScaleQ]
    nlinarith
  have h := hScore.trans hUpper
  rw [hNormSingle,hNormAdj] at h
  calc
    _ ≤ (14/15 : ℚ)^M.card * ((15/16)^n * (14/15)^three.card * (4/5)^two.card) *
        ((6/7)^(used ∩ two).card * (24/25)^(used ∩ three).card) := h
    _ = _ := by rw [pow_add]; ring

#print axioms quartic_half_matching_ratio_by_matched_profiles

end WeissExecutableCount
