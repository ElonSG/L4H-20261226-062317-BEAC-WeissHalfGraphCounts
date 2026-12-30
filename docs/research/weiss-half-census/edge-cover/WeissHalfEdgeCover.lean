import WeissEdgeCoverBound
import WeissExecutableCount

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem indicator_sum_over_subsets {E : Type*} [DecidableEq E] (s : Finset E) :
    (∑ T ∈ s.powerset, (if T.Nonempty then (1 : ℝ≥0) else 0)^2) =
      (((2^s.card : ℕ)-1 : ℕ) : ℝ≥0) := by
  have hChoices : s.powerset.filter Finset.Nonempty = s.powerset.erase ∅ := by
    ext T
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  simp only [apply_ite (fun q : ℝ≥0 => q^2),one_pow,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_boole,hChoices,Finset.card_erase_of_mem (Finset.empty_mem_powerset s),
    Finset.card_powerset]

theorem half_edge_cover_degree_bound {n : ℕ} (hn : 1 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G) :
    2^(∑ v : Fin n, G.degree v) ≤ 4 * ∏ v : Fin n, (2^(G.degree v)-1) := by
  classical
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨A,hAA,hGraph⟩ := all_graphs G
  have hLoop : ∀ e ∈ A, ¬ e.IsDiag :=
    fun e he => edges_iff.mp (Finset.mem_powerset.mp hAA he)
  have hEdge : G.edgeFinset = A := by
    apply Finset.coe_injective
    rw [coe_edgeFinset,← hGraph,edgeSet_graph hLoop]
  let blocks : Fin n → Finset (Sym2 (Fin n)) := fun v => G.incidenceFinset v
  let f := fun (_ : Fin n) (T : Finset (Sym2 (Fin n))) => if T.Nonempty then (1 : ℝ≥0) else 0
  have hBlock (v : Fin n) : blocks v = A.filter (fun e => v ∈ e) := by
    rw [show blocks v = G.incidenceFinset v from rfl, G.incidenceFinset_eq_filter v,hEdge]
  have hSub (v : Fin n) (_ : v ∈ Finset.univ) : blocks v ⊆ A := by
    rw [hBlock]
    exact Finset.filter_subset _ _
  have hIncidence (e : Sym2 (Fin n)) (he : e ∈ A) :
      ∃ v ∈ (Finset.univ : Finset (Fin n)), ∃ w ∈ (Finset.univ : Finset (Fin n)), v ≠ w ∧
        ∀ x ∈ (Finset.univ : Finset (Fin n)), e ∈ blocks x ↔ x = v ∨ x = w := by
    induction e using Sym2.inductionOn with
    | _ v w =>
      refine ⟨v,Finset.mem_univ _,w,Finset.mem_univ _,?_,?_⟩
      · exact fun h => hLoop _ he (Sym2.mk_isDiag_iff.mpr h)
      · intro x _
        simp [hBlock,he,Sym2.mem_iff]
  have h := sum_prod_le_sqrt_of_two_supports
    (V := Fin n) (E := Sym2 (Fin n)) Finset.univ A blocks f hSub hIncidence
  have hS :
      (connectedCount A : ℝ≥0) ≤ ∑ T ∈ A.powerset, ∏ v : Fin n, f v (T ∩ blocks v) := by
    let meets := fun T => ∀ v ∈ (Finset.univ : Finset (Fin n)), (T ∩ blocks v).Nonempty
    have hInclude : connectedSubsets A ⊆ A.powerset.filter meets := by
      intro T hT
      obtain ⟨hPow,hConnected⟩ := Finset.mem_filter.mp hT
      apply Finset.mem_filter.mpr
      refine ⟨hPow,?_⟩
      intro v _
      obtain ⟨u,hu⟩ := exists_adj_iff_not_isIsolated.mpr (hConnected.1.not_isIsolated v)
      exact ⟨s(v,u),Finset.mem_inter.mpr ⟨hu.1,by
        rw [hBlock]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hPow hu.1,Sym2.mem_iff.mpr (.inl rfl)⟩⟩⟩
    calc
      _ ≤ ((A.powerset.filter meets).card : ℝ≥0) := by
        exact_mod_cast Finset.card_le_card hInclude
      _ = ∑ T ∈ A.powerset, if meets T then 1 else 0 := Finset.natCast_card_filter meets _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases hMeets : meets T <;> simp [f,Finset.prod_boole,meets] at hMeets ⊢
  have hSquared := pow_le_pow_left₀ (by positivity) (hS.trans h) 2
  have hCard (v : Fin n) : (blocks v).card = G.degree v :=
    G.card_incidenceFinset_eq_degree v
  have hCount :
      (connectedCount A)^2 ≤ ∏ v : Fin n, (2^(G.degree v)-1) := by
    simp only [f, indicator_sum_over_subsets, ← Finset.prod_pow, NNReal.sq_sqrt,hCard] at hSquared
    exact_mod_cast hSquared
  have hHalf' := (half_iff A hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq] at hHalf'
  rw [G.sum_degrees_eq_twice_card_edges,hEdge,Nat.mul_comm 2 A.card,pow_mul,← hHalf',mul_pow]
  exact Nat.mul_le_mul_left 4 hCount

theorem half_subcubic_order_le_ten {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hDegree : ∀ v, G.degree v ≤ 3) :
    n ≤ 10 := by
  by_contra! hLarge
  have h := half_edge_cover_degree_bound (show 1 < n by omega) G hHalf
  have hPoint (v : Fin n) (_ : v ∈ Finset.univ) :
      (2^(G.degree v)-1)*8 ≤ 7*2^(G.degree v) := by
    have hBound : (2 : ℕ)^(G.degree v) ≤ 8 := Nat.pow_le_pow_right (by decide) (hDegree v)
    omega
  have hProd := Finset.prod_le_prod hPoint
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hProd
  have hMul :
      (2^(∑ v : Fin n, G.degree v))*8^n ≤
        (4*7^n)*2^(∑ v : Fin n, G.degree v) := by
    calc
      _ ≤ (4 * ∏ v : Fin n, (2^(G.degree v)-1)) * 8^n := Nat.mul_le_mul_right _ h
      _ = 4 * ((∏ v : Fin n, (2^(G.degree v)-1))*8^n) := Nat.mul_assoc _ _ _
      _ ≤ 4 * (7^n*2^(∑ v : Fin n, G.degree v)) := Nat.mul_le_mul_left _ hProd
      _ = _ := (Nat.mul_assoc _ _ _).symm
  rw [Nat.mul_comm (4*7^n)] at hMul
  have hn := Nat.le_of_mul_le_mul_left hMul (Nat.two_pow_pos _)
  have hRat : (8/7 : ℚ)^n ≤ 4 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have hLargeRat := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 8/7)
    (show 11 ≤ n by omega)
  have hFirst : (4 : ℚ) < (8/7)^11 := by norm_num
  exact (not_lt_of_ge hRat) (hFirst.trans_le hLargeRat)

#print axioms half_subcubic_order_le_ten

end WeissExecutableCount
