import WeissMatchingSelection

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem quartic_extend_matching_of_degree_budget {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (M : Finset (Fin n × Fin n)) (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n))))
    (hBudget : (∑ p ∈ M, (G.degree p.1 + G.degree p.2 - 1)) + 7*k < G.edgeFinset.card) :
    ∃ N : Finset (Fin n × Fin n), N.card = M.card + k + 1 ∧
      (∀ p ∈ N, G.Adj p.1 p.2) ∧
      Set.PairwiseDisjoint (↑N : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  induction k generalizing M with
  | zero =>
    obtain ⟨p,hp,hAdj',hDisj'⟩ := extend_matching_of_card_bound G M hAdj hDisj (by omega)
    exact ⟨insert p M, by simp [Finset.card_insert_of_notMem hp], hAdj', hDisj'⟩
  | succ k ih =>
    obtain ⟨p,hp,hAdj',hDisj'⟩ := extend_matching_of_card_bound G M hAdj hDisj (by omega)
    have hNext : (∑ q ∈ insert p M, (G.degree q.1 + G.degree q.2 - 1)) + 7*k <
        G.edgeFinset.card := by
      rw [Finset.sum_insert hp]
      have h₁ := hMax p.1
      have h₂ := hMax p.2
      omega
    obtain ⟨N,hCard,hNAdj,hNDisj⟩ := ih (insert p M) hAdj' hDisj' hNext
    rw [Finset.card_insert_of_notMem hp] at hCard
    exact ⟨N,by omega,hNAdj,hNDisj⟩

theorem quartic_matching_exists_of_edge_budget {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hBudget : 7*k < G.edgeFinset.card) :
    ∃ N : Finset (Fin n × Fin n), N.card = k + 1 ∧
      (∀ p ∈ N, G.Adj p.1 p.2) ∧
      Set.PairwiseDisjoint (↑N : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  simpa using quartic_extend_matching_of_degree_budget
    G hMax ∅ (by simp) (by simp [Set.PairwiseDisjoint]) (by simpa using hBudget)

theorem quartic_five_matching_with_two_degree_three {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    {u v : Fin n} (hne : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (hEdges : 26 < G.edgeFinset.card) :
    ∃ M : Finset (Fin n × Fin n), M.card = 5 ∧
      (∀ p ∈ M, G.Adj p.1 p.2) ∧
      Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  classical
  by_cases huv : G.Adj u v
  · let p := (u,v)
    have hAdj : ∀ r ∈ ({p} : Finset (Fin n × Fin n)), G.Adj r.1 r.2 := by
      intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact huv
    have hDisj : Set.PairwiseDisjoint (↑({p} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
        (fun r => ({r.1,r.2} : Finset (Fin n))) := by simp [Set.PairwiseDisjoint]
    have hBudget : (∑ r ∈ ({p} : Finset (Fin n × Fin n)),
        (G.degree r.1 + G.degree r.2 - 1)) + 7*3 < G.edgeFinset.card := by
      simpa [p,hu,hv] using hEdges
    simpa using quartic_extend_matching_of_degree_budget G hMax {p} hAdj hDisj hBudget
  · obtain ⟨x,hx⟩ : (G.neighborFinset u).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree,hu]; decide)
    have hux := (G.mem_neighborFinset u x).mp hx
    have hxv : x ≠ v := fun h => huv (h ▸ hux)
    obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin n)).card < (G.neighborFinset v).card by
        rw [Finset.card_singleton,G.card_neighborFinset_eq_degree,hv]
        decide)
    have hvy := (G.mem_neighborFinset v y).mp hy
    have hyu : y ≠ u := fun h => huv (show G.Adj v u from h ▸ hvy).symm
    have hxy : x ≠ y := fun h => hyx (Finset.mem_singleton.mpr h.symm)
    let p := (u,x)
    let q := (v,y)
    have hpq : p ≠ q := fun h => hne (congrArg Prod.fst h)
    have hApart : Disjoint ({p.1,p.2} : Finset (Fin n)) {q.1,q.2} := by
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain rfl | rfl := (show w = u ∨ w = x by simpa [p] using hw)
      · simp [q,hne,hyu.symm] at hw'
      · simp [q,hxv,hxy] at hw'
    have hAdj : ∀ r ∈ ({p,q} : Finset (Fin n × Fin n)), G.Adj r.1 r.2 := by
      intro r hr
      obtain rfl | rfl := (show r = p ∨ r = q by simpa using hr)
      · exact hux
      · exact hvy
    have hDisj : Set.PairwiseDisjoint (↑({p,q} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
        (fun r => ({r.1,r.2} : Finset (Fin n))) := by
      intro r hr w hw hNe
      obtain rfl | rfl := (show r = p ∨ r = q by simpa using hr) <;>
        obtain rfl | rfl := (show w = p ∨ w = q by simpa using hw)
      · exact (hNe rfl).elim
      · exact hApart
      · exact hApart.symm
      · exact (hNe rfl).elim
    have hBudget : (∑ r ∈ ({p,q} : Finset (Fin n × Fin n)),
        (G.degree r.1 + G.degree r.2 - 1)) + 7*2 < G.edgeFinset.card := by
      rw [Finset.sum_pair hpq]
      change (G.degree u + G.degree x - 1) + (G.degree v + G.degree y - 1) + 7*2 < _
      have hxMax := hMax x
      have hyMax := hMax y
      omega
    simpa [Finset.card_pair hpq] using
      quartic_extend_matching_of_degree_budget G hMax {p,q} hAdj hDisj hBudget

#print axioms quartic_extend_matching_of_degree_budget
#print axioms quartic_five_matching_with_two_degree_three

end WeissExecutableCount
