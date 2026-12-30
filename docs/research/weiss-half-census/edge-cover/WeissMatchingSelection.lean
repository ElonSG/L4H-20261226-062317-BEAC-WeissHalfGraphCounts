import WeissExecutableCount

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

theorem remaining_matching_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    ((Finset.univ : Finset (Fin n)) \ M.biUnion (fun p => {p.1,p.2})).card =
      n - 2*M.card := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_biUnion hDisj]
  have hCard : (∑ p ∈ M, ({p.1,p.2} : Finset (Fin n)).card) = 2*M.card := by
    calc
      _ = ∑ _ ∈ M, (2 : ℕ) := Finset.sum_congr rfl (fun p hp => by simp [G.ne_of_adj (hAdj p hp)])
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [hCard]

private theorem pair_incidence_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (hAdj : G.Adj u v) :
    (G.incidenceFinset u ∪ G.incidenceFinset v).card = G.degree u + G.degree v - 1 := by
  classical
  have hNe := G.ne_of_adj hAdj
  have hInter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
    ext e
    simp only [G.incidenceFinset_eq_filter, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hu⟩, _, hv⟩
      exact (Sym2.mem_and_mem_iff hNe).mp ⟨hu, hv⟩
    · rintro rfl
      exact ⟨⟨G.mem_edgeFinset.mpr hAdj, Sym2.mem_iff.mpr (.inl rfl)⟩,
        G.mem_edgeFinset.mpr hAdj, Sym2.mem_iff.mpr (.inr rfl)⟩
  have hCard := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hInter, Finset.card_singleton, G.card_incidenceFinset_eq_degree,
    G.card_incidenceFinset_eq_degree] at hCard
  omega

theorem extend_matching_of_card_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n))))
    (hRemaining : (∑ p ∈ M, (G.degree p.1 + G.degree p.2 - 1)) < G.edgeFinset.card) :
    ∃ q : Fin n × Fin n, q ∉ M ∧
      (∀ p ∈ insert q M, G.Adj p.1 p.2) ∧
      Set.PairwiseDisjoint (↑(insert q M) : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  classical
  let incident := fun p : Fin n × Fin n => G.incidenceFinset p.1 ∪ G.incidenceFinset p.2
  let touched := M.biUnion incident
  have hCard : touched.card < G.edgeFinset.card := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    have hSum : (∑ p ∈ M, (incident p).card) = ∑ p ∈ M, (G.degree p.1 + G.degree p.2 - 1) :=
      Finset.sum_congr rfl (fun p hp => pair_incidence_card G (hAdj p hp))
    rw [hSum]
    exact hRemaining
  obtain ⟨e, he, heNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  induction e using Sym2.inductionOn with
  | _ u v =>
    let q := (u,v)
    have hq := G.mem_edgeFinset.mp he
    have hAvoid (p : Fin n × Fin n) (hp : p ∈ M) :
        Disjoint ({p.1,p.2} : Finset (Fin n)) {q.1,q.2} := by
      apply Finset.disjoint_left.mpr
      intro w hw hqu
      have heW : w ∈ s(u,v) := by
        simpa only [q, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] using hqu
      apply heNot
      refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
      simp only [incident, Finset.mem_union, G.incidenceFinset_eq_filter, Finset.mem_filter]
      obtain hwFirst | hwSecond := Finset.mem_insert.mp hw
      · exact .inl ⟨he, hwFirst ▸ heW⟩
      · exact .inr ⟨he, (Finset.mem_singleton.mp hwSecond) ▸ heW⟩
    have hqNot : q ∉ M := fun hqMem =>
      Finset.disjoint_left.mp (hAvoid q hqMem) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    refine ⟨q, hqNot, ?_, ?_⟩
    · intro p hp
      obtain rfl | hp := Finset.mem_insert.mp hp
      · exact hq
      · exact hAdj p hp
    · intro p hp r hr hNe
      obtain rfl | hp := Finset.mem_insert.mp hp <;> obtain rfl | hr := Finset.mem_insert.mp hr
      · exact (hNe rfl).elim
      · exact (hAvoid r hr).symm
      · exact hAvoid p hp
      · exact hDisj hp hr hNe

theorem bounded_degree_matching_exists {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hDeg : ∀ v, G.degree v ≤ 3) (hSize : 5*k < G.edgeFinset.card) :
    ∃ M : Finset (Fin n × Fin n), M.card = k + 1 ∧
      (∀ p ∈ M, G.Adj p.1 p.2) ∧
      Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  classical
  induction k with
  | zero =>
    obtain ⟨q,hq,hAdj,hDisj⟩ := extend_matching_of_card_bound G ∅ (by simp)
      (by simp [Set.PairwiseDisjoint]) (by simpa using hSize)
    exact ⟨insert q ∅, by simp, hAdj, hDisj⟩
  | succ k ih =>
    obtain ⟨M,hCard,hAdj,hDisj⟩ := ih (by omega)
    have hCount : (∑ p ∈ M, (G.degree p.1 + G.degree p.2 - 1)) < G.edgeFinset.card := by
      calc
        _ ≤ ∑ _ ∈ M, (5 : ℕ) := Finset.sum_le_sum (fun p _ => by
          have := hDeg p.1
          have := hDeg p.2
          omega)
        _ < _ := by simpa only [Finset.sum_const, Nat.nsmul_eq_mul, hCard, Nat.mul_comm] using hSize
    obtain ⟨q,hq,hAdj',hDisj'⟩ := extend_matching_of_card_bound G M hAdj hDisj hCount
    exact ⟨insert q M, by rw [Finset.card_insert_of_notMem hq, hCard], hAdj', hDisj'⟩

#print axioms remaining_matching_card
#print axioms extend_matching_of_card_bound
#print axioms bounded_degree_matching_exists

end WeissExecutableCount
