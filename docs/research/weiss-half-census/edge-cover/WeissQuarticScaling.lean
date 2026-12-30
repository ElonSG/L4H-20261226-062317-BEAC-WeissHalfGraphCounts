import WeissMatchingEdgeCover
import WeissNoLeaf

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private theorem quartic_pair_factor (a b : ℕ)
    (ha : 2 ≤ a ∧ a ≤ 4) (hb : 2 ≤ b ∧ b ≤ 4) :
    15 * (mergeCoverSquaredBound (a-1) (b-1)-1) ≤ 14 * ((2^a-1)*(2^b-1)) := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num [mergeCoverSquaredBound]

theorem half_quartic_scaled_matching_bound {n : ℕ} (hn : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) (M : Finset (Fin n × Fin n))
    (hAdj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n)))) :
    15^M.card * 16^n ≤
      4 * 14^M.card * ∏ v : Fin n, (16 - 2^(4 - G.degree v)) := by
  classical
  let q (v : Fin n) := 2^G.degree v - 1
  let w (v : Fin n) := 16 - 2^(4-G.degree v)
  let P (p : Fin n × Fin n) := mergeCoverSquaredBound (G.degree p.1-1) (G.degree p.2-1)-1
  let used := M.biUnion (fun p => ({p.1,p.2} : Finset (Fin n)))
  let R := (Finset.univ : Finset (Fin n)) \ used
  let D := ∑ v : Fin n, G.degree v
  let C := connectedCount G.edgeFinset
  have hPairs : 15^M.card * (∏ p ∈ M, P p) ≤ 14^M.card * ∏ p ∈ M, q p.1 * q p.2 := by
    calc
      _ = ∏ p ∈ M, 15 * P p := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ p ∈ M, 14 * (q p.1 * q p.2) := Finset.prod_le_prod fun p _ =>
        quartic_pair_factor _ _ ⟨half_degree_at_least_two hn G hHalf _,hMax _⟩
          ⟨half_degree_at_least_two hn G hHalf _,hMax _⟩
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hUsed : (∏ v ∈ used, q v) = ∏ p ∈ M, q p.1 * q p.2 := by
    unfold used
    rw [Finset.prod_biUnion hDisj]
    apply Finset.prod_congr rfl
    intro p hp
    exact Finset.prod_pair (G.ne_of_adj (hAdj p hp))
  have hFull : (∏ v : Fin n, q v) = (∏ p ∈ M, q p.1 * q p.2) * ∏ v ∈ R, q v := by
    have hSplit : used ∪ R = (Finset.univ : Finset (Fin n)) := by
      rw [Finset.union_comm]
      exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hApart : Disjoint used R := Finset.disjoint_left.mpr
      (fun _ hv hr => (Finset.mem_sdiff.mp hr).2 hv)
    rw [← hSplit, Finset.prod_union hApart, hUsed]
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeFinset he
  have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq] at hHalf'
  change 2 * C = 2^G.edgeFinset.card at hHalf'
  have hScale : 2^D = 4 * C^2 := by
    unfold D
    rw [G.sum_degrees_eq_twice_card_edges,Nat.mul_comm 2 G.edgeFinset.card,pow_mul,← hHalf']
    ring
  have hCount : C^2 ≤ (∏ p ∈ M, P p) * ∏ v ∈ R, q v :=
    connected_count_sq_le_matching_boundary_product hn G M hAdj hDisj
  have hBound : 15^M.card * 2^D ≤ (4 * 14^M.card) * ∏ v : Fin n, q v := by
    calc
      _ = (15^M.card * C^2) * 4 := by rw [hScale]; ring
      _ ≤ (15^M.card * ((∏ p ∈ M, P p) * ∏ v ∈ R, q v)) * 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCount)
      _ = ((15^M.card * ∏ p ∈ M, P p) * ∏ v ∈ R, q v) * 4 := by ring
      _ ≤ ((14^M.card * ∏ p ∈ M, q p.1 * q p.2) * ∏ v ∈ R, q v) * 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPairs)
      _ = _ := by rw [hFull]; ring
  have hWeights : 16^n * (∏ v : Fin n, q v) = 2^D * ∏ v : Fin n, w v := by
    calc
      _ = ∏ v : Fin n, 16 * q v := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      _ = ∏ v : Fin n, 2^G.degree v * w v := by
        apply Finset.prod_congr rfl
        intro v hv
        dsimp only [q,w]
        have hvMax := hMax v
        generalize G.degree v = d at hvMax ⊢
        interval_cases d <;> decide
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change 15^M.card * 16^n ≤ 4 * 14^M.card * ∏ v : Fin n, w v
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^D by positivity)
  calc
    _ = 16^n * (15^M.card * 2^D) := by ring
    _ ≤ 16^n * ((4 * 14^M.card) * ∏ v : Fin n, q v) := Nat.mul_le_mul_left _ hBound
    _ = (4 * 14^M.card) * (16^n * ∏ v : Fin n, q v) := by ring
    _ = _ := by rw [hWeights]; ring

#print axioms half_quartic_scaled_matching_bound

end WeissExecutableCount
