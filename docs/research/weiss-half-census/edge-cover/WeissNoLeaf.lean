import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

theorem half_degree_at_least_two {n : ℕ} (hOrder : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G) (p : Fin n) :
    2 ≤ G.degree p := by
  classical
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hPos := (weiss_half_connected hHalf).1.degree_pos_of_nontrivial p
  by_contra! hSmall
  have hOne : (G.neighborFinset p).card = 1 := by change G.degree p = 1; omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hOne
  have hUnique (u : Fin n) : G.Adj p u ↔ u = v := by
    rw [← G.mem_neighborFinset, hv, Finset.mem_singleton]
  have hAdj := (hUnique v).mpr rfl
  have hNe : p ≠ v := G.ne_of_adj hAdj
  obtain ⟨E,hEE,hGraph⟩ := all_graphs G
  have hESub := Finset.mem_powerset.mp hEE
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he => edges_iff.mp (hESub he)
  let e := s(p,v)
  have hMem : e ∈ E := by
    rw [← hGraph] at hAdj
    exact hAdj.1
  let candidates := (E.erase e).powerset.image (insert e)
  have hSubset : connectedSubsets E ⊆ candidates := by
    intro F hF
    have hData := Finset.mem_filter.mp hF
    have hFE := Finset.mem_powerset.mp hData.1
    have hNonisolated := hData.2.1.not_isIsolated p
    obtain ⟨w,hw⟩ := exists_adj_iff_not_isIsolated.mpr hNonisolated
    have hLe : graph F ≤ G := hGraph ▸ fromEdgeSet_mono hFE
    have hW := (hUnique w).mp (hLe hw)
    subst w
    have hContains : e ∈ F := hw.1
    exact Finset.mem_image.mpr ⟨F.erase e, Finset.mem_powerset.mpr (Finset.erase_subset_erase _ hFE),
      Finset.insert_erase hContains⟩
  have hSingleton : {e} ∈ candidates := by
    exact Finset.mem_image.mpr ⟨∅, by simp, by simp⟩
  have hNotConnected : ¬ (graph ({e} : Finset (Sym2 (Fin n)))).Connected := by
    intro connected
    have hCard : ({p,v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      simpa [hNe] using hOrder
    obtain ⟨w,_,hW⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
    apply connected.1.not_isIsolated w
    intro u hu
    have hEdge : s(w,u) = s(p,v) := Finset.mem_singleton.mp hu.1
    apply hW
    rcases Sym2.eq_iff.mp hEdge with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  have hStrict : connectedSubsets E ⊂ candidates := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hSubset, ?_⟩
    intro hEq
    have hIn : {e} ∈ connectedSubsets E := hEq ▸ hSingleton
    exact hNotConnected (Finset.mem_filter.mp hIn).2
  have hLt : connectedCount E < 2 ^ (E.card - 1) := by
    calc
      connectedCount E < candidates.card := Finset.card_lt_card hStrict
      _ ≤ ((E.erase e).powerset).card := Finset.card_image_le
      _ = 2 ^ (E.card - 1) := by rw [Finset.card_powerset, Finset.card_erase_of_mem hMem]
  rw [← hGraph, ← half_iff E hE, half, decide_eq_true_eq] at hHalf
  have hCard : 0 < E.card := Finset.card_pos.mpr ⟨e,hMem⟩
  have hPow : 2 ^ E.card = 2 * 2 ^ (E.card - 1) := by
    nth_rw 1 [show E.card = (E.card - 1) + 1 by omega]
    rw [pow_succ, Nat.mul_comm]
  omega

#print axioms half_degree_at_least_two

end WeissExecutableCount
