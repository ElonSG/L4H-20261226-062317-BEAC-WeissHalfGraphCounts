import Target
import Mathlib

open SimpleGraph
open scoped Sym2

theorem weiss_spanning_count {n : ℕ} (G : SimpleGraph (Fin n)) :
    (weissSpanning G).ncard = 2 ^ G.edgeSet.ncard := by
  classical
  have counts : (weissSpanning G).ncard = (𝒫 G.edgeSet).ncard := by
    apply Set.ncard_congr (fun H _ => H.edgeSet)
    · exact fun H hH => edgeSet_mono hH
    · exact fun A B _ _ hEq => edgeSet_injective hEq
    · intro S hS
      have hSub : S ⊆ G.edgeSet := hS
      have hNoDiag : S \ Sym2.diagSet = S := by
        apply Set.Subset.antisymm Set.sdiff_subset
        intro e he
        exact ⟨he, fun hDiag => G.not_isDiag_of_mem_edgeSet (hSub he) hDiag⟩
      refine ⟨fromEdgeSet S, ?_, ?_⟩
      · exact (fromEdgeSet_le G).2 (Set.sdiff_subset.trans hSub)
      · rw [edgeSet_fromEdgeSet, hNoDiag]
  exact counts.trans (Set.ncard_powerset G.edgeSet)

theorem weiss_half_connected {n : ℕ} {G : SimpleGraph (Fin n)} (h : weissHalf G) :
    G.Connected := by
  by_contra hG
  have hEmpty : weissConnectedSpanning G = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro H hH
    exact hG (SimpleGraph.Connected.mono hH.1 hH.2)
  unfold weissHalf at h
  rw [hEmpty, Set.ncard_empty, mul_zero, weiss_spanning_count] at h
  exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) h.symm

theorem weiss_connected_spanning_mem_bridge {n : ℕ} {G H : SimpleGraph (Fin n)}
    {u v : Fin n} (hBridge : G.IsBridge s(u, v)) (hH : H ∈ weissConnectedSpanning G)
    : H.Adj u v := by
  by_contra hMissing
  have hMissingEdge : s(u, v) ∉ H.edgeSet := fun h => hMissing (H.mem_edgeSet.mp h)
  have hLe : H ≤ G.deleteEdges {s(u, v)} := by
    rw [← edgeSet_subset_edgeSet, edgeSet_deleteEdges]
    intro e he
    refine ⟨edgeSet_mono hH.1 he, ?_⟩
    rintro rfl
    exact hMissingEdge he
  exact (isBridge_iff.mp hBridge) ((hH.2 u v).mono hLe)

#print axioms weiss_spanning_count
#print axioms weiss_half_connected
#print axioms weiss_connected_spanning_mem_bridge
