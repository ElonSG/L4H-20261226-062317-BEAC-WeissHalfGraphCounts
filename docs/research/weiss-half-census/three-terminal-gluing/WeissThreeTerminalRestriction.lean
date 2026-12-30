import WeissInterfaceReachability
import WeissThreeTerminalStates

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private theorem three_terminal_reachable_state (G : SimpleGraph (Fin 3))
    (hTrans : ∀ a b c : Fin 3, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c) :
    ∃ state : Fin 5, G = threeTerminalGraph state := by
  classical
  have hs : G.Adj 1 0 ↔ G.Adj 0 1 := G.adj_comm 1 0
  by_cases h01 : G.Adj 0 1
  · by_cases h02 : G.Adj 0 2
    · have h12 := hTrans 1 0 2 h01.symm h02 (by decide)
      refine ⟨0,?_⟩
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [threeTerminalGraph,threeTerminalEdges,graph,fromEdgeSet_adj,h01,h02,h12,G.adj_comm,hs]
    · by_cases h12 : G.Adj 1 2
      · exact (h02 (hTrans 0 1 2 h01 h12 (by decide))).elim
      · refine ⟨3,?_⟩
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [threeTerminalGraph,threeTerminalEdges,graph,fromEdgeSet_adj,h01,h02,h12,G.adj_comm,hs]
  · by_cases h02 : G.Adj 0 2
    · by_cases h12 : G.Adj 1 2
      · exact (h01 (hTrans 0 2 1 h02 h12.symm (by decide))).elim
      · refine ⟨2,?_⟩
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [threeTerminalGraph,threeTerminalEdges,graph,fromEdgeSet_adj,h01,h02,h12,G.adj_comm,hs]
    · by_cases h12 : G.Adj 1 2
      · refine ⟨1,?_⟩
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [threeTerminalGraph,threeTerminalEdges,graph,fromEdgeSet_adj,h01,h02,h12,G.adj_comm,hs]
      · refine ⟨4,?_⟩
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [threeTerminalGraph,threeTerminalEdges,graph,h01,h02,h12,G.adj_comm,hs]

theorem three_terminal_interface_state {V : Type*} (G : SimpleGraph V) (T : Set V)
    (f : Fin 3 ≃ T) : ∃ state : Fin 5,
    (interfaceGraph G T).comap f = threeTerminalGraph state := by
  apply three_terminal_reachable_state
  intro a b c hab hbc hne
  change (interfaceGraph G T).Adj (f a) (f b) at hab
  change (interfaceGraph G T).Adj (f b) (f c) at hbc
  change (interfaceGraph G T).Adj (f a) (f c)
  rw [interfaceGraph_adj_iff] at hab hbc ⊢
  exact ⟨f.injective.ne hne,hab.2.trans hbc.2⟩

theorem connected_three_terminal_pieces {V : Type*} (G H : SimpleGraph V) (A B : Set V)
    (f : Fin 3 ≃ (A ∩ B : Set V))
    (hCover : ∀ v, v ∈ A ∨ v ∈ B)
    (hG : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ u v, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hTouchG : ∀ u ∈ A, ∃ a : (A ∩ B : Set V), G.Reachable u a)
    (hTouchH : ∀ v ∈ B, ∃ b : (A ∩ B : Set V), H.Reachable v b)
    (left right : Fin 5)
    (hLeft : (interfaceGraph G (A ∩ B)).comap f = threeTerminalGraph left)
    (hRight : (interfaceGraph H (A ∩ B)).comap f = threeTerminalGraph right) :
    (G ⊔ H).Connected ↔ left = 0 ∨ right = 0 ∨ (left ≠ 4 ∧ right ≠ 4 ∧ left ≠ right) := by
  have hMeet : (A ∩ B).Nonempty := ⟨(f 0).val,(f 0).property⟩
  rw [connected_sup_iff_interface_connected G H A B hCover hG hH hMeet, and_iff_right hTouchG,
    and_iff_right hTouchH]
  let U := interfaceGraph G (A ∩ B) ⊔ interfaceGraph H (A ∩ B)
  change U.Connected ↔ _
  have hIso := (SimpleGraph.Iso.comap f U).connected_iff
  have hShape : U.comap f = threeTerminalGraph left ⊔ threeTerminalGraph right := by
    rw [← hLeft,← hRight]
    rfl
  rw [← hIso,hShape,three_terminal_join_connected]

#print axioms three_terminal_interface_state
#print axioms connected_three_terminal_pieces

end WeissExecutableCount
