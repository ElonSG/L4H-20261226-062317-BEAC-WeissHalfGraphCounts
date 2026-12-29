import WeissCensusBasics

open SimpleGraph
open scoped Sym2

namespace WeissSmallOrders

private theorem graph_one_eq_bot (G : SimpleGraph (Fin 1)) : G = ⊥ := by
  ext u v
  rw [Subsingleton.elim u v]
  simp

theorem order_one : weissClasses 1 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro G hG
  rw [graph_one_eq_bot G] at hG
  have hSp : weissSpanning (⊥ : SimpleGraph (Fin 1)) = {⊥} := by
    ext H
    rw [graph_one_eq_bot H]
    simp [weissSpanning]
  have hConn : weissConnectedSpanning (⊥ : SimpleGraph (Fin 1)) = {⊥} := by
    ext H
    rw [graph_one_eq_bot H]
    simp [weissConnectedSpanning, connected_bot_iff]
    exact ⟨inferInstance, inferInstance⟩
  simp [weissHalf, hSp, hConn] at hG

private theorem graph_two_cases (G : SimpleGraph (Fin 2)) : G = ⊥ ∨ G = ⊤ := by
  by_cases h : G.Adj 0 1
  · right
    have hSym := h.symm
    ext u v
    fin_cases u <;> fin_cases v <;> simp [h, hSym]
  · left
    have hSym : ¬ G.Adj 1 0 := fun he => h he.symm
    ext u v
    fin_cases u <;> fin_cases v <;> simp [h, hSym]

private theorem graph_two_complete_half : weissHalf (⊤ : SimpleGraph (Fin 2)) := by
  have hSp : weissSpanning (⊤ : SimpleGraph (Fin 2)) = {⊥, ⊤} := by
    ext H
    simp only [weissSpanning, Set.mem_ofPred_eq, le_top, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_iff]
    exact graph_two_cases H
  have hConn : weissConnectedSpanning (⊤ : SimpleGraph (Fin 2)) = {⊤} := by
    ext H
    simp only [weissConnectedSpanning, Set.mem_ofPred_eq, le_top, true_and, Set.mem_singleton_iff]
    rcases graph_two_cases H with rfl | rfl
    · simp [not_connected_bot]
    · simp
  have hDistinct : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := by
    intro h
    have hEdge : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    exact (show ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1 by simp) (h.symm ▸ hEdge)
  simp [weissHalf, hSp, hConn, hDistinct]

theorem order_two : weissClasses 2 1 := by
  refine ⟨fun _ => ⊤, fun _ => graph_two_complete_half, fun i j _ => Subsingleton.elim i j, ?_⟩
  intro G hG
  rcases graph_two_cases G with rfl | rfl
  · exact (not_connected_bot (weiss_half_connected hG)).elim
  · exact ⟨0, Equiv.refl _, fun _ _ => Iff.rfl⟩

end WeissSmallOrders

#print axioms WeissSmallOrders.order_one
#print axioms WeissSmallOrders.order_two
