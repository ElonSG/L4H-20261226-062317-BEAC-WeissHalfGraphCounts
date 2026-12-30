import WeissCycleWindow

open SimpleGraph

namespace WeissExecutableCount

theorem quartic_hamilton_cycle_has_short_chord (G : SimpleGraph (Fin 12))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) (l : List (Fin 12))
    (hLength : l.length = 12) (hAll : l.toFinset = Finset.univ) :
    ∃ s, hasForwardChord G ((l.rotate s).take 6) := by
  classical
  have h₀ : 0 < l.length := by omega
  have h₁ : 1 < l.length := by omega
  have h₆ : 6 < l.length := by omega
  have h₁₁ : 11 < l.length := by omega
  let v := l[0]'h₀
  by_contra! hNo
  have hSub : G.neighborFinset v ⊆ {l[1]'h₁,l[6]'h₆,l[11]'h₁₁} := by
    intro w hw
    have hwL : w ∈ l := List.mem_toFinset.mp (hAll.symm ▸ Finset.mem_univ w)
    obtain ⟨j,hj⟩ := List.get_of_mem hwL
    have hAdj : G.Adj v (l.get j) := by
      rw [hj]
      exact (G.mem_neighborFinset v w).mp hw
    have hPos : 0 < j.val := by
      by_contra! hZero
      have hj0 : j = ⟨0,h₀⟩ := by
        apply Fin.ext
        change j.val = 0
        omega
      rw [hj0] at hAdj
      exact G.irrefl hAdj
    have hIndex : j.val = 1 ∨ j.val = 6 ∨ j.val = 11 := by
      by_contra! hCases
      obtain ⟨hA,hB,hC⟩ := hCases
      obtain ⟨s,hs⟩ := chord_in_short_cyclic_window G l 0 j.val 6 h₀ j.isLt (by omega)
        (by omega) (by omega) (by omega) hAdj
      exact hNo s hs
    rw [← hj]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases hIndex with h | h | h <;> simp [List.get_eq_getElem,h]
  have hCard := Finset.card_le_card hSub
  have hThree : ({l[1]'h₁,l[6]'h₆,l[11]'h₁₁} : Finset (Fin 12)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans_eq (by simp)) _)
  rw [G.card_neighborFinset_eq_degree,hReg] at hCard
  omega

#print axioms quartic_hamilton_cycle_has_short_chord

end WeissExecutableCount
