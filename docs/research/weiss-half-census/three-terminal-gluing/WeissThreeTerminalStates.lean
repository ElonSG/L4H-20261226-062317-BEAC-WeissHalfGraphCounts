import WeissFastConnectivity
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

/-- State zero joins all three terminals. States one to three isolate one
specified terminal, and state four separates all three. -/
def threeTerminalEdges (state : Fin 5) : Finset (Sym2 (Fin 3)) :=
  match state.val with
  | 0 => {s(0,1),s(0,2),s(1,2)}
  | 1 => {s(1,2)}
  | 2 => {s(0,2)}
  | 3 => {s(0,1)}
  | _ => ∅

def threeTerminalGraph (state : Fin 5) : SimpleGraph (Fin 3) := graph (threeTerminalEdges state)

private theorem three_terminal_union (left right : Fin 5) :
    threeTerminalGraph left ⊔ threeTerminalGraph right =
      graph (threeTerminalEdges left ∪ threeTerminalEdges right) := by
  ext u v
  change (s(u,v) ∈ threeTerminalEdges left ∧ u ≠ v) ∨
      (s(u,v) ∈ threeTerminalEdges right ∧ u ≠ v) ↔
    s(u,v) ∈ threeTerminalEdges left ∪ threeTerminalEdges right ∧ u ≠ v
  rw [Finset.mem_union]
  tauto

theorem three_terminal_join_connected (left right : Fin 5) :
    (threeTerminalGraph left ⊔ threeTerminalGraph right).Connected ↔
      left = 0 ∨ right = 0 ∨ (left ≠ 4 ∧ right ≠ 4 ∧ left ≠ right) := by
  have h : ∀ a b : Fin 5,
      connectedFast (threeTerminalEdges a ∪ threeTerminalEdges b) = true ↔
        a = 0 ∨ b = 0 ∨ (a ≠ 4 ∧ b ≠ 4 ∧ a ≠ b) := by decide +kernel
  rw [three_terminal_union,← connectedFast_iff]
  exact h left right

theorem three_terminal_join_count (A B : Fin 5 → ℕ) :
    (∑ a : Fin 5, ∑ b : Fin 5,
      if connectedFast (threeTerminalEdges a ∪ threeTerminalEdges b) then A a * B b else 0) =
      A 0*(B 0+B 1+B 2+B 3+B 4) + B 0*(A 1+A 2+A 3+A 4) +
        A 1*(B 2+B 3) + A 2*(B 1+B 3) + A 3*(B 1+B 2) := by
  have h (a b : Fin 5) :
      connectedFast (threeTerminalEdges a ∪ threeTerminalEdges b) = true ↔
        a = 0 ∨ b = 0 ∨ (a ≠ 4 ∧ b ≠ 4 ∧ a ≠ b) := by
    rw [connectedFast_iff,← three_terminal_union,three_terminal_join_connected]
  simp only [h]
  simp [Fin.sum_univ_succ]
  ring

#print axioms three_terminal_join_connected
#print axioms three_terminal_join_count

end WeissExecutableCount
