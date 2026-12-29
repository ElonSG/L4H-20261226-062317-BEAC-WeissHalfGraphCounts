import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

/-- Sources of walks of bounded length to a fixed target vertex. -/
def reachSet {n : ℕ} (E : Finset (Sym2 (Fin n))) (target : Fin n) :
    ℕ → Finset (Fin n)
  | 0 => {target}
  | k+1 =>
      let reached := reachSet E target k
      Finset.univ.filter fun u => u ∈ reached ∨ ∃ v ∈ reached, (graph E).Adj u v

theorem reachSet_iff {n : ℕ} (E : Finset (Sym2 (Fin n))) (target : Fin n) (k : ℕ)
    (u : Fin n) :
    u ∈ reachSet E target k ↔ ∃ p : (graph E).Walk u target, p.length ≤ k := by
  induction k generalizing u with
  | zero =>
    simp only [reachSet, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Walk.nil, Nat.le_refl 0⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons hadj tail => simp at hp
  | succ k ih =>
    simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and, ih]
    constructor
    · rintro (⟨p, hp⟩ | ⟨v, ⟨p, hp⟩, hadj⟩)
      · exact ⟨p, Nat.le_succ_of_le hp⟩
      · exact ⟨Walk.cons hadj p, by simp [hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl ⟨Walk.nil, Nat.zero_le _⟩
      | cons hadj tail =>
        exact Or.inr ⟨_, ⟨tail, by simpa using hp⟩, hadj⟩

def connectedFast : {n : ℕ} → Finset (Sym2 (Fin n)) → Bool
  | 0, _ => false
  | n+1, E => decide (reachSet E 0 n = Finset.univ)

theorem connectedFast_iff {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    connectedFast E = true ↔ (graph E).Connected := by
  cases n with
  | zero => simp [connectedFast, connected_iff]
  | succ n =>
    simp only [connectedFast, decide_eq_true_eq]
    constructor
    · intro h
      refine (graph E).connected_iff_exists_forall_reachable.mpr ⟨0, fun w => ?_⟩
      have hw : w ∈ reachSet E 0 n := by rw [h]; exact Finset.mem_univ _
      obtain ⟨p, _⟩ := (reachSet_iff E 0 n w).mp hw
      exact ⟨p.reverse⟩
    · intro h
      apply Finset.eq_univ_of_forall
      intro w
      refine (h w 0).elim_path fun p => (reachSet_iff E 0 n w).mpr ⟨p, ?_⟩
      have hp := p.isPath.length_lt
      simpa using hp

def connectedCountFast {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (E.powerset.filter fun F => connectedFast F = true).card

theorem connectedCountFast_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    connectedCountFast E = connectedCount E := by
  unfold connectedCountFast connectedCount connectedSubsets
  congr 1
  ext F
  simp [connectedFast_iff]

def halfFast {n : ℕ} (E : Finset (Sym2 (Fin n))) : Bool :=
  decide (2 * connectedCountFast E = 2 ^ E.card)

theorem halfFast_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    halfFast E = half E := by
  simp [halfFast, half, connectedCountFast_eq]

#print axioms connectedFast_iff
#print axioms halfFast_eq

end WeissExecutableCount
