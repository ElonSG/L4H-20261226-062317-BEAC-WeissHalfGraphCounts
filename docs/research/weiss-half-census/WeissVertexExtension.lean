import Target
import Mathlib

namespace WeissVertexExtension

def adj {n : ℕ} (G : SimpleGraph (Fin n)) (neighbors : Fin n → Prop)
    (i j : Fin (n+1)) : Prop :=
  if hi : i = Fin.last n then
    if hj : j = Fin.last n then False else neighbors (j.castPred hj)
  else
    if hj : j = Fin.last n then neighbors (i.castPred hi)
    else G.Adj (i.castPred hi) (j.castPred hj)

def extend {n : ℕ} (G : SimpleGraph (Fin n)) (neighbors : Fin n → Prop) :
    SimpleGraph (Fin (n+1)) where
  Adj := adj G neighbors
  symm := by
    constructor
    intro i j
    unfold adj
    by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
    all_goals simp only [hi, hj, dite_true, dite_false]
    all_goals try exact id
    exact fun h => h.symm
  loopless := by
    constructor
    intro i
    by_cases hi : i = Fin.last n
    · simp [adj, hi]
    · simp [adj, hi]

theorem extend_restriction {n : ℕ} (H : SimpleGraph (Fin (n+1))) :
    extend (H.comap Fin.castSucc) (fun i => H.Adj i.castSucc (Fin.last n)) = H := by
  ext i j
  change adj (H.comap Fin.castSucc) (fun i => H.Adj i.castSucc (Fin.last n)) i j ↔ H.Adj i j
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
  · simp [adj, hi, hj]
  · subst i
    simpa only [adj, dite_true, hj, dite_false, ite_false, Fin.castSucc_castPred] using
      (H.adj_comm j (Fin.last n))
  · subst j
    simp [adj, hi]
  · simp [adj, hi, hj]

theorem extend_isomorphic {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : weissIsomorphic G H) (neighbors : Fin n → Prop) :
    ∃ neighbors' : Fin n → Prop, weissIsomorphic (extend G neighbors) (extend H neighbors') := by
  obtain ⟨e, he⟩ := h
  let lift : Fin (n+1) ≃ Fin (n+1) :=
    (finSuccEquivLast (n := n)).trans ((Equiv.optionCongr e).trans (finSuccEquivLast (n := n)).symm)
  let neighbors' := fun i => neighbors (e.symm i)
  refine ⟨neighbors', lift, ?_⟩
  have hLast : lift (Fin.last n) = Fin.last n := by simp [lift]
  have hCast (i : Fin n) : lift i.castSucc = (e i).castSucc := by simp [lift]
  intro i j
  rcases Fin.eq_castSucc_or_eq_last i with (⟨u, rfl⟩ | rfl) <;>
    rcases Fin.eq_castSucc_or_eq_last j with (⟨v, rfl⟩ | rfl)
  · simp [extend, adj, hCast, Fin.castSucc_ne_last, he]
  · simp [extend, adj, hCast, hLast, Fin.castSucc_ne_last, neighbors']
  · simp [extend, adj, hCast, hLast, Fin.castSucc_ne_last, neighbors']
  · simp [hLast]

end WeissVertexExtension

#print axioms WeissVertexExtension.extend_restriction
#print axioms WeissVertexExtension.extend_isomorphic
