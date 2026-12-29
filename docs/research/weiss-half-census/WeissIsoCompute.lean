import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def relabelEdges {n : ℕ} (p : Equiv.Perm (Fin n)) (E : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) :=
  E.map ⟨Sym2.map p, Sym2.map.injective p.injective⟩

theorem graph_relabelEdges {n : ℕ} (p : Equiv.Perm (Fin n)) (E : Finset (Sym2 (Fin n))) :
    weissIsomorphic (graph E) (graph (relabelEdges p E)) := by
  refine ⟨p, fun u v => ?_⟩
  change (s(u,v) ∈ E ∧ u ≠ v) ↔ (s(p u,p v) ∈ relabelEdges p E ∧ p u ≠ p v)
  have h : s(p u,p v) ∈ relabelEdges p E ↔ s(u,v) ∈ E :=
    Finset.mem_map' (f := ⟨Sym2.map p, Sym2.map.injective p.injective⟩) (s := E) (a := s(u,v))
  rw [h, p.injective.ne_iff]

theorem weissIso_trans {n : ℕ} {G H J : SimpleGraph (Fin n)}
    (h : weissIsomorphic G H) (h' : weissIsomorphic H J) : weissIsomorphic G J := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.trans q, fun u v => (hp u v).trans (hq (p u) (p v))⟩

theorem weissIso_symm {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : weissIsomorphic G H) : weissIsomorphic H G := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun u v => by simpa using (hp (p.symm u) (p.symm v)).symm⟩

end WeissExecutableCount
