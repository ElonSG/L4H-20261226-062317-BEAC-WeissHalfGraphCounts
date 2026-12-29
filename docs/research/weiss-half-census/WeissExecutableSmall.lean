import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def edgeList {n : ℕ} (L : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (L.map fun (a,b) => s(a,b)).toFinset

def allHalves (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (edges : Finset (Sym2 (Fin n))).powerset.filter fun E => half E

theorem from_list_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hG : weissHalf G) :
    ∃ E ∈ allHalves n, graph E = G := by
  obtain ⟨E, he, rfl⟩ := all_graphs G
  refine ⟨E, Finset.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
  exact (half_iff E (fun e he' => edges_iff.mp ((Finset.mem_powerset.mp he) he'))).mpr hG

theorem order_three_enum :
    allHalves 3 = {edges} := by decide +kernel

theorem order_four_enum :
    allHalves 4 = ∅ := by decide +kernel

theorem order_three : weissClasses 3 1 := by
  refine ⟨fun _ => graph edges, ?_, fun i j _ => Subsingleton.elim i j, ?_⟩
  · intro _
    have hh : (edges : Finset (Sym2 (Fin 3))) ∈ allHalves 3 := by rw [order_three_enum]; simp
    exact (half_iff edges (fun e he => edges_iff.mp he)).mp (Finset.mem_filter.mp hh).2
  · intro G hG
    obtain ⟨E, he, rfl⟩ := from_list_iff hG
    rw [order_three_enum, Finset.mem_singleton] at he
    subst E
    exact ⟨0, Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem no_halves_of_empty {n : ℕ} (h : allHalves n = ∅) :
    weissClasses n 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro G hg
  obtain ⟨E, he, _⟩ := from_list_iff hg
  rw [h] at he
  exact (Finset.notMem_empty E he).elim

theorem order_four : weissClasses 4 0 := no_halves_of_empty order_four_enum

#print axioms order_three
#print axioms order_four

end WeissExecutableCount
