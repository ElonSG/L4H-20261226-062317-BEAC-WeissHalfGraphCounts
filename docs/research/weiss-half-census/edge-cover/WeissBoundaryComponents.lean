import WeissPartitionCuts

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private theorem walk_crosses {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (A : Finset (Fin n)) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x ∈ A, ∃ y ∉ A, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h p ih =>
    by_cases hy : y ∈ A
    · exact ih hy hv
    · exact ⟨x,hu,y,hy,h⟩

theorem block_cuts_covered_iff_components_meet_boundary {n : ℕ}
    (V : Finset (Fin n)) (S T : Finset (Sym2 (Fin n)))
    (hOutside : ∀ e ∈ S, ∃ v ∈ e, v ∉ V)
    (hInside : ∀ e ∈ T, ∀ v ∈ e, v ∈ V) :
    blockCutsCovered V (S ∪ T) ↔
      ∀ u ∈ V, ∃ v ∈ V, (graph T).Reachable u v ∧ ∃ e ∈ S, v ∈ e := by
  classical
  constructor
  · intro hCuts u hu
    let A := V.filter ((graph T).Reachable u)
    have hA : A ⊆ V := Finset.filter_subset _ _
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu,SimpleGraph.Reachable.rfl⟩
    obtain ⟨e,he,⟨x,hxe,hx⟩,⟨y,hye,hy⟩⟩ :=
      hCuts A (Finset.mem_powerset.mpr hA) ⟨u,huA⟩
    have hxReach := (Finset.mem_filter.mp hx).2
    obtain heS | heT := Finset.mem_union.mp he
    · exact ⟨x,hA hx,hxReach,e,heS,hxe⟩
    · have hne : x ≠ y := fun h => hy (h ▸ hx)
      have hPair : e = s(x,y) := (Sym2.mem_and_mem_iff hne).mp ⟨hxe,hye⟩
      have hAdj : (graph T).Adj x y := by
        change s(x,y) ∈ T ∧ x ≠ y
        rw [← hPair]
        exact ⟨heT,hne⟩
      exact (hy (Finset.mem_filter.mpr ⟨hInside e heT y hye,hxReach.trans hAdj.reachable⟩)).elim
  · intro hComponents A hA hNonempty
    obtain ⟨u,hu⟩ := hNonempty
    have hSub := Finset.mem_powerset.mp hA
    obtain ⟨w,_,hReach,e,he,hw⟩ := hComponents u (hSub hu)
    by_cases hwA : w ∈ A
    · obtain ⟨z,hze,hz⟩ := hOutside e he
      exact ⟨e,Finset.mem_union.mpr (.inl he),⟨w,hw,hwA⟩,⟨z,hze,fun h => hz (hSub h)⟩⟩
    · obtain ⟨p⟩ := hReach
      obtain ⟨x,hx,y,hy,hxy⟩ := walk_crosses p A hu hwA
      exact ⟨s(x,y),Finset.mem_union.mpr (.inr hxy.1),
        ⟨x,Sym2.mem_iff.mpr (.inl rfl),hx⟩,⟨y,Sym2.mem_iff.mpr (.inr rfl),hy⟩⟩

#print axioms block_cuts_covered_iff_components_meet_boundary

end WeissExecutableCount
