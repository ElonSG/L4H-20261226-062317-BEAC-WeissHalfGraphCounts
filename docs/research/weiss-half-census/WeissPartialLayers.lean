import WeissExtensionCertificate
import WeissHalfMonotone

open scoped Sym2

namespace WeissExecutableCount

def moreThanHalfFast {n : ℕ} (E : Finset (Sym2 (Fin n))) : Bool :=
  decide (2 ^ E.card < 2 * connectedCountFast E)

theorem moreThanHalfFast_iff {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    moreThanHalfFast E = true ↔ moreThanHalf E := by
  simp [moreThanHalfFast, moreThanHalf, connectedCountFast_eq]

def checkNotHalf {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (lower : Option (Finset (Sym2 (Fin n)))) : Bool :=
  match lower with
  | none => !halfFast E
  | some F => decide (F ⊆ E) && moreThanHalfFast F

theorem checkNotHalf_sound {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (lower : Option (Finset (Sym2 (Fin n))))
    (h : checkNotHalf E lower = true) (hE : E ⊆ edges) : ¬ weissHalf (graph E) := by
  have hd (e : Sym2 (Fin n)) (he : e ∈ E) := edges_iff.mp (hE he)
  cases lower with
  | none =>
    simp only [checkNotHalf, Bool.not_eq_true'] at h
    intro hGraph
    have ht := (half_iff E hd).mpr hGraph
    rw [← halfFast_eq, h] at ht
    contradiction
  | some F =>
    simp only [checkNotHalf, Bool.and_eq_true, decide_eq_true_eq, moreThanHalfFast_iff] at h
    exact moreThanHalf_not_half (moreThanHalf_mono h.1 h.2) hd

theorem no_halves_of_list_cover_cert {n : ℕ} (R : EdgeSets n)
    (hCover : coverGraphs R) (lower : Finset (Sym2 (Fin n)) → Option (Finset (Sym2 (Fin n))))
    (hEdges : R.all (fun E => decide (E ⊆ edges)) = true)
    (hHalf : ∀ E ∈ R, checkNotHalf E (lower E) = true) : weissClasses n 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro G hG
  obtain ⟨E, he, hIso⟩ := hCover G
  have hE := of_decide_eq_true (List.all_eq_true.mp hEdges E he)
  have hF := (WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp hG
  exact (checkNotHalf_sound E (lower E) (hHalf E he) hE hF).elim

theorem no_halves_of_list_cover_zipped {n : ℕ}
    (rows : List (Finset (Sym2 (Fin n)) × Option (Finset (Sym2 (Fin n)))))
    (hCover : coverGraphs (rows.map Prod.fst))
    (hEdges : rows.all (fun row => decide (row.1 ⊆ edges)) = true)
    (hHalf : rows.all (fun row => checkNotHalf row.1 row.2) = true) : weissClasses n 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro G hG
  obtain ⟨E, he, hIso⟩ := hCover G
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp he
  have hE := of_decide_eq_true (List.all_eq_true.mp hEdges row hr)
  have hF := (WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp hG
  exact (checkNotHalf_sound row.1 row.2 (List.all_eq_true.mp hHalf row hr) hE hF).elim

end WeissExecutableCount
