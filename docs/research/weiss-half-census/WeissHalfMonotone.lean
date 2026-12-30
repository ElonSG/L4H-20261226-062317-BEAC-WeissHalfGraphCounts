import WeissFastConnectivity

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private theorem mem_connectedSubsets {n : ℕ} {E F : Finset (Sym2 (Fin n))} :
    F ∈ connectedSubsets E ↔ F ⊆ E ∧ (graph F).Connected := by
  simp [connectedSubsets]

theorem double_connectedCount_le_insert {n : ℕ} (E : Finset (Sym2 (Fin n)))
    {e : Sym2 (Fin n)} (he : e ∉ E) :
    2 * connectedCount E ≤ connectedCount (insert e E) := by
  let C := connectedSubsets E
  let C' := C.image (insert e)
  have hMissing : ∀ F ∈ C, e ∉ F := fun F hF h => he ((mem_connectedSubsets.mp hF).1 h)
  have hDisj : Disjoint C C' := by
    apply Finset.disjoint_left.mpr
    intro F hF hF'
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hF'
    exact hMissing _ hF (Finset.mem_insert_self _ _)
  have hCard : C'.card = C.card := by
    apply Finset.card_image_of_injOn
    intro F hF K hK heq
    have h := congrArg (fun T : Finset (Sym2 (Fin n)) => T.erase e) heq
    simpa [Finset.erase_insert, hMissing F hF, hMissing K hK] using h
  have hLe : C ∪ C' ⊆ connectedSubsets (insert e E) := by
    intro F h
    rcases Finset.mem_union.mp h with hF | hF
    · have hg := mem_connectedSubsets.mp hF
      exact mem_connectedSubsets.mpr ⟨hg.1.trans (Finset.subset_insert _ _), hg.2⟩
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hF
      have hg := mem_connectedSubsets.mp hK
      refine mem_connectedSubsets.mpr ⟨Finset.insert_subset_insert _ hg.1, hg.2.mono ?_⟩
      exact fromEdgeSet_mono (Finset.subset_insert _ _)
  have h := Finset.card_le_card hLe
  rw [Finset.card_union_of_disjoint hDisj, hCard, ← two_mul] at h
  exact h

def moreThanHalf {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  2 ^ E.card < 2 * connectedCount E

theorem moreThanHalf_insert {n : ℕ} {E : Finset (Sym2 (Fin n))} (e : Sym2 (Fin n))
    (h : moreThanHalf E) : moreThanHalf (insert e E) := by
  by_cases he : e ∈ E
  · simpa [Finset.insert_eq_of_mem he]
  · have hh := double_connectedCount_le_insert E he
    unfold moreThanHalf at h ⊢
    rw [Finset.card_insert_of_notMem he, pow_succ]
    omega

theorem moreThanHalf_mono {n : ℕ} {E F : Finset (Sym2 (Fin n))} (hSub : E ⊆ F)
    (h : moreThanHalf E) : moreThanHalf F := by
  have aux (T : Finset (Sym2 (Fin n))) : moreThanHalf (E ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simpa using h
    | insert e T _ ih =>
      rw [Finset.union_insert]
      exact moreThanHalf_insert e ih
  have hEq : E ∪ (F \ E) = F := Finset.union_sdiff_of_subset hSub
  rw [← hEq]
  exact aux (F \ E)

theorem moreThanHalf_not_half {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (h : moreThanHalf E) (hE : ∀ e ∈ E, ¬ e.IsDiag) : ¬ weissHalf (graph E) := by
  intro hg
  have hh := (half_iff E hE).mpr hg
  rw [half, decide_eq_true_eq] at hh
  unfold moreThanHalf at h
  omega

#print axioms moreThanHalf_mono

end WeissExecutableCount
