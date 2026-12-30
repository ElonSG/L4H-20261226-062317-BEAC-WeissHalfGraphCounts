import WeissHalfBounds
import WeissVertexComponents

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private theorem new_spanning_tree {n : ℕ} (E : EdgeSet n) {u v : Fin n}
    (hG : (graph E).Connected) (huv : u ≠ v) :
    ∃ F ⊆ insert s(u,v) E, s(u,v) ∈ F ∧ (graph F).Connected ∧
      ¬ (graph (F.erase s(u,v))).Connected := by
  classical
  let e := s(u,v)
  have hBig : (graph (insert e E)).Connected :=
    hG.mono (fromEdgeSet_mono (Finset.subset_insert _ _))
  have hLe : edge u v ≤ graph (insert e E) :=
    fromEdgeSet_mono (fun _ h => Finset.mem_insert.mpr (.inl (Set.mem_singleton_iff.mp h)))
  have hNot : ¬ (⊥ : SimpleGraph (Fin n)).Reachable u v := by simpa using huv
  have hAcyclic : (edge u v).IsAcyclic := by
    simpa using isAcyclic_bot.sup_edge_of_not_reachable hNot
  obtain ⟨tree,hE,hTreeBig,hTree⟩ := hBig.exists_isTree_le_of_le_of_isAcyclic hLe hAcyclic
  let F := tree.edgeSet.toFinset
  have hGraph : graph F = tree := by
    rw [graph, show (F : Set (Sym2 (Fin n))) = tree.edgeSet from Set.coe_toFinset _, fromEdgeSet_edgeSet]
  have hMem : e ∈ tree.edgeSet := by
    apply edgeSet_mono hE
    simp [e, edgeSet_edge_of_ne huv]
  refine ⟨F,?_,Set.mem_toFinset.mpr hMem, hGraph.symm ▸ hTree.connected,?_⟩
  · intro a ha
    have hh := edgeSet_mono hTreeBig (Set.mem_toFinset.mp ha)
    rw [graph, edgeSet_fromEdgeSet] at hh
    exact hh.1
  · have hErase : graph (F.erase e) = tree.deleteEdges {e} := by
      rw [graph, Finset.coe_erase, ← deleteEdges_fromEdgeSet, ← graph, hGraph]
    rw [hErase]
    intro hConn
    exact (isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hTree.isAcyclic hMem)) (hConn u v)

theorem double_connectedCount_lt_insert {n : ℕ} (E : EdgeSet n) {u v : Fin n}
    (hG : (graph E).Connected) (huv : u ≠ v) (he : s(u,v) ∉ E) :
    2 * connectedCount E < connectedCount (insert s(u,v) E) := by
  let e := s(u,v)
  let C := connectedSubsets E
  let D := C.image (insert e)
  have missing (F : EdgeSet n) (hF : F ∈ C) : e ∉ F :=
    fun h => he (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 h)
  have disjoint : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro F hF hD
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hD
    exact missing _ hF (Finset.mem_insert_self _ _)
  have hD : D.card = C.card := by
    apply Finset.card_image_of_injOn
    intro F hF K hK heq
    have hh := congrArg (fun T : EdgeSet n => T.erase e) heq
    simpa [Finset.erase_insert, missing F hF, missing K hK] using hh
  have hSub : C ∪ D ⊆ connectedSubsets (insert e E) := by
    intro F h
    rcases Finset.mem_union.mp h with hF | hF
    · obtain ⟨hFE,hFC⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hFE).trans (Finset.subset_insert _ _)),hFC⟩
    · obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨hKE,hKC⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hKE)),
        hKC.mono (fromEdgeSet_mono (Finset.subset_insert _ _))⟩
  obtain ⟨F,hF,hEF,hFC,hDrop⟩ := new_spanning_tree E hG huv
  have hExtra : F ∈ connectedSubsets (insert e E) := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hF,hFC⟩
  have hNot : F ∉ C ∪ D := by
    intro hin
    rcases Finset.mem_union.mp hin with hin | hin
    · exact missing _ hin hEF
    · obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hin
      rw [Finset.erase_insert (missing K hK)] at hDrop
      exact hDrop (Finset.mem_filter.mp hK).2
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun heq => hNot (heq ▸ hExtra)⟩)
  rw [Finset.card_union_of_disjoint disjoint, hD, ← two_mul] at hlt
  exact hlt

theorem proper_supergraph_of_half_above {n : ℕ} {E F : EdgeSet n}
    (hSub : E ⊂ F) (hLoopE : ∀ e ∈ E, ¬ e.IsDiag) (hLoopF : ∀ e ∈ F, ¬ e.IsDiag)
    (hHalf : weissHalf (graph E)) : moreThanHalf F := by
  have hNE : ¬ F ⊆ E := hSub.2
  obtain ⟨e,heF,he⟩ := Finset.not_subset.mp hNE
  apply moreThanHalf_mono (Finset.insert_subset heF hSub.le)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hUV : u ≠ v := fun huv => hLoopF _ heF (Sym2.mk_isDiag_iff.mpr huv)
    have hG := weiss_half_connected hHalf
    have hLt := double_connectedCount_lt_insert E hG hUV he
    have hEq := (half_iff E hLoopE).mpr hHalf
    simp only [half, decide_eq_true_eq] at hEq
    unfold moreThanHalf
    rw [Finset.card_insert_of_notMem he, pow_succ, ← hEq]
    omega

#print axioms proper_supergraph_of_half_above

end WeissExecutableCount
