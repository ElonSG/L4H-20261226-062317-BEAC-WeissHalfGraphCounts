import WeissCycleWindow

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

theorem mem_template_path_iff {n : ℕ} (a b : Fin n) :
    s(a,b) ∈ templatePathEdges n ↔ a.val+1 = b.val ∨ b.val+1 = a.val := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    by_cases hNext : i.val+1 < n
    · rw [dite_eq_left hNext,Finset.mem_singleton,Sym2.eq_iff] at hi
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hi
      · exact .inl rfl
      · exact .inr rfl
    · rw [dite_eq_right hNext] at hi
      exact (Finset.notMem_empty _ hi).elim
  · rintro (h | h)
    · have hNext : a.val+1 < n := h.symm ▸ b.isLt
      apply Finset.mem_biUnion.mpr
      refine ⟨a,Finset.mem_univ _,?_⟩
      rw [dite_eq_left hNext,Finset.mem_singleton,Sym2.eq_iff]
      exact .inl ⟨rfl,Fin.ext h.symm⟩
    · have hNext : b.val+1 < n := h.symm ▸ a.isLt
      apply Finset.mem_biUnion.mpr
      refine ⟨b,Finset.mem_univ _,?_⟩
      rw [dite_eq_left hNext,Finset.mem_singleton,Sym2.eq_iff]
      exact .inr ⟨Fin.ext h.symm,rfl⟩

theorem template_path_edges_card {n : ℕ} : (templatePathEdges n).card = n-1 := by
  classical
  let f (i : Fin (n-1)) : Sym2 (Fin n) := s(⟨i.val,by omega⟩,⟨i.val+1,by omega⟩)
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    change s((⟨a.val,by omega⟩ : Fin n),⟨a.val+1,by omega⟩) =
      s((⟨b.val,by omega⟩ : Fin n),⟨b.val+1,by omega⟩) at h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact congrArg (fun k : Fin n => k.val) h₁
    · have hA := congrArg (fun k : Fin n => k.val) h₁
      have hB := congrArg (fun k : Fin n => k.val) h₂
      change a.val = b.val+1 at hA
      change a.val+1 = b.val at hB
      omega
  let e : Fin (n-1) ↪ Sym2 (Fin n) := ⟨f,hf⟩
  have hEq : templatePathEdges n = Finset.univ.map e := by
    ext x
    induction x using Sym2.inductionOn with
    | _ a b =>
      rw [mem_template_path_iff,Finset.mem_map]
      constructor
      · rintro (h | h)
        · refine ⟨⟨a.val,by omega⟩,Finset.mem_univ _,?_⟩
          exact Sym2.eq_iff.mpr (.inl ⟨rfl,Fin.ext h⟩)
        · refine ⟨⟨b.val,by omega⟩,Finset.mem_univ _,?_⟩
          exact Sym2.eq_iff.mpr (.inr ⟨rfl,Fin.ext h⟩)
      · rintro ⟨u,_,hu⟩
        change s((⟨u.val,by omega⟩ : Fin n),⟨u.val+1,by omega⟩) = s(a,b) at hu
        rcases Sym2.eq_iff.mp hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact .inl rfl
        · exact .inr rfl
  rw [hEq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem path_has_chord_of_extra_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (Fin n)) (hNd : l.Nodup)
    (hMore : l.length-1 < (G.comap (listVertexEmbedding l hNd)).edgeFinset.card) :
    hasForwardChord G l := by
  classical
  by_contra hNo
  have hSub : (G.comap (listVertexEmbedding l hNd)).edgeFinset ⊆ templatePathEdges l.length := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hAdj := (G.comap (listVertexEmbedding l hNd)).mem_edgeFinset.mp he
      refine (mem_template_path_iff a b).mpr ?_
      have hNe : a.val ≠ b.val := fun h => (G.comap (listVertexEmbedding l hNd)).irrefl
        (Fin.ext h ▸ hAdj)
      by_contra! hDiff
      apply hNo
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · exact ⟨a.val,b.val,b.isLt,by omega,hAdj⟩
      · exact ⟨b.val,a.val,a.isLt,by omega,hAdj.symm⟩
  have hCard := Finset.card_le_card hSub
  rw [template_path_edges_card] at hCard
  omega

theorem path_extra_edge_of_chord {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (Fin n)) (hNd : l.Nodup) (hPath : followsPath G l) (hChord : hasForwardChord G l) :
    l.length-1 < (G.comap (listVertexEmbedding l hNd)).edgeFinset.card := by
  classical
  obtain ⟨a,b,hb,hab,hAdj⟩ := hChord
  let x : Fin l.length := ⟨a,by omega⟩
  let y : Fin l.length := ⟨b,hb⟩
  have he : s(x,y) ∉ templatePathEdges l.length := by
    rw [mem_template_path_iff]
    change ¬ (a+1 = b ∨ b+1 = a)
    omega
  have hSub : insert s(x,y) (templatePathEdges l.length) ⊆
      (G.comap (listVertexEmbedding l hNd)).edgeFinset := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨(G.comap (listVertexEmbedding l hNd)).mem_edgeFinset.mpr hAdj,
      templatePathEdges_subset_of_list G l hNd hPath⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem he,template_path_edges_card] at hCard
  omega

#print axioms path_has_chord_of_extra_edge
#print axioms path_extra_edge_of_chord

end WeissExecutableCount
