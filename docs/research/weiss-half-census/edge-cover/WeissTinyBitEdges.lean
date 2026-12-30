import WeissTemplateRelabel

open scoped Sym2

namespace WeissExecutableCount

def tinyEdgeMask (k : ℕ) (mask : ℕ) : Finset (Sym2 (Fin k)) :=
  (List.finRange k |>.flatMap fun b =>
    (List.finRange k).filterMap fun a =>
      if a.val < b.val ∧ mask.testBit (b.val*(b.val-1)/2+a.val) then some s(a,b) else none).toFinset

theorem tiny_edge_mask_has_only_simple_edges {k : ℕ} (mask : ℕ) : tinyEdgeMask k mask ⊆ edges := by
  intro e he
  unfold tinyEdgeMask at he
  simp only [List.mem_toFinset,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and] at he
  obtain ⟨b,a,ha⟩ := he
  split at ha
  · rename_i h
    obtain rfl := Option.some.inj ha
    exact edges_iff.mpr (fun hDiag => (Nat.ne_of_lt h.1)
      (congrArg Fin.val (Sym2.mk_isDiag_iff.mp hDiag)))
  · cases ha

theorem tiny_edge_mask_adj {k : ℕ} (mask : ℕ) (a b : Fin k) (hab : a.val < b.val) :
    s(a,b) ∈ tinyEdgeMask k mask ↔ mask.testBit (b.val*(b.val-1)/2+a.val) = true := by
  unfold tinyEdgeMask
  simp only [List.mem_toFinset,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨v,u,hu⟩
    split at hu
    · rename_i h
      have he := Option.some.inj hu
      obtain ⟨rfl,rfl⟩ | ⟨ha,hb⟩ := Sym2.eq_iff.mp he
      · exact h.2
      · subst u
        subst v
        exact (Nat.lt_asymm hab h.1).elim
    · cases hu
  · intro h
    exact ⟨b,a,ite_eq_left ⟨hab,h⟩⟩

def tinyEdgeIndex {k : ℕ} (a b : Fin k) : ℕ :=
  max a.val b.val * (max a.val b.val-1) / 2 + min a.val b.val

theorem tiny_edge_mask_mem {k : ℕ} (mask : ℕ) (a b : Fin k) (hab : a ≠ b) :
    s(a,b) ∈ tinyEdgeMask k mask ↔ mask.testBit (tinyEdgeIndex a b) = true := by
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hab (Fin.ext h)) with h | h
  · simpa only [tinyEdgeIndex,max_eq_right h.le,min_eq_left h.le] using tiny_edge_mask_adj mask a b h
  · rw [Sym2.eq_swap]
    simpa only [tinyEdgeIndex,max_eq_left h.le,min_eq_right h.le] using tiny_edge_mask_adj mask b a h

def tinyEdgePairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p => p.1.val < p.2.val)

private theorem tiny_edge_index_injective_five :
    ∀ p q : tinyEdgePairs 5, tinyEdgeIndex p.1.1 p.1.2 = tinyEdgeIndex q.1.1 q.1.2 → p = q := by
  decide +kernel

private theorem tiny_edge_index_injective_six :
    ∀ p q : tinyEdgePairs 6, tinyEdgeIndex p.1.1 p.1.2 = tinyEdgeIndex q.1.1 q.1.2 → p = q := by
  decide +kernel

def tinyPackEdgeBits {k : ℕ} (E : Finset (Sym2 (Fin k))) : ℕ :=
  ((tinyEdgePairs k).filter (fun p => s(p.1,p.2) ∈ E)).fold (fun a b : ℕ => a ||| b) 0
    (fun p => 2^tinyEdgeIndex p.1 p.2)

private theorem tinyEdgeBits_testBit {k : ℕ} (E : Finset (Sym2 (Fin k))) (i : ℕ) :
    (tinyPackEdgeBits E).testBit i = true ↔
      ∃ p ∈ tinyEdgePairs k, s(p.1,p.2) ∈ E ∧ tinyEdgeIndex p.1 p.2 = i := by
  let S := (tinyEdgePairs k).filter (fun p => s(p.1,p.2) ∈ E)
  change (S.fold (fun a b : ℕ => a ||| b) 0 (fun p => 2^tinyEdgeIndex p.1 p.2)).testBit i = true ↔ _
  have hFold (T : Finset (Fin k × Fin k)) :
      (T.fold (fun a b : ℕ => a ||| b) 0 (fun p => 2^tinyEdgeIndex p.1 p.2)).testBit i = true ↔
        ∃ p ∈ T, tinyEdgeIndex p.1 p.2 = i := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.fold_insert hp,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
        decide_eq_true_eq,ih]
      simp only [Finset.mem_insert]
      grind
  rw [hFold]
  simp only [S,Finset.mem_filter]
  tauto

theorem tiny_edge_masks_cover {k : ℕ} (E : Finset (Sym2 (Fin k))) (hE : E ⊆ edges)
    (hk : k = 5 ∨ k = 6) : E = tinyEdgeMask k (tinyPackEdgeBits E) := by
  have hInj : Set.InjOn (fun p : Fin k × Fin k => tinyEdgeIndex p.1 p.2) (tinyEdgePairs k) := by
    intro p hp q hq he
    rcases hk with rfl | rfl
    · exact congrArg Subtype.val (tiny_edge_index_injective_five ⟨p,hp⟩ ⟨q,hq⟩ he)
    · exact congrArg Subtype.val (tiny_edge_index_injective_six ⟨p,hp⟩ ⟨q,hq⟩ he)
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    by_cases hab : a = b
    · subst b
      exact ⟨fun h => (edges_iff.mp (hE h) (Sym2.mk_isDiag_iff.mpr rfl)).elim,
        fun h => (edges_iff.mp (tiny_edge_mask_has_only_simple_edges _ h)
          (Sym2.mk_isDiag_iff.mpr rfl)).elim⟩
    · have hAux (u v : Fin k) (huv : u.val < v.val) :
          s(u,v) ∈ E ↔ s(u,v) ∈ tinyEdgeMask k (tinyPackEdgeBits E) := by
        rw [tiny_edge_mask_mem _ u v (fun h => (Nat.ne_of_lt huv) (congrArg Fin.val h)),
          tinyEdgeBits_testBit]
        have hp : (u,v) ∈ tinyEdgePairs k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩
        constructor
        · intro h
          exact ⟨(u,v),hp,h,rfl⟩
        · rintro ⟨p,hp',hP,hEq⟩
          obtain rfl := hInj hp' hp hEq
          exact hP
      rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hab (Fin.ext h)) with h | h
      · exact hAux a b h
      · rw [Sym2.eq_swap]
        exact hAux b a h

#print axioms tiny_edge_masks_cover

theorem tiny_edge_mask_indices_bounded {k : ℕ} (E : Finset (Sym2 (Fin k)))
    (hk : k = 5 ∨ k = 6) : tinyPackEdgeBits E < 2^(k*(k-1)/2) := by
  have hFive : ∀ p : tinyEdgePairs 5, tinyEdgeIndex p.1.1 p.1.2 < 10 := by decide +kernel
  have hSix : ∀ p : tinyEdgePairs 6, tinyEdgeIndex p.1.1 p.1.2 < 15 := by decide +kernel
  have hBound (p : Fin k × Fin k) (hp : p ∈ tinyEdgePairs k) :
      tinyEdgeIndex p.1 p.2 < k*(k-1)/2 := by
    rcases hk with rfl | rfl
    · exact hFive ⟨p,hp⟩
    · exact hSix ⟨p,hp⟩
  by_contra! hLarge
  obtain ⟨i,hi,ht⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hLarge
  obtain ⟨p,hp,_,he⟩ := (tinyEdgeBits_testBit E i).mp ht
  exact (not_le_of_gt (hBound p hp)) (he.symm ▸ hi)

end WeissExecutableCount
