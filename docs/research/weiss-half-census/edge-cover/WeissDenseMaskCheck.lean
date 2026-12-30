import WeissTinyBitEdges

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def tinyCodeApply {k : ℕ} (code : ℕ) (i : Fin k) : Fin k :=
  ⟨(code / k^i.val) % k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def tinyRelabel {k : ℕ} (code : ℕ) (E : Finset (Sym2 (Fin k))) :
    Finset (Sym2 (Fin k)) := E.image (Sym2.map (tinyCodeApply code))

def denseMaskRowCheck (k edgeCount : ℕ) (reps : List ℕ) (m code r : ℕ) : Bool :=
  let E := tinyEdgeMask k m
  if E.card = edgeCount ∧ ∀ v : Fin k, (graph E).degree v ≤ 4 then
    decide (∀ a b : Fin k, tinyCodeApply code a = tinyCodeApply code b → a = b) &&
      reps.contains r && decide (tinyPackEdgeBits (tinyRelabel code E) = r)
  else true

theorem dense_mask_row_check_sound {k m code r edgeCount : ℕ} (R : List ℕ)
    (hk : k = 5 ∨ k = 6) (hM : (tinyEdgeMask k m).card = edgeCount)
    (hd : ∀ v : Fin k, (graph (tinyEdgeMask k m)).degree v ≤ 4)
    (hCheck : denseMaskRowCheck k edgeCount R m code r = true) :
    ∃ p : Equiv.Perm (Fin k), r ∈ R ∧
      tinyEdgeMask k r = (tinyEdgeMask k m).map p.toEmbedding.sym2Map := by
  classical
  let E := tinyEdgeMask k m
  unfold denseMaskRowCheck at hCheck
  rw [ite_eq_left ⟨hM,hd⟩] at hCheck
  simp only [Bool.and_eq_true] at hCheck
  obtain ⟨⟨hInj,hMem⟩,hMask⟩ := hCheck
  let f : Fin k → Fin k := tinyCodeApply code
  have hf : Function.Injective f := fun a b h => (of_decide_eq_true hInj) a b h
  let p : Equiv.Perm (Fin k) := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hImage : tinyRelabel code E = E.map p.toEmbedding.sym2Map := by
    ext e
    simp only [tinyRelabel,Finset.mem_image,Finset.mem_map]
    rfl
  have hLoop : tinyRelabel code E ⊆ edges := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    induction x using Sym2.inductionOn with
    | _ a b =>
      refine edges_iff.mpr (fun h => ?_)
      apply edges_iff.mp (tiny_edge_mask_has_only_simple_edges _ hx)
      exact Sym2.mk_isDiag_iff.mpr (hf (Sym2.mk_isDiag_iff.mp h))
  have hEqual : tinyPackEdgeBits (tinyRelabel code E) = r := of_decide_eq_true hMask
  refine ⟨p,List.contains_iff_mem.mp hMem,?_⟩
  rw [← hEqual]
  exact (tiny_edge_masks_cover (tinyRelabel code E) hLoop hk).symm.trans hImage

#print axioms dense_mask_row_check_sound

def denseMaskArrayCheck (k edgeCount start count : ℕ) (reps : List ℕ)
    (codes : Array (ℕ × ℕ)) : Bool :=
  (List.range count).all fun i =>
    let row := codes[i]?.getD (0,0)
    denseMaskRowCheck k edgeCount reps (start+i) row.1 row.2

theorem dense_mask_array_check_sound {k edgeCount start count m : ℕ} (R : List ℕ)
    (codes : Array (ℕ × ℕ)) (hk : k = 5 ∨ k = 6)
    (hM : (tinyEdgeMask k m).card = edgeCount) (hd : ∀ v : Fin k, (graph (tinyEdgeMask k m)).degree v ≤ 4)
    (hLo : start ≤ m) (hHi : m < start+count)
    (hCheck : denseMaskArrayCheck k edgeCount start count R codes = true) :
    ∃ (r : ℕ) (p : Equiv.Perm (Fin k)), r ∈ R ∧
      tinyEdgeMask k r = (tinyEdgeMask k m).map p.toEmbedding.sym2Map := by
  unfold denseMaskArrayCheck at hCheck
  let i := m-start
  let row := codes[i]?.getD (0,0)
  have hRange : i ∈ List.range count := List.mem_range.mpr (by dsimp only [i]; omega)
  have hRow : denseMaskRowCheck k edgeCount R (start+i) row.1 row.2 = true :=
    List.all_eq_true.mp hCheck i hRange
  have hm : start+i = m := by dsimp only [i]; omega
  rw [hm] at hRow
  obtain ⟨p,hRep,hMap⟩ := dense_mask_row_check_sound R hk hM hd hRow
  exact ⟨row.2,p,hRep,hMap⟩

#print axioms dense_mask_array_check_sound

end WeissExecutableCount
