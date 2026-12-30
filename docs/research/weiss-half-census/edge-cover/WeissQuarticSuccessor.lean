import WeissQuarticOrientation

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

theorem quartic_has_successor_permutation {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ p : Equiv.Perm (Fin n), ∀ v, G.Adj v (p v) ∧ p (p v) ≠ v := by
  classical
  obtain ⟨orient,hTail⟩ := quartic_edge_equiv_endpoint_slots G hReg
  let edge (v w : Fin n) (h : G.Adj v w) : G.edgeFinset := ⟨s(v,w),G.mem_edgeFinset.mpr h⟩
  let arc (v w : Fin n) := ∃ h : G.Adj v w, (orient (edge v w h)).1 = v
  have hBoth (v w : Fin n) : G.Adj v w ↔ arc v w ∨ arc w v := by
    constructor
    · intro h
      have ht := hTail (edge v w h)
      change (orient (edge v w h)).1 ∈ s(v,w) at ht
      rcases Sym2.mem_iff.mp ht with a | b
      · exact .inl ⟨h,a⟩
      · have he : edge v w h = edge w v h.symm := Subtype.ext Sym2.eq_swap
        exact .inr ⟨h.symm,(congrArg (fun e => (orient e).1) he).symm.trans b⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩)
      · exact h
      · exact h.symm
  have hAnti {v w : Fin n} (hv : arc v w) (hw : arc w v) : False := by
    obtain ⟨h,a⟩ := hv
    obtain ⟨h',b⟩ := hw
    have he : edge v w h = edge w v h' := Subtype.ext Sym2.eq_swap
    exact G.ne_of_adj h (a.symm.trans ((congrArg (fun e => (orient e).1) he).trans b))
  let out (v : Fin n) := Finset.univ.filter (arc v)
  let incoming (w : Fin n) := Finset.univ.filter (fun v => arc v w)
  have hOutCard (v : Fin n) : (out v).card = 2 := by
    let adj (w : Fin n) (hw : w ∈ out v) :=
      ((Finset.mem_filter.mp hw).2 : arc v w).choose
    let slot (w : Fin n) (hw : w ∈ out v) := (orient (edge v w (adj w hw))).2
    calc
      _ = (Finset.univ : Finset (Fin 2)).card := by
        refine Finset.card_bij slot (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hs
          have hA := ((Finset.mem_filter.mp ha).2 : arc v a).choose_spec
          have hB := ((Finset.mem_filter.mp hb).2 : arc v b).choose_spec
          have he : edge v a (adj a ha) = edge v b (adj b hb) :=
            orient.injective (Prod.ext (hA.trans hB.symm) hs)
          have hSame : s(v,a) = s(v,b) := congrArg Subtype.val he
          have ha' : a ∈ s(v,b) := by rw [← hSame]; exact Sym2.mem_mk_right v a
          exact (Sym2.mem_iff.mp ha').resolve_left (G.ne_of_adj (adj a ha)).symm
        · intro i hi
          let e := orient.symm (v,i)
          have hSlot : orient e = (v,i) := orient.apply_symm_apply (v,i)
          have hv : v ∈ (e : Sym2 (Fin n)) := by simpa only [hSlot] using hTail e
          obtain ⟨w,hw⟩ := hv
          have hwMem : s(v,w) ∈ G.edgeFinset := by rw [← hw]; exact e.property
          have hwAdj : G.Adj v w := G.mem_edgeFinset.mp hwMem
          have he : edge v w hwAdj = e := Subtype.ext hw.symm
          have hwArc : arc v w := ⟨hwAdj,congrArg Prod.fst ((congrArg orient he).trans hSlot)⟩
          let hwOut : w ∈ out v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwArc⟩
          refine ⟨w,hwOut,?_⟩
          have he' : edge v w (adj w hwOut) = e := Subtype.ext hw.symm
          exact congrArg Prod.snd ((congrArg orient he').trans hSlot)
      _ = _ := by decide
  have hInCard (v : Fin n) : (incoming v).card = 2 := by
    have hUnion : out v ∪ incoming v = G.neighborFinset v := by
      ext w
      simp only [out,incoming,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
        G.mem_neighborFinset]
      exact (hBoth v w).symm
    have hDisj : Disjoint (out v) (incoming v) := Finset.disjoint_left.mpr (fun _ ho hi =>
      hAnti (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2)
    have h := congrArg Finset.card hUnion
    rw [Finset.card_union_of_disjoint hDisj,hOutCard,G.card_neighborFinset_eq_degree,hReg] at h
    omega
  have hHall (A : Finset (Fin n)) : A.card ≤ (A.biUnion out).card := by
    let B := A.biUnion out
    have hLow (v : Fin n) (hv : v ∈ A) : (2 : ℕ) ≤ (B.bipartiteAbove arc v).card := by
      calc
        2 = (out v).card := (hOutCard v).symm
        _ ≤ _ := Finset.card_le_card fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp hw).2⟩
    have hHigh (w : Fin n) (_ : w ∈ B) : (A.bipartiteBelow arc w).card ≤ (2 : ℕ) := by
      calc
        _ ≤ (incoming w).card := Finset.card_le_card fun v hv =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
        _ = 2 := hInCard w
    have hCount := Finset.card_nsmul_le_card_nsmul arc (s := A) (t := B) hLow hHigh
    change A.card * 2 ≤ B.card * 2 at hCount
    change A.card ≤ B.card
    omega
  obtain ⟨f,hf,hsucc⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective out).mp hHall
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hArc (v) : arc v (p v) := (Finset.mem_filter.mp (hsucc v)).2
  refine ⟨p,fun v => ⟨(hArc v).choose,?_⟩⟩
  intro h
  have hReverse : arc (p v) v := by simpa only [h] using hArc (p v)
  exact hAnti (hArc v) hReverse

#print axioms quartic_has_successor_permutation

end WeissExecutableCount
