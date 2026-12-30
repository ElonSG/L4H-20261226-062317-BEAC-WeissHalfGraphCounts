import WeissNoLeaf
import WeissIsomorphism
import WeissMaskDP

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private def fourEdges (first last : Bool) : Finset (Sym2 (Fin 4)) :=
  {s(0,2), s(0,3), s(1,2), s(1,3)} ∪
    (if first then ∅ else {s(0,1)}) ∪ (if last then ∅ else {s(2,3)})

private def fourMissingAdj (first last : Bool) (u v : Fin 4) : Prop :=
  (first = true ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (last = true ∧ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

private instance (first last : Bool) : DecidableRel (fourMissingAdj first last) := by
  intro u v
  unfold fourMissingAdj
  infer_instance

private theorem four_case_adj : ∀ (first last : Bool) (u v : Fin 4),
    (graph (fourEdges first last)).Adj u v ↔ u ≠ v ∧ ¬ fourMissingAdj first last u v := by
  decide +kernel

private theorem four_cases_not_half (first last : Bool) : ¬ weissHalf (graph (fourEdges first last)) := by
  have hLoop : ∀ (b c : Bool) (e : Sym2 (Fin 4)), e ∈ fourEdges b c → ¬ e.IsDiag := by
    decide +kernel
  have hCard : ∀ b c : Bool, (fourEdges b c).card = 6 - b.toNat - c.toNat := by
    decide +kernel
  have hCount : ∀ b c : Bool,
      cachedRootCount (fourEdges b c) = (if b && c then 5 else if b || c then 14 else 38) := by
    decide +kernel
  have hExact := (cachedRootCount_eq (fourEdges first last)).symm.trans (hCount first last)
  intro h
  have hTrue := (half_iff (fourEdges first last) (hLoop first last)).mpr h
  rw [half, decide_eq_true_eq, hExact, hCard] at hTrue
  cases first <;> cases last <;> norm_num at hTrue

theorem no_half_order_four (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : ¬ weissHalf G := by
  classical
  intro hHalf
  let C := Gᶜ
  have hC : Cᶜ = G := by simp [C]
  have hDegree (v : Fin 4) : C.degree v ≤ 1 := by
    have hMin := half_degree_at_least_two (by decide : 2 < 4) G hHalf v
    change Gᶜ.degree v ≤ 1
    rw [G.degree_compl, Fintype.card_fin]
    omega
  suffices ∃ (first last : Bool) (e : Fin 4 ≃ Fin 4),
      ∀ u v, fourMissingAdj first last u v ↔ C.Adj (e u) (e v) by
    obtain ⟨first,last,e,hMissing⟩ := this
    have hIso : weissIsomorphic (graph (fourEdges first last)) G := by
      refine ⟨e, fun u v => ?_⟩
      rw [four_case_adj, hMissing u v, ← hC, C.compl_adj, e.injective.ne_iff]
    exact four_cases_not_half first last
      ((WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mpr hHalf)
  by_cases hEdge : ∃ a b, C.Adj a b
  · obtain ⟨a,b,hab⟩ := hEdge
    have hUnique {u v w : Fin 4} (hv : C.Adj u v) (hw : C.Adj u w) : v = w :=
      Finset.card_le_one_iff.mp ((C.card_neighborFinset_eq_degree u).trans_le (hDegree u))
        ((C.mem_neighborFinset u v).mpr hv) ((C.mem_neighborFinset u w).mpr hw)
    let R := (Finset.univ : Finset (Fin 4)) \ {a,b}
    have hne := C.ne_of_adj hab
    have hR : R.card = 2 := by
      unfold R
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne]
      decide
    obtain ⟨x,y,hxy,hRSet⟩ := Finset.card_eq_two.mp hR
    have hx : x ∉ ({a,b} : Finset (Fin 4)) := (Finset.mem_sdiff.mp (show x ∈ R by simp [hRSet])).2
    have hy : y ∉ ({a,b} : Finset (Fin 4)) := (Finset.mem_sdiff.mp (show y ∈ R by simp [hRSet])).2
    have hxa : x ≠ a := fun h => hx (by simp [h])
    have hxb : x ≠ b := fun h => hx (by simp [h])
    have hya : y ≠ a := fun h => hy (by simp [h])
    have hyb : y ≠ b := fun h => hy (by simp [h])
    have hax : ¬ C.Adj a x := fun h => hxb (hUnique h hab)
    have hay : ¬ C.Adj a y := fun h => hyb (hUnique h hab)
    have hbx : ¬ C.Adj b x := fun h => hxa (hUnique h hab.symm)
    have hby : ¬ C.Adj b y := fun h => hya (hUnique h hab.symm)
    let f : Fin 4 → Fin 4 := ![a,b,x,y]
    have hInjective : Function.Injective f := by
      intro i j heq
      fin_cases i <;> fin_cases j <;>
        simp [f, hne, hxa, hxb, hya, hyb, hxy,
          hne.symm, hxa.symm, hxb.symm, hya.symm, hyb.symm, hxy.symm] at heq <;> rfl
    let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ⟨hInjective, Finite.surjective_of_injective hInjective⟩
    let last := decide (C.Adj x y)
    have hLast : (last = true) = C.Adj x y := by simp [last]
    have hba := hab.symm
    have hax' : ¬ C.Adj x a := fun h => hax h.symm
    have hay' : ¬ C.Adj y a := fun h => hay h.symm
    have hbx' : ¬ C.Adj x b := fun h => hbx h.symm
    have hby' : ¬ C.Adj y b := fun h => hby h.symm
    refine ⟨true,last,e,fun i j => ?_⟩
    show fourMissingAdj true last i j ↔ C.Adj (f i) (f j)
    fin_cases i <;> fin_cases j <;>
      simp [fourMissingAdj, f, hab, hba, hax, hax', hay, hay', hbx, hbx', hby, hby', hLast]
    exact C.adj_comm x y
  · refine ⟨false,false,Equiv.refl _,fun i j => ?_⟩
    simp [fourMissingAdj, show ¬ C.Adj i j from fun h => hEdge ⟨i,j,h⟩]

#print axioms no_half_order_four

end WeissExecutableCount
