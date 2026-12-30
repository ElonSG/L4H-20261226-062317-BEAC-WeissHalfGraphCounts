import WeissFiveLowGap
import WeissIsomorphism
import WeissMaskDP

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private def nearCubicFiveEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,3), s(0,4), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4)}

private def nearCubicFiveMissing : Finset (Sym2 (Fin 5)) := {s(0,1), s(0,2), s(3,4)}

private theorem near_cubic_five_adj : ∀ i j : Fin 5,
    (graph nearCubicFiveEdges).Adj i j ↔ i ≠ j ∧ ¬ (graph nearCubicFiveMissing).Adj i j := by
  decide +kernel

private theorem near_cubic_five_not_half : ¬ weissHalf (graph nearCubicFiveEdges) := by
  have hLoop : ∀ e ∈ nearCubicFiveEdges, ¬ e.IsDiag := by decide +kernel
  have hCard : nearCubicFiveEdges.card = 7 := by decide +kernel
  have hCount : cachedRootCount nearCubicFiveEdges = 52 := by decide +kernel
  rw [cachedRootCount_eq] at hCount
  intro h
  have hTrue := (half_iff nearCubicFiveEdges hLoop).mpr h
  rw [half, decide_eq_true_eq, hCount, hCard] at hTrue
  norm_num at hTrue

private theorem neighbor_singleton_of_degree_one {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n}
    (hDegree : G.degree u = 1) (hAdj : G.Adj u v) : G.neighborFinset u = {v} := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans hDegree)
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hAdj
  rw [hz] at hv
  rw [hz, Finset.mem_singleton.mp hv]

theorem no_subcubic_half_order_five (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hSub : ∀ w, G.degree w ≤ 3) : ¬ weissHalf G := by
  classical
  intro hHalf
  let A := (Finset.univ : Finset (Fin 5)).filter (fun u => G.degree u = 2)
  have hA : A.card = 1 := half_subcubic_order_five_has_one_degree_two G hHalf hSub
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hA
  have hU : G.degree u = 2 := (Finset.mem_filter.mp (show u ∈ A by simp [hu])).2
  have hOther (w : Fin 5) (hw : w ≠ u) : G.degree w = 3 := by
    have hMin := half_degree_at_least_two (by decide : 2 < 5) G hHalf w
    have hMax := hSub w
    have hNo : G.degree w ≠ 2 := fun h => hw (Finset.mem_singleton.mp (hu ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    omega
  let C := Gᶜ
  have hDegree (v : Fin 5) : C.degree v = 4 - G.degree v := by
    change Gᶜ.degree v = 4 - G.degree v
    rw [G.degree_compl, Fintype.card_fin]
  have hUDegree : C.degree u = 2 := by rw [hDegree, hU]
  have hOne (w : Fin 5) (hw : w ≠ u) : C.degree w = 1 := by rw [hDegree, hOther w hw]
  obtain ⟨a,b,hab, hNU⟩ := Finset.card_eq_two.mp ((C.card_neighborFinset_eq_degree u).trans hUDegree)
  have huaAdj : C.Adj u a := (C.mem_neighborFinset u a).mp (by simp [hNU])
  have hubAdj : C.Adj u b := (C.mem_neighborFinset u b).mp (by simp [hNU])
  have hua := C.ne_of_adj huaAdj
  have hub := C.ne_of_adj hubAdj
  have hNA : C.neighborFinset a = {u} :=
    neighbor_singleton_of_degree_one C (hOne a hua.symm) huaAdj.symm
  have hNB : C.neighborFinset b = {u} :=
    neighbor_singleton_of_degree_one C (hOne b hub.symm) hubAdj.symm
  let T : Finset (Fin 5) := {u,a,b}
  let R := (Finset.univ : Finset (Fin 5)) \ T
  have hT : T.card = 3 := by simp [T, hua, hub, hab]
  have hR : R.card = 2 := by
    rw [show R = Finset.univ \ T from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _), hT]
    decide
  obtain ⟨x,y,hxy,hRSet⟩ := Finset.card_eq_two.mp hR
  have hxT : x ∉ T := (Finset.mem_sdiff.mp (show x ∈ R by simp [hRSet])).2
  have hyT : y ∉ T := (Finset.mem_sdiff.mp (show y ∈ R by simp [hRSet])).2
  have hxu : x ≠ u := fun h => hxT (by simp [T,h])
  have hxa : x ≠ a := fun h => hxT (by simp [T,h])
  have hxb : x ≠ b := fun h => hxT (by simp [T,h])
  have hyu : y ≠ u := fun h => hyT (by simp [T,h])
  have hya : y ≠ a := fun h => hyT (by simp [T,h])
  have hyb : y ≠ b := fun h => hyT (by simp [T,h])
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp ((C.card_neighborFinset_eq_degree x).trans (hOne x hxu))
  have hXZ : C.Adj x z := (C.mem_neighborFinset x z).mp (by simp [hz])
  have hzR : z ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzT => ?_⟩
    have hCases : z = u ∨ z = a ∨ z = b := by simpa [T] using hzT
    rcases hCases with hzu | hza | hzb
    · have hxN := (C.mem_neighborFinset u x).mpr (hzu ▸ hXZ.symm)
      simp [hNU, hxa, hxb] at hxN
    · have hxN := (C.mem_neighborFinset a x).mpr (hza ▸ hXZ.symm)
      simp [hNA, hxu] at hxN
    · have hxN := (C.mem_neighborFinset b x).mpr (hzb ▸ hXZ.symm)
      simp [hNB, hxu] at hxN
  have hzY : z = y := by
    have hCases : z = x ∨ z = y := by simpa [hRSet] using hzR
    exact hCases.resolve_left (C.ne_of_adj hXZ).symm
  have hNX : C.neighborFinset x = {y} := hzY ▸ hz
  have hNY : C.neighborFinset y = {x} :=
    neighbor_singleton_of_degree_one C (hOne y hyu) (show C.Adj x y from hzY ▸ hXZ).symm
  let f : Fin 5 → Fin 5 := ![u,a,b,x,y]
  have hInjective : Function.Injective f := by
    intro i j heq
    fin_cases i <;> fin_cases j <;>
      simp [f, hua, hub, hab, hxu, hxa, hxb, hyu, hya, hyb, hxy,
        hua.symm, hub.symm, hab.symm, hxu.symm, hxa.symm, hxb.symm,
        hyu.symm, hya.symm, hyb.symm, hxy.symm] at heq <;> rfl
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f ⟨hInjective, Finite.surjective_of_injective hInjective⟩
  have hRowU (j) : C.Adj u j ↔ j = a ∨ j = b := by
    rw [← C.mem_neighborFinset u j, hNU]
    simp
  have hRowA (j) : C.Adj a j ↔ j = u := by
    rw [← C.mem_neighborFinset a j, hNA]
    simp
  have hRowB (j) : C.Adj b j ↔ j = u := by
    rw [← C.mem_neighborFinset b j, hNB]
    simp
  have hRowX (j) : C.Adj x j ↔ j = y := by
    rw [← C.mem_neighborFinset x j, hNX]
    simp
  have hRowY (j) : C.Adj y j ↔ j = x := by
    rw [← C.mem_neighborFinset y j, hNY]
    simp
  have hMissing (i j : Fin 5) :
      (graph nearCubicFiveMissing).Adj i j ↔ C.Adj (e i) (e j) := by
    show (graph nearCubicFiveMissing).Adj i j ↔ C.Adj (f i) (f j)
    fin_cases i <;> fin_cases j <;>
      simp [f, nearCubicFiveMissing, graph, SimpleGraph.fromEdgeSet,
        hRowU, hRowA, hRowB, hRowX, hRowY, hab, hxu, hxa, hxb, hyu, hya, hyb,
        hua.symm, hub.symm, hab.symm, hxu.symm, hxa.symm, hxb.symm,
        hyu.symm, hya.symm, hyb.symm]
  have hC : Cᶜ = G := by simp [C]
  have hIso : weissIsomorphic (graph nearCubicFiveEdges) G := by
    refine ⟨e, fun i j => ?_⟩
    rw [near_cubic_five_adj, hMissing i j, ← hC, C.compl_adj, e.injective.ne_iff]
  exact near_cubic_five_not_half ((WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mpr hHalf)

#print axioms no_subcubic_half_order_five

end WeissExecutableCount
