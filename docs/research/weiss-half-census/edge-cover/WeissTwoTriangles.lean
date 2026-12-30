import WeissExecutableCount

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

abbrev IsCliqueOn (G : SimpleGraph (Fin 6)) (A : Finset (Fin 6)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v

theorem cubic_six_outside_triangle_degree
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hCube : ∀ v, G.degree v = 3)
    (A : Finset (Fin 6)) (hCard : A.card = 3) (hClique : IsCliqueOn G A)
    {u : Fin 6} (hu : u ∈ A) :
    (G.neighborFinset u \ A).card = 1 := by
  classical
  have hInside : G.neighborFinset u ∩ A = A.erase u := by
    ext v
    rw [Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨hAdj, hv⟩
      exact ⟨(G.ne_of_adj hAdj).symm, hv⟩
    · rintro ⟨hNe, hv⟩
      exact ⟨hClique u hu v hv hNe.symm, hv⟩
  have h := Finset.card_sdiff_add_card_inter (G.neighborFinset u) A
  rw [hInside, Finset.card_erase_of_mem hu, hCard,
    G.card_neighborFinset_eq_degree, hCube] at h
  omega

theorem cubic_six_complement_triangle
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hCube : ∀ v, G.degree v = 3)
    (A : Finset (Fin 6)) (hCard : A.card = 3) (hClique : IsCliqueOn G A) :
    IsCliqueOn G (Finset.univ \ A) := by
  classical
  let B := (Finset.univ : Finset (Fin 6)) \ A
  have hAB (v : Fin 6) : v ∈ B ↔ v ∉ A := by simp [B]
  have hB : B.card = 3 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hCard]
    decide
  intro x hx y hy hXY
  by_contra hNo
  have hInside (u v : Fin 6) (hu : u ∈ B) (hv : v ∈ B) (hNe : u ≠ v) (hNoAdj : ¬ G.Adj u v) :
      (G.neighborFinset u ∩ B).card ≤ 1 := by
    have hMemV : v ∈ B.erase u := Finset.mem_erase.mpr ⟨hNe.symm, hv⟩
    have hSmall : ((B.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hMemV, Finset.card_erase_of_mem hu, hB]
    rw [← hSmall]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hw
    have hAdj := (G.mem_neighborFinset u w).mp hwN
    exact Finset.mem_erase.mpr
      ⟨fun heq => hNoAdj (heq ▸ hAdj), Finset.mem_erase.mpr ⟨(G.ne_of_adj hAdj).symm, hwB⟩⟩
  let NX := G.neighborFinset x \ B
  let NY := G.neighborFinset y \ B
  have hXSize : 2 ≤ NX.card := by
    have hAdd := Finset.card_sdiff_add_card_inter (G.neighborFinset x) B
    rw [G.card_neighborFinset_eq_degree, hCube] at hAdd
    change NX.card + (G.neighborFinset x ∩ B).card = 3 at hAdd
    have hSmall := hInside x y hx hy hXY hNo
    omega
  have hYSize : 2 ≤ NY.card := by
    have hAdd := Finset.card_sdiff_add_card_inter (G.neighborFinset y) B
    rw [G.card_neighborFinset_eq_degree, hCube] at hAdd
    change NY.card + (G.neighborFinset y ∩ B).card = 3 at hAdd
    have hSmall := hInside y x hy hx hXY.symm (fun h => hNo h.symm)
    omega
  have hDisj : Disjoint NX NY := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨hxu, huB⟩ := Finset.mem_sdiff.mp hu
    have hyu := (Finset.mem_sdiff.mp hu').1
    have huA : u ∈ A := by by_contra! hNot; exact huB ((hAB u).mpr hNot)
    have hUX : x ∈ G.neighborFinset u \ A := Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset u x).mpr ((G.mem_neighborFinset x u).mp hxu).symm, (hAB x).mp hx⟩
    have hUY : y ∈ G.neighborFinset u \ A := Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset u y).mpr ((G.mem_neighborFinset y u).mp hyu).symm, (hAB y).mp hy⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
      (cubic_six_outside_triangle_degree G hCube A hCard hClique huA)
    rw [hz] at hUX hUY
    exact hXY ((Finset.mem_singleton.mp hUX).trans (Finset.mem_singleton.mp hUY).symm)
  have hSubset : NX ∪ NY ⊆ A := by
    intro u hu
    by_contra! hNot
    have huB := (hAB u).mpr hNot
    obtain hu | hu := Finset.mem_union.mp hu
    · exact (Finset.mem_sdiff.mp hu).2 huB
    · exact (Finset.mem_sdiff.mp hu).2 huB
  have hBound := Finset.card_le_card hSubset
  rw [Finset.card_union_of_disjoint hDisj, hCard] at hBound
  omega

#print axioms cubic_six_outside_triangle_degree
#print axioms cubic_six_complement_triangle

end WeissExecutableCount
