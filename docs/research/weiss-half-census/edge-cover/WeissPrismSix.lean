import WeissTriangleFreeCubicSix
import WeissTwoTriangles
import WeissSubcubicSix
import WeissMaskDP

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private def prismSixEdges : Finset (Sym2 (Fin 6)) :=
  {s(0,1), s(0,2), s(1,2), s(3,4), s(3,5), s(4,5), s(0,3), s(1,4), s(2,5)}

private def prismAdj : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop
  | .inl u, .inl v => u ≠ v
  | .inr u, .inr v => u ≠ v
  | .inl u, .inr v => u = v
  | .inr u, .inl v => u = v

private instance : DecidableRel prismAdj := by
  intro x y
  cases x <;> cases y <;> unfold prismAdj <;> infer_instance

private theorem prism_six_adj :
    ∀ u v : Fin 3 ⊕ Fin 3, (graph prismSixEdges).Adj (finSumFinEquiv u) (finSumFinEquiv v) ↔ prismAdj u v := by
  decide +kernel

private theorem prism_six_not_half : ¬ weissHalf (graph prismSixEdges) := by
  have hLoop : ∀ e ∈ prismSixEdges, ¬ e.IsDiag := by decide +kernel
  have hCard : prismSixEdges.card = 9 := by decide +kernel
  have hCount : cachedRootCount prismSixEdges = 198 := by decide +kernel
  rw [cachedRootCount_eq] at hCount
  intro h
  have hTrue := (half_iff prismSixEdges hLoop).mpr h
  rw [half, decide_eq_true_eq, hCount, hCard] at hTrue
  norm_num at hTrue

private theorem unique_outside_triangle_partner
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hCube : ∀ v, G.degree v = 3)
    (A : Finset (Fin 6)) (hCard : A.card = 3) (hClique : IsCliqueOn G A)
    (a : {w : Fin 6 // w ∈ A}) :
    ∃! b : {w : Fin 6 // w ∉ A}, G.Adj a.1 b.1 := by
  classical
  obtain ⟨b, hSet⟩ := Finset.card_eq_one.mp
    (cubic_six_outside_triangle_degree G hCube A hCard hClique a.2)
  have hb : b ∈ G.neighborFinset a.1 \ A := hSet.symm ▸ Finset.mem_singleton_self b
  have hbA := (Finset.mem_sdiff.mp hb).2
  refine ⟨⟨b, hbA⟩, (G.mem_neighborFinset a.1 b).mp (Finset.mem_sdiff.mp hb).1, ?_⟩
  intro k hk
  apply Subtype.ext
  have hkSet : k.1 ∈ G.neighborFinset a.1 \ A :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a.1 k.1).mpr hk, k.2⟩
  exact Finset.mem_singleton.mp (hSet ▸ hkSet)

theorem triangle_cubic_six_not_half
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hCube : ∀ w, G.degree w = 3)
    (A : Finset (Fin 6)) (hCard : A.card = 3) (hClique : IsCliqueOn G A) :
    ¬ weissHalf G := by
  classical
  let B := (Finset.univ : Finset (Fin 6)) \ A
  have hAB (v : Fin 6) : v ∈ B ↔ v ∉ A := by simp [B]
  have hB : B.card = 3 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hCard]
    decide
  have hCliqueB : IsCliqueOn G B := cubic_six_complement_triangle G hCube A hCard hClique
  let Members := {w : Fin 6 // w ∈ A}
  let Others := {w : Fin 6 // w ∉ A}
  have hCA : Fintype.card Members = 3 := (Fintype.card_coe A).trans hCard
  have hCB : Fintype.card Others = 3 := by
    change Fintype.card {w : Fin 6 // w ∉ A} = 3
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hCA]
  let partner (a : Members) : Others :=
    (unique_outside_triangle_partner G hCube A hCard hClique a).choose
  have hPartner (a : Members) : G.Adj a.1 (partner a).1 :=
    (unique_outside_triangle_partner G hCube A hCard hClique a).choose_spec.1
  have hPartnerUnique (a : Members) (b : Others) (hab : G.Adj a.1 b.1) : b = partner a :=
    (unique_outside_triangle_partner G hCube A hCard hClique a).choose_spec.2 b hab
  have hInjective : Function.Injective partner := by
    intro x y heq
    let b : Others := partner x
    have hb : b.1 ∈ B := (hAB b.1).mpr b.2
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      (cubic_six_outside_triangle_degree G hCube B hB hCliqueB hb)
    have hX : x.1 ∈ G.neighborFinset b.1 \ B := by
      apply Finset.mem_sdiff.mpr
      exact ⟨(G.mem_neighborFinset b.1 x.1).mpr (hPartner x).symm,
        fun h => ((hAB x.1).mp h) x.2⟩
    have hY : y.1 ∈ G.neighborFinset b.1 \ B := by
      apply Finset.mem_sdiff.mpr
      have hy : G.Adj y.1 b.1 := by
        change G.Adj y.1 (partner x).1
        rw [heq]
        exact hPartner y
      exact ⟨(G.mem_neighborFinset b.1 y.1).mpr hy.symm,
        fun h => ((hAB y.1).mp h) y.2⟩
    rw [hw] at hX hY
    exact Subtype.ext ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm)
  let matchEquiv : Members ≃ Others := Equiv.ofBijective partner
    ((Fintype.bijective_iff_injective_and_card partner).mpr ⟨hInjective, hCA.trans hCB.symm⟩)
  let orderA : Members ≃ Fin 3 := Fintype.equivFinOfCardEq hCA
  let orderB : Others ≃ Fin 3 := matchEquiv.symm.trans orderA
  let decompose : Members ⊕ Others ≃ Fin 6 := Equiv.sumCompl (· ∈ A)
  let order := Equiv.sumCongr orderA orderB
  have hMatch (x : Members) (y : Others) :
      G.Adj x.1 y.1 ↔ orderA x = orderB y := by
    change G.Adj x.1 y.1 ↔ orderA x = orderA (matchEquiv.symm y)
    rw [orderA.injective.eq_iff, matchEquiv.eq_symm_apply]
    change G.Adj x.1 y.1 ↔ partner x = y
    exact ⟨fun h => (hPartnerUnique x y h).symm, fun h => h ▸ hPartner x⟩
  have hRel (u v : Members ⊕ Others) :
      G.Adj (decompose u) (decompose v) ↔ prismAdj (order u) (order v) := by
    rcases u with u | u <;> rcases v with v | v
    · change G.Adj u.1 v.1 ↔ orderA u ≠ orderA v
      constructor
      · intro hAdj hEq
        exact G.ne_of_adj hAdj (congrArg Subtype.val (orderA.injective hEq))
      · intro hNe
        exact hClique u.1 u.2 v.1 v.2 (fun hEq => hNe (congrArg orderA (Subtype.ext hEq)))
    · exact hMatch u v
    · change G.Adj u.1 v.1 ↔ orderB u = orderA v
      rw [eq_comm]
      exact ⟨fun h => (hMatch v u).mp h.symm, fun h => ((hMatch v u).mpr h).symm⟩
    · change G.Adj u.1 v.1 ↔ orderB u ≠ orderB v
      constructor
      · intro hAdj hEq
        exact G.ne_of_adj hAdj (congrArg Subtype.val (orderB.injective hEq))
      · intro hNe
        exact hCliqueB u.1 ((hAB u.1).mpr u.2) v.1 ((hAB v.1).mpr v.2)
          (fun hEq => hNe (congrArg orderB (Subtype.ext hEq)))
  have hIso : weissIsomorphic G (graph prismSixEdges) := by
    refine ⟨decompose.symm.trans (order.trans finSumFinEquiv), fun x y => ?_⟩
    simp only [Equiv.trans_apply, prism_six_adj]
    simpa only [Equiv.apply_symm_apply] using hRel (decompose.symm x) (decompose.symm y)
  intro h
  exact prism_six_not_half ((WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp h)

theorem no_subcubic_half_order_six (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hSub : ∀ w, G.degree w ≤ 3) : ¬ weissHalf G := by
  classical
  intro hHalf
  have hCube := half_subcubic_order_six_is_cubic G hHalf hSub
  by_cases hTriangle : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a,b,c,hab,hbc,hca⟩ := hTriangle
    let A : Finset (Fin 6) := {a,b,c}
    have hA : A.card = 3 := by
      simp [A, G.ne_of_adj hab, G.ne_of_adj hbc, (G.ne_of_adj hca).symm]
    have hClique : IsCliqueOn G A := by
      intro u hu v hv hNe
      have huCases : u = a ∨ u = b ∨ u = c := by simpa [A] using hu
      have hvCases : v = a ∨ v = b ∨ v = c := by simpa [A] using hv
      rcases huCases with rfl | rfl | rfl <;> rcases hvCases with rfl | rfl | rfl
      · exact (hNe rfl).elim
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact (hNe rfl).elim
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact (hNe rfl).elim
    exact triangle_cubic_six_not_half G hCube A hA hClique hHalf
  · exact triangle_free_cubic_six_not_half G hCube
      (fun a b c hab hbc hca => hTriangle ⟨a,b,c,hab,hbc,hca⟩) hHalf

#print axioms triangle_cubic_six_not_half
#print axioms no_subcubic_half_order_six

end WeissExecutableCount
