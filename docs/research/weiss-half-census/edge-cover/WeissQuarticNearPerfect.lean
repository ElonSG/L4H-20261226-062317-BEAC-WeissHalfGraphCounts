import WeissQuarticTutte

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private def universalAdj {V : Type*} (G : SimpleGraph V) : Option V → Option V → Prop
  | none, none => False
  | some a, some b => G.Adj a b
  | _, _ => True

private def withUniversal {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj := universalAdj G
  symm := by
    constructor
    intro u v h
    cases u with
    | none => cases v <;> exact h
    | some u =>
      cases v with
      | none => exact h
      | some v => exact (show G.Adj u v from h).symm
  loopless := by
    constructor
    intro v
    cases v <;> simp [universalAdj]

private theorem deleted_top_adj_iff {V : Type*} (G : SimpleGraph V) (S : Set V)
    (x y : ((⊤ : G.Subgraph).deleteVerts S).verts) :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Adj x y ↔ G.Adj x y := by
  change ((⊤ : G.Subgraph).deleteVerts S).Adj x y ↔ _
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨x.property.1,x.property.2,y.property.1,y.property.2,h⟩⟩

private def deleteUniversalIso {V : Type*} (G : SimpleGraph V) (S : Set (Option V))
    (hNone : none ∈ S) :
    ((⊤ : (withUniversal G).Subgraph).deleteVerts S).coe ≃g
      ((⊤ : G.Subgraph).deleteVerts (Option.some ⁻¹' S)).coe := by
  let D := (⊤ : (withUniversal G).Subgraph).deleteVerts S
  let R := (⊤ : G.Subgraph).deleteVerts (Option.some ⁻¹' S)
  let forget : D.verts → R.verts
    | ⟨none,h⟩ => False.elim (h.2 hNone)
    | ⟨some v,h⟩ => ⟨v,⟨by trivial,h.2⟩⟩
  let attach (v : R.verts) : D.verts := ⟨some v.1,⟨by trivial,v.property.2⟩⟩
  refine {toFun := forget, invFun := attach, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_}
  · intro v
    obtain ⟨v,hv⟩ := v
    cases v with
    | none => exact (hv.2 hNone).elim
    | some v => rfl
  · intro v
    rfl
  · intro x y
    rw [deleted_top_adj_iff,deleted_top_adj_iff]
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    cases x with
    | none => exact (hx.2 hNone).elim
    | some x =>
      cases y with
      | none => exact (hy.2 hNone).elim
      | some y => rfl

private theorem odd_components_ncard_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  let e := iso.connectedComponentEquiv
  have hCard (c : G.ConnectedComponent) : (e c).supp.ncard = c.supp.ncard := by
    simpa only [Nat.card_coe_set_eq] using
      (Nat.card_congr (ConnectedComponent.isoEquivSupp iso c)).symm
  have hImage : e '' G.oddComponents = H.oddComponents := by
    ext d
    constructor
    · rintro ⟨c,hc,rfl⟩
      change Odd (e c).supp.ncard
      rw [hCard]
      exact hc
    · intro hd
      obtain ⟨c,rfl⟩ := e.surjective d
      refine ⟨c,?_,rfl⟩
      change Odd c.supp.ncard
      rw [← hCard]
      exact hd
  rw [← hImage,Set.ncard_image_of_injective _ e.injective]

private theorem option_set_ncard_of_none {V : Type*} [Finite V]
    (S : Set (Option V)) (hNone : none ∈ S) : S.ncard = (Option.some ⁻¹' S).ncard + 1 := by
  have hSet : S = insert none (Option.some '' (Option.some ⁻¹' S)) := by
    ext v
    cases v <;> simp [hNone]
  calc
    _ = (insert none (Option.some '' (Option.some ⁻¹' S))).ncard := congrArg Set.ncard hSet
    _ = _ := by rw [Set.ncard_insert_of_notMem (by simp),Set.ncard_image_of_injective _ (Option.some_injective V)]

private theorem degree_four_connected_odd_augmented_perfect_matching {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n + 2 * (∑ v : Fin n, (4-G.degree v)) < 27) (hOdd : Odd n) (hConn : G.Connected) :
    ∃ M : (withUniversal G).Subgraph, M.IsPerfectMatching := by
  classical
  apply (SimpleGraph.tutte (G := withUniversal G)).mpr
  intro S hViol
  let D := (⊤ : (withUniversal G).Subgraph).deleteVerts S
  let q := D.coe.oddComponents.ncard
  change S.ncard < q at hViol
  by_cases hNone : none ∈ S
  · let T := Option.some ⁻¹' S
    let R := (⊤ : G.Subgraph).deleteVerts T
    have hQ : q = R.coe.oddComponents.ncard :=
      odd_components_ncard_iso (deleteUniversalIso G S hNone)
    have hSet : S.ncard = T.ncard + 1 := option_set_ncard_of_none S hNone
    have hParity : Odd q ↔ Odd (n - T.ncard) := by
      rw [hQ,odd_ncard_oddComponents R.coe,deleted_vertex_card,Nat.card_fin]
    have hTBound : T.ncard ≤ n := by
      rw [Set.ncard_eq_toFinset_card']
      simpa using Finset.card_le_univ T.toFinset
    have hGap : T.ncard + 3 ≤ q := by
      simp only [Nat.odd_iff] at hParity hOdd
      omega
    by_cases hT : T.Nonempty
    · have hBudget := degree_four_odd_components_budget G hMax hConn T hT
      change 9*R.coe.oddComponents.ncard ≤ n + 7*T.ncard + 2 * ∑ v : Fin n, (4-G.degree v) at hBudget
      omega
    · have hEmpty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      have hR : R.coe.Connected := by
        change ((⊤ : G.Subgraph).deleteVerts T).coe.Connected
        rw [hEmpty]
        exact connected_delete_no_vertices G hConn
      have hFew := odd_components_ncard_le_one_of_connected R.coe hR
      simp only [hEmpty,Set.ncard_empty] at hGap
      omega
  · have hD : D.coe.Connected := by
      apply (SimpleGraph.connected_iff_exists_forall_reachable D.coe).mpr
      let apex : D.verts := ⟨none,⟨by trivial,hNone⟩⟩
      refine ⟨apex,fun w => ?_⟩
      obtain ⟨w,hw⟩ := w
      cases w with
      | none => exact Reachable.rfl
      | some w =>
        apply Adj.reachable
        exact (deleted_top_adj_iff (withUniversal G) S apex ⟨some w,hw⟩).mpr trivial
    have hFew : q ≤ 1 := odd_components_ncard_le_one_of_connected D.coe hD
    have hZero : S.ncard = 0 := by omega
    have hQOdd : Odd q := by
      have hQ : q = 1 := by omega
      rw [hQ]
      decide
    have hEvenCount :
        Nat.card ((⊤ : (withUniversal G).Subgraph).deleteVerts S).verts = n+1 := by
      rw [deleted_vertex_card,hZero,Nat.sub_zero]
      simp [Nat.card_eq_fintype_card]
    have hCon := (odd_ncard_oddComponents D.coe).mp hQOdd
    change Odd (Nat.card ((⊤ : (withUniversal G).Subgraph).deleteVerts S).verts) at hCon
    rw [hEvenCount] at hCon
    simp only [Nat.odd_iff] at hCon hOdd
    omega

theorem degree_four_connected_odd_near_perfect_matching {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n + 2 * (∑ v : Fin n, (4-G.degree v)) < 27) (hOdd : Odd n) (hConn : G.Connected) :
    ∃ F : G.Subgraph, F.IsMatching ∧ F.verts.ncard = n-1 := by
  classical
  obtain ⟨M,hM⟩ := degree_four_connected_odd_augmented_perfect_matching G hMax hSmall hOdd hConn
  obtain ⟨w,hW,_⟩ := Subgraph.isPerfectMatching_iff.mp hM none
  cases w with
  | none => exact ((withUniversal G).irrefl (M.adj_sub hW)).elim
  | some u =>
    let F : G.Subgraph :=
      { verts := {v | v ≠ u}
        Adj := fun a b => M.Adj (some a) (some b)
        adj_sub := fun h => M.adj_sub h
        edge_vert := by
          intro a b h hEq
          subst a
          have hEq : (none : Option (Fin n)) = some b := hM.1.eq_of_adj_left hW.symm h
          cases hEq
        symm := ⟨by intro a b h; exact Subgraph.Adj.symm h⟩ }
    refine ⟨F,?_,?_⟩
    · intro v hv
      obtain ⟨x,hx,hUnique⟩ := Subgraph.isPerfectMatching_iff.mp hM (some v)
      cases x with
      | none =>
        have hEq := hM.1.eq_of_adj_right hW.symm hx
        exact (hv (Option.some.inj hEq.symm)).elim
      | some w =>
        exact ⟨w,hx,fun k hk => Option.some.inj (hUnique _ hk)⟩
    · change ({u}ᶜ : Set (Fin n)).ncard = n-1
      rw [Set.ncard_compl]
      simp

theorem quartic_connected_odd_small_near_perfect_matching {n : ℕ}
    (hn : n < 27) (hOdd : Odd n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hReg : ∀ v, G.degree v = 4) (hConn : G.Connected) :
    ∃ F : G.Subgraph, F.IsMatching ∧ F.verts.ncard = n-1 :=
  degree_four_connected_odd_near_perfect_matching G (fun v => le_of_eq (hReg v))
    (by simpa [hReg] using hn) hOdd hConn

#print axioms degree_four_connected_odd_near_perfect_matching
#print axioms quartic_connected_odd_small_near_perfect_matching

private theorem delete_connected_if_universal_remains {V : Type*} (G : SimpleGraph V)
    (S : Set (Option V)) (hNone : none ∉ S) :
    ((⊤ : (withUniversal G).Subgraph).deleteVerts S).coe.Connected := by
  let D := (⊤ : (withUniversal G).Subgraph).deleteVerts S
  apply (SimpleGraph.connected_iff_exists_forall_reachable D.coe).mpr
  let apex : D.verts := ⟨none,⟨by trivial,hNone⟩⟩
  refine ⟨apex,fun w => ?_⟩
  obtain ⟨w,hw⟩ := w
  cases w with
  | none => exact Reachable.rfl
  | some w =>
    apply Adj.reachable
    exact (deleted_top_adj_iff (withUniversal G) S apex ⟨some w,hw⟩).mpr trivial

private theorem no_tutte_violator_of_even_connected_delete {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hEven : Even (Nat.card V))
    (hConn : ((⊤ : G.Subgraph).deleteVerts S).coe.Connected) :
    ¬ G.IsTutteViolator S := by
  intro hViol
  let D := (⊤ : G.Subgraph).deleteVerts S
  let q := D.coe.oddComponents.ncard
  change S.ncard < q at hViol
  have hFew : q ≤ 1 := odd_components_ncard_le_one_of_connected D.coe hConn
  have hZero : S.ncard = 0 := by omega
  have hOne : q = 1 := by omega
  have hOdd : Odd q := hOne.symm ▸ (by decide : Odd 1)
  have hCon := (odd_ncard_oddComponents D.coe).mp hOdd
  change Odd (Nat.card D.verts) at hCon
  rw [deleted_vertex_card,hZero,Nat.sub_zero] at hCon
  simp only [Nat.odd_iff,Nat.even_iff] at hCon hEven
  omega

private theorem degree_four_even_augmented_perfect_matching {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n+2 * (∑ v : Fin n, (4-G.degree v)) < 38)
    (hEven : Even n) (hConn : G.Connected) :
    ∃ M : (withUniversal (withUniversal G)).Subgraph, M.IsPerfectMatching := by
  classical
  let H := withUniversal (withUniversal G)
  have hEvenH : Even (Nat.card (Option (Option (Fin n)))) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]
    simp only [Nat.even_iff] at hEven ⊢
    omega
  apply (SimpleGraph.tutte (G := H)).mpr
  intro S
  by_cases hOuter : none ∈ S
  · let T := Option.some ⁻¹' S
    let D := (⊤ : H.Subgraph).deleteVerts S
    let q := D.coe.oddComponents.ncard
    let K := (⊤ : (withUniversal G).Subgraph).deleteVerts T
    have hIso := deleteUniversalIso (withUniversal G) S hOuter
    by_cases hInner : none ∈ T
    · intro hViol
      let U := Option.some ⁻¹' T
      let R := (⊤ : G.Subgraph).deleteVerts U
      have hQ : q = R.coe.oddComponents.ncard :=
        (odd_components_ncard_iso hIso).trans
          (odd_components_ncard_iso (deleteUniversalIso G T hInner))
      have hSet : S.ncard = U.ncard+2 := by
        rw [option_set_ncard_of_none S hOuter,option_set_ncard_of_none T hInner]
      change S.ncard < q at hViol
      have hParity : Odd q ↔ Odd (n-U.ncard) := by
        rw [hQ,odd_ncard_oddComponents R.coe,deleted_vertex_card,Nat.card_fin]
      have hUBound : U.ncard ≤ n := by
        rw [Set.ncard_eq_toFinset_card']
        simpa using Finset.card_le_univ U.toFinset
      have hGap : U.ncard+4 ≤ q := by
        simp only [Nat.odd_iff,Nat.even_iff] at hParity hEven
        omega
      by_cases hU : U.Nonempty
      · have hBudget := degree_four_odd_components_budget G hMax hConn U hU
        change 9*R.coe.oddComponents.ncard ≤ n+7*U.ncard+
          2 * (∑ v : Fin n, (4-G.degree v)) at hBudget
        have hPos : 0 < U.ncard := (Set.ncard_pos (s := U)).mpr hU
        omega
      · have hEmpty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
        have hR : R.coe.Connected := by
          change ((⊤ : G.Subgraph).deleteVerts U).coe.Connected
          rw [hEmpty]
          exact connected_delete_no_vertices G hConn
        have hFew := odd_components_ncard_le_one_of_connected R.coe hR
        omega
    · have hK : K.coe.Connected := delete_connected_if_universal_remains G T hInner
      exact no_tutte_violator_of_even_connected_delete H S hEvenH
        ((SimpleGraph.Iso.connected_iff hIso).mpr hK)
  · exact no_tutte_violator_of_even_connected_delete H S hEvenH
      (delete_connected_if_universal_remains (withUniversal G) S hOuter)

theorem degree_four_even_matching_misses_at_most_two {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n+2 * (∑ v : Fin n, (4-G.degree v)) < 38)
    (hEven : Even n) (hConn : G.Connected) :
    ∃ F : G.Subgraph, F.IsMatching ∧ n-2 ≤ F.verts.ncard := by
  classical
  obtain ⟨M,hM⟩ := degree_four_even_augmented_perfect_matching G hMax hSmall hEven hConn
  let embed (v : Fin n) : Option (Option (Fin n)) := some (some v)
  let F : G.Subgraph :=
    { verts := {v | ∃ w, M.Adj (embed v) (embed w)}
      Adj := fun a b => M.Adj (embed a) (embed b)
      adj_sub := fun h => M.adj_sub h
      edge_vert := fun h => ⟨_,h⟩
      symm := ⟨by intro a b h; exact Subgraph.Adj.symm h⟩ }
  refine ⟨F,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw⟩ := hv
    exact ⟨w,hw,fun x hx => Option.some.inj (Option.some.inj (hM.1.eq_of_adj_left hx hw))⟩
  let partner (v : Fin n) := (Subgraph.isPerfectMatching_iff.mp hM (embed v)).exists.choose
  have hAdj (v : Fin n) : M.Adj (embed v) (partner v) :=
    (Subgraph.isPerfectMatching_iff.mp hM (embed v)).exists.choose_spec
  have hInj : Function.Injective partner := by
    intro v w hEq
    have a : M.Adj (partner w) (embed v) := hEq ▸ (hAdj v).symm
    exact Option.some.inj (Option.some.inj (hM.1.eq_of_adj_left a (hAdj w).symm))
  have hBad : partner '' F.vertsᶜ ⊆ {none,some none} := by
    rintro _ ⟨v,hv,rfl⟩
    cases h : partner v with
    | none => simp
    | some x =>
      cases x with
      | none => simp
      | some w =>
        exact (hv ⟨w,by simpa only [h,embed] using hAdj v⟩).elim
  have hCard : F.vertsᶜ.ncard ≤ 2 := by
    rw [← Set.ncard_image_of_injective _ hInj]
    exact (Set.ncard_le_ncard hBad).trans_eq (Set.ncard_pair (by simp))
  rw [Set.ncard_compl,Nat.card_fin] at hCard
  omega

#print axioms degree_four_even_matching_misses_at_most_two

private theorem degree_four_three_augmented_perfect_matching {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n+2 * (∑ v : Fin n, (4-G.degree v)) < 47)
    (hOdd : Odd n) (hConn : G.Connected) :
    ∃ M : (withUniversal (withUniversal (withUniversal G))).Subgraph, M.IsPerfectMatching := by
  classical
  let H := withUniversal (withUniversal (withUniversal G))
  have hEvenH : Even (Nat.card (Option (Option (Option (Fin n))))) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]
    simp only [Nat.even_iff,Nat.odd_iff] at hOdd ⊢
    omega
  apply (SimpleGraph.tutte (G := H)).mpr
  intro S
  by_cases hOuter : none ∈ S
  · let T := Option.some ⁻¹' S
    let D := (⊤ : H.Subgraph).deleteVerts S
    let q := D.coe.oddComponents.ncard
    have hIso := deleteUniversalIso (withUniversal (withUniversal G)) S hOuter
    by_cases hMiddle : none ∈ T
    · let R := Option.some ⁻¹' T
      have hIso₂ := deleteUniversalIso (withUniversal G) T hMiddle
      by_cases hInner : none ∈ R
      · intro hViol
        let C := Option.some ⁻¹' R
        let F := (⊤ : G.Subgraph).deleteVerts C
        have hQ : q = F.coe.oddComponents.ncard :=
          odd_components_ncard_iso (hIso.trans (hIso₂.trans (deleteUniversalIso G R hInner)))
        have hSet : S.ncard = C.ncard+3 := by
          rw [option_set_ncard_of_none S hOuter,option_set_ncard_of_none T hMiddle,
            option_set_ncard_of_none R hInner]
        change S.ncard < q at hViol
        have hParity : Odd q ↔ Odd (n-C.ncard) := by
          rw [hQ,odd_ncard_oddComponents F.coe,deleted_vertex_card,Nat.card_fin]
        have hCard : C.ncard ≤ n := by
          rw [Set.ncard_eq_toFinset_card']
          simpa using Finset.card_le_univ C.toFinset
        have hGap : C.ncard+5 ≤ q := by
          simp only [Nat.odd_iff] at hParity hOdd
          omega
        by_cases hC : C.Nonempty
        · have hBudget := degree_four_odd_components_budget G hMax hConn C hC
          change 9*F.coe.oddComponents.ncard ≤ n+7*C.ncard+
            2 * (∑ v : Fin n, (4-G.degree v)) at hBudget
          have hPos : 0 < C.ncard := (Set.ncard_pos (s := C)).mpr hC
          omega
        · have hEmpty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
          have hF : F.coe.Connected := by
            change ((⊤ : G.Subgraph).deleteVerts C).coe.Connected
            rw [hEmpty]
            exact connected_delete_no_vertices G hConn
          have hFew := odd_components_ncard_le_one_of_connected F.coe hF
          omega
      · exact no_tutte_violator_of_even_connected_delete H S hEvenH
          ((SimpleGraph.Iso.connected_iff (hIso.trans hIso₂)).mpr
            (delete_connected_if_universal_remains G R hInner))
    · exact no_tutte_violator_of_even_connected_delete H S hEvenH
        (hIso.connected_iff.mpr (delete_connected_if_universal_remains (withUniversal G) T hMiddle))
  · exact no_tutte_violator_of_even_connected_delete H S hEvenH
      (delete_connected_if_universal_remains (withUniversal (withUniversal G)) S hOuter)

theorem degree_four_odd_matching_misses_at_most_three {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n+2 * (∑ v : Fin n, (4-G.degree v)) < 47)
    (hOdd : Odd n) (hConn : G.Connected) :
    ∃ F : G.Subgraph, F.IsMatching ∧ n-3 ≤ F.verts.ncard := by
  classical
  obtain ⟨M,hM⟩ := degree_four_three_augmented_perfect_matching G hMax hSmall hOdd hConn
  let embed (v : Fin n) : Option (Option (Option (Fin n))) := some (some (some v))
  have hInj : Function.Injective embed := fun _ _ h => Option.some.inj (Option.some.inj (Option.some.inj h))
  let F : G.Subgraph :=
    { verts := {v | ∃ w, M.Adj (embed v) (embed w)}
      Adj := fun a b => M.Adj (embed a) (embed b)
      adj_sub := fun h => M.adj_sub h
      edge_vert := fun h => ⟨_,h⟩
      symm := ⟨by intro a b h; exact Subgraph.Adj.symm h⟩ }
  refine ⟨F,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw⟩ := hv
    exact ⟨w,hw,fun x hx => hInj (hM.1.eq_of_adj_left hx hw)⟩
  let partner (v : Fin n) := (Subgraph.isPerfectMatching_iff.mp hM (embed v)).exists.choose
  have hAdj (v : Fin n) : M.Adj (embed v) (partner v) :=
    (Subgraph.isPerfectMatching_iff.mp hM (embed v)).exists.choose_spec
  have hInjective : Function.Injective partner := by
    intro v w hEq
    have a : M.Adj (partner w) (embed v) := hEq ▸ (hAdj v).symm
    exact hInj (hM.1.eq_of_adj_left a (hAdj w).symm)
  let extra : Set (Option (Option (Option (Fin n)))) := {none,some none,some (some none)}
  have hBad : partner '' F.vertsᶜ ⊆ extra := by
    rintro _ ⟨v,hv,rfl⟩
    cases h : partner v with
    | none => simp [extra]
    | some x =>
      cases x with
      | none => simp [extra]
      | some x =>
        cases x with
        | none => simp [extra]
        | some w => exact (hv ⟨w,by simpa only [h,embed] using hAdj v⟩).elim
  have hSize : extra.ncard = 3 := by
    have hPair : ({some none,some (some none)} : Set (Option (Option (Option (Fin n))))).ncard = 2 :=
      Set.ncard_pair (by simp)
    have hNone : none ∉ ({some none,some (some none)} : Set (Option (Option (Option (Fin n))))) := by simp
    change (insert none ({some none,some (some none)} : Set (Option (Option (Option (Fin n)))))).ncard = 3
    rw [Set.ncard_insert_of_notMem hNone,hPair]
  have hCard : F.vertsᶜ.ncard ≤ 3 := by
    rw [← Set.ncard_image_of_injective _ hInjective]
    exact (Set.ncard_le_ncard hBad).trans_eq hSize
  rw [Set.ncard_compl,Nat.card_fin] at hCard
  omega

#print axioms degree_four_odd_matching_misses_at_most_three

end WeissExecutableCount
