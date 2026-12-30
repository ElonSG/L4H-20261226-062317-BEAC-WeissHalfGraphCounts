import WeissTwoRootComponents
import WeissExtensionConvolution

open scoped Sym2 BigOperators

namespace WeissExecutableCount


private def liftVert {n : ℕ} (S : VertexSet n) : VertexSet (n+1) := S.map Fin.castSuccEmb

private def withRoot {n : ℕ} (S : VertexSet n) : VertexSet (n+1) := insert (Fin.last n) (liftVert S)

private theorem not_last_lift {n : ℕ} (S : VertexSet n) : Fin.last n ∉ liftVert S := by
  simp [liftVert, Finset.mem_map, Fin.castSucc_ne_last]

private theorem cast_mem_lift {n : ℕ} (S : VertexSet n) (v : Fin n) :
    v.castSucc ∈ liftVert S ↔ v ∈ S :=
  Finset.mem_map' Fin.castSuccEmb

private theorem cast_mem_withRoot {n : ℕ} (S : VertexSet n) (v : Fin n) :
    v.castSucc ∈ withRoot S ↔ v ∈ S := by
  simp [withRoot, Fin.castSucc_ne_last, cast_mem_lift]

private theorem last_mem_withRoot {n : ℕ} (S : VertexSet n) : Fin.last n ∈ withRoot S := by
  simp [withRoot]

private def liftEdge (n : ℕ) : Sym2 (Fin n) ↪ Sym2 (Fin (n+1)) :=
  ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective n)⟩

private def rootEdge (n : ℕ) (u : Fin n) : Sym2 (Fin (n+1)) :=
  s(u.castSucc, Fin.last n)

private theorem rootEdge_injective (n : ℕ) : Function.Injective (rootEdge n) := by
  intro u v h
  rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩
  · exact Fin.castSucc_injective n h
  · exact (Fin.castSucc_ne_last u h).elim

private theorem lift_internal {n : ℕ} (S : VertexSet n) (E : EdgeSet n) (N : VertexSet n) :
    internal (liftVert S) (extendEdges E N) = (internal S E).map (liftEdge n) := by
  ext edge
  rw [mem_internal, Finset.mem_map]
  constructor
  · rintro ⟨hEdge,hS⟩
    rcases Finset.mem_union.mp hEdge with hOld | hNew
    · obtain ⟨e,hE,rfl⟩ := Finset.mem_map.mp hOld
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hPair : s(u.castSucc,v.castSucc) ∈ internal (liftVert S) (extendEdges E N) :=
          mem_internal.mpr ⟨hEdge, hS⟩
        obtain ⟨_,hu,hv⟩ := pair_mem_internal.mp hPair
        exact ⟨s(u,v), pair_mem_internal.mpr ⟨hE,(cast_mem_lift S u).mp hu,(cast_mem_lift S v).mp hv⟩, rfl⟩
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hNew
      exact (not_last_lift S (hS _ (Sym2.mem_iff.mpr (Or.inr rfl)))).elim
  · rintro ⟨e,he,rfl⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hE,hu,hv⟩ := pair_mem_internal.mp he
      have hEdge : s(u.castSucc,v.castSucc) ∈ extendEdges E N :=
        Finset.mem_union.mpr (.inl (Finset.mem_map.mpr ⟨s(u,v),hE,rfl⟩))
      exact mem_internal.mp (pair_mem_internal.mpr ⟨hEdge,(cast_mem_lift S u).mpr hu,(cast_mem_lift S v).mpr hv⟩)

private theorem root_internal {n : ℕ} (S : VertexSet n) (E : EdgeSet n) (N : VertexSet n) :
    internal (withRoot S) (extendEdges E N) =
      (internal S E).map (liftEdge n) ∪ (N ∩ S).image (rootEdge n) := by
  ext edge
  rw [mem_internal, Finset.mem_union]
  constructor
  · rintro ⟨hEdge,hS⟩
    rcases Finset.mem_union.mp hEdge with hOld | hNew
    · obtain ⟨e,hE,rfl⟩ := Finset.mem_map.mp hOld
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hPair : s(u.castSucc,v.castSucc) ∈ internal (withRoot S) (extendEdges E N) :=
          mem_internal.mpr ⟨hEdge, hS⟩
        obtain ⟨_,hu,hv⟩ := pair_mem_internal.mp hPair
        exact .inl <| Finset.mem_map.mpr ⟨s(u,v),
          pair_mem_internal.mpr ⟨hE,(cast_mem_withRoot S u).mp hu,(cast_mem_withRoot S v).mp hv⟩, rfl⟩
    · obtain ⟨u,hN,rfl⟩ := Finset.mem_image.mp hNew
      have hPair : rootEdge n u ∈ internal (withRoot S) (extendEdges E N) :=
        mem_internal.mpr ⟨hEdge, hS⟩
      exact .inr <| Finset.mem_image.mpr ⟨u,
        Finset.mem_inter.mpr ⟨hN,(cast_mem_withRoot S u).mp (pair_mem_internal.mp hPair).2.1⟩, rfl⟩
  · rintro (hOld | hNew)
    · obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hOld
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hE,hu,hv⟩ := pair_mem_internal.mp he
        have hEdge : s(u.castSucc,v.castSucc) ∈ extendEdges E N :=
          Finset.mem_union.mpr (.inl (Finset.mem_map.mpr ⟨s(u,v),hE,rfl⟩))
        exact mem_internal.mp (pair_mem_internal.mpr ⟨hEdge,
          (cast_mem_withRoot S u).mpr hu, (cast_mem_withRoot S v).mpr hv⟩)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hNew
      obtain ⟨huN,huS⟩ := Finset.mem_inter.mp hu
      have hEdge : rootEdge n u ∈ extendEdges E N :=
        Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨u,huN,rfl⟩))
      exact mem_internal.mp (pair_mem_internal.mpr
        ⟨hEdge,(cast_mem_withRoot S u).mpr huS,last_mem_withRoot S⟩)

private theorem old_new_disjoint {n : ℕ} (A : EdgeSet n) (B : VertexSet n) :
    Disjoint (A.map (liftEdge n)) (B.image (rootEdge n)) := by
  refine Finset.disjoint_left.mpr (fun edge hOld hNew => ?_)
  obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hOld
  obtain ⟨u,_,he⟩ := Finset.mem_image.mp hNew
  induction e using Sym2.inductionOn with
  | _ v w =>
    change s(u.castSucc,Fin.last n) = s(v.castSucc,w.castSucc) at he
    rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨_,h⟩
    · exact Fin.castSucc_ne_last w h.symm
    · exact Fin.castSucc_ne_last v h.symm

private theorem lift_internal_card {n : ℕ} (S : VertexSet n) (E : EdgeSet n) (N : VertexSet n) :
    (internal (liftVert S) (extendEdges E N)).card = (internal S E).card := by
  rw [lift_internal, Finset.card_map]

private theorem root_internal_card {n : ℕ} (S : VertexSet n) (E : EdgeSet n) (N : VertexSet n) :
    (internal (withRoot S) (extendEdges E N)).card = (internal S E).card + (N ∩ S).card := by
  rw [root_internal, Finset.card_union_of_disjoint (old_new_disjoint _ _), Finset.card_map,
    Finset.card_image_of_injective _ (rootEdge_injective _)]

private theorem lifted_inter_card {n : ℕ} (S N : VertexSet n) :
    (liftVert N ∩ liftVert S).card = (N ∩ S).card := by
  simp [liftVert, ← Finset.map_inter]

private theorem lifted_inter_root_card {n : ℕ} (S N : VertexSet n) :
    (liftVert N ∩ withRoot S).card = (N ∩ S).card := by
  suffices h : liftVert N ∩ withRoot S = liftVert N ∩ liftVert S from
    h ▸ lifted_inter_card S N
  ext u
  rcases Fin.eq_castSucc_or_eq_last u with (⟨v,rfl⟩ | rfl)
  · simp [cast_mem_lift,cast_mem_withRoot]
  · simp [not_last_lift]

def extendTwoNonadjacent {n : ℕ} (E : EdgeSet n) (X Y : VertexSet n) : EdgeSet (n+2) :=
  extendEdges (extendEdges E X) (liftVert Y)

theorem two_root_old_weight {n : ℕ} (E : EdgeSet n) (X Y S : VertexSet n) :
    oldWeight (extendTwoNonadjacent E X Y) S = parentWeight E S := by
  rw [oldWeight_lifted]
  change (2 : ℤ)^(internal (liftVert (liftVert S)) (extendTwoNonadjacent E X Y)).card =
    (2 : ℤ)^(internal S E).card
  rw [extendTwoNonadjacent, lift_internal_card, lift_internal_card]

theorem two_root_weight_X {n : ℕ} (E : EdgeSet n) (X Y S : VertexSet n) :
    weightWithX (extendTwoNonadjacent E X Y) S = parentWeight E S * 2^(S ∩ X).card := by
  have hshape : liftVert (withRoot S) = insert (Fin.last n).castSucc (liftVert (liftVert S)) := by
    simp [liftVert,withRoot]
  rw [weightWithX_lifted]
  change (2 : ℤ)^(internal (insert (Fin.last n).castSucc (liftVert (liftVert S)))
    (extendTwoNonadjacent E X Y)).card = _
  rw [← hshape, extendTwoNonadjacent, lift_internal_card, root_internal_card,
    pow_add, parentWeight, Finset.inter_comm X S]

theorem two_root_weight_Y {n : ℕ} (E : EdgeSet n) (X Y S : VertexSet n) :
    weightWithY (extendTwoNonadjacent E X Y) S = parentWeight E S * 2^(S ∩ Y).card := by
  rw [weightWithY_lifted]
  change (2 : ℤ)^(internal (withRoot (liftVert S)) (extendTwoNonadjacent E X Y)).card = _
  rw [extendTwoNonadjacent, root_internal_card, lift_internal_card,
    lifted_inter_card, pow_add, parentWeight, Finset.inter_comm Y S]

theorem two_root_weight_both {n : ℕ} (E : EdgeSet n) (X Y S : VertexSet n) :
    weightWithBoth (extendTwoNonadjacent E X Y) S =
      parentWeight E S * 2^(S ∩ X).card * 2^(S ∩ Y).card := by
  have hshape : withRoot (withRoot S) =
      insert (Fin.last n).castSucc (withRoot (liftVert S)) := by
    simp only [withRoot, liftVert, Finset.map_insert, Fin.castSuccEmb_apply]
    rw [Finset.insert_comm]
  rw [weightWithBoth_lifted]
  change (2 : ℤ)^(internal (insert (Fin.last n).castSucc (withRoot (liftVert S)))
    (extendTwoNonadjacent E X Y)).card = _
  rw [← hshape, extendTwoNonadjacent, root_internal_card, root_internal_card,
    lifted_inter_root_card, pow_add, pow_add, parentWeight,
    Finset.inter_comm X S, Finset.inter_comm Y S]

#print axioms two_root_weight_both

end WeissExecutableCount
