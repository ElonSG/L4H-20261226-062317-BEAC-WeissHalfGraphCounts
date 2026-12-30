import WeissSubsetConvolution
import WeissRootComponentCount
import WeissExtensionCertificate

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

private theorem rooted_difference {n : ℕ} (S T : VertexSet n) :
    withRoot S \ withRoot T = liftVert (S \ T) := by
  ext v
  rcases Fin.eq_castSucc_or_eq_last v with (⟨u,rfl⟩ | rfl)
  · simp only [Finset.mem_sdiff, cast_mem_withRoot, cast_mem_lift]
  · simp [last_mem_withRoot, not_last_lift]

private theorem rooted_subsets {n : ℕ} (S : VertexSet n) :
    rootSubsets (withRoot S) (Fin.last n) = S.powerset.image withRoot := by
  classical
  ext U
  rw [rootSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hUS,hR⟩
    let T := S.filter (fun v => v.castSucc ∈ U)
    refine ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    ext v
    rcases Fin.eq_castSucc_or_eq_last v with (⟨u,rfl⟩ | rfl)
    · simp only [cast_mem_withRoot, T, Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(cast_mem_withRoot S u).mp (hUS h),h⟩⟩
    · simpa only [last_mem_withRoot, true_iff] using hR
  · rintro ⟨T,hT,rfl⟩
    refine ⟨?_, last_mem_withRoot T⟩
    intro v hv
    rcases Fin.eq_castSucc_or_eq_last v with (⟨u,rfl⟩ | rfl)
    · exact (cast_mem_withRoot S u).mpr (Finset.mem_powerset.mp hT ((cast_mem_withRoot T u).mp hv))
    · exact last_mem_withRoot S

private theorem withRoot_injective {n : ℕ} : Function.Injective (@withRoot n) := by
  intro S T h
  ext u
  rw [← cast_mem_withRoot, h, cast_mem_withRoot]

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

theorem extendEdges_card {n : ℕ} (E : EdgeSet n) (N : VertexSet n) :
    (extendEdges E N).card = E.card + N.card := by
  change (E.map (liftEdge n) ∪ N.image (rootEdge n)).card = _
  rw [Finset.card_union_of_disjoint (old_new_disjoint _ _), Finset.card_map,
    Finset.card_image_of_injective _ (rootEdge_injective _)]

def parentWeight {n : ℕ} (E : EdgeSet n) (S : VertexSet n) : ℤ := 2 ^ (internal S E).card

private def extensionWeight {n : ℕ} (E : EdgeSet n) (N S : VertexSet n) : ℤ :=
  parentWeight E S * 2 ^ (S ∩ N).card

private def rootConnected {n : ℕ} (E : EdgeSet n) (N S : VertexSet n) : ℤ :=
  connectedCountOn (withRoot S) (extendEdges E N)

theorem extension_convolution {n : ℕ} (E : EdgeSet n) (N : VertexSet n) :
    subsetConvolution (rootConnected E N) (parentWeight E) = extensionWeight E N := by
  funext S
  have h := component_count_sum (extendEdges E N) (last_mem_withRoot S)
  rw [rooted_subsets, Finset.sum_image] at h
  · simp only [rooted_difference, lift_internal, Finset.card_map] at h
    rw [root_internal, Finset.card_union_of_disjoint (old_new_disjoint _ _), Finset.card_map,
      Finset.card_image_of_injective _ (rootEdge_injective _), Nat.pow_add] at h
    simpa only [subsetConvolution, rootConnected, parentWeight, extensionWeight,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.inter_comm N S] using
      congrArg (fun k : ℕ => (k : ℤ)) h.symm
  · exact fun a _ b _ he => withRoot_injective he

theorem connected_extensions_via_inverse {n : ℕ} (E : EdgeSet n) (N : VertexSet n)
    (inverse : VertexSet n → ℤ)
    (hInverse : subsetConvolution (parentWeight E) inverse = subsetDelta) :
    (connectedCount (extendEdges E N) : ℤ) =
      ∑ S ∈ (Finset.univ : VertexSet n).powerset,
        parentWeight E S * 2 ^ (S ∩ N).card * inverse (Finset.univ \ S) := by
  have h := congrArg (fun f : VertexSet n → ℤ => f Finset.univ)
    (subsetConvolution_cancel _ _ _ _ (extension_convolution E N) hInverse)
  have hRoot : withRoot (Finset.univ : VertexSet n) = Finset.univ := by
    ext x
    rcases Fin.eq_castSucc_or_eq_last x with (⟨u,rfl⟩ | rfl)
    · simp only [cast_mem_withRoot, Finset.mem_univ]
    · simp only [last_mem_withRoot, Finset.mem_univ]
  simpa only [rootConnected, hRoot, connectedCountOn_univ, subsetConvolution, extensionWeight] using h

#print axioms connected_extensions_via_inverse

end WeissExecutableCount
