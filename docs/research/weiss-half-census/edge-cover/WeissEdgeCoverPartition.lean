import WeissDisjointFactorBound
import WeissExecutableCount

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

def blockInsideEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ V)

def blockOutsideEdges {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) : Finset (Sym2 (Fin n)) :=
  (G.edgeFinset \ U.biUnion (fun j => blockInsideEdges G (vertices j))).filter
    (fun e => ∃ v ∈ e, v ∈ vertices i)

noncomputable def blockCoverFactor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (S T : Finset (Sym2 (Fin n))) : ℝ≥0 :=
  ∏ v ∈ V, nonisolationIndicator ((S ∪ T) ∩ G.incidenceFinset v)

theorem edge_cover_sum_le_partition_product {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n))
    (hCover : U.biUnion vertices = Finset.univ)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) :
    (∑ W ∈ G.edgeFinset.powerset, ∏ v : Fin n, nonisolationIndicator (W ∩ G.incidenceFinset v)) ≤
      ∏ i ∈ U, NNReal.sqrt (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
        (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockCoverFactor G (vertices i) S T)^2) := by
  classical
  let inside := fun i => blockInsideEdges G (vertices i)
  let outside := blockOutsideEdges G U vertices
  let hidden := U.biUnion inside
  let A := G.edgeFinset \ hidden
  let f := fun i => blockCoverFactor G (vertices i)
  have hUnique {i j : I} {v : Fin n} (hi : i ∈ U) (hj : j ∈ U)
      (hvi : v ∈ vertices i) (hvj : v ∈ vertices j) : i = j := by
    by_contra hNe
    exact Finset.disjoint_left.mp (hPairwise hi hj hNe) hvi hvj
  have hOwner (v : Fin n) : ∃ i ∈ U, v ∈ vertices i := by
    apply Finset.mem_biUnion.mp
    rw [hCover]
    exact Finset.mem_univ v
  have hHidden : hidden ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i, hi, heIn⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp heIn).1
  have hEdges : A ∪ hidden = G.edgeFinset := Finset.sdiff_union_of_subset hHidden
  have hApart : Disjoint A hidden := by
    exact Finset.disjoint_left.mpr (fun _ he hh => (Finset.mem_sdiff.mp he).2 hh)
  have hInside : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (inside i) (inside j) := by
    intro i hi j hj hNe
    apply Finset.disjoint_left.mpr
    intro e hei hej
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hu : u ∈ s(u,v) := Sym2.mem_iff.mpr (.inl rfl)
      have hui := (Finset.mem_filter.mp hei).2 u hu
      have huj := (Finset.mem_filter.mp hej).2 u hu
      exact hNe (hUnique hi hj hui huj)
  have hSub (i : I) (_ : i ∈ U) : outside i ⊆ A := Finset.filter_subset _ _
  have hTwo (e : Sym2 (Fin n)) (he : e ∈ A) :
      ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ∀ w ∈ U, e ∈ outside w ↔ w = i ∨ w = j := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hiGraph, hiNotHidden⟩ := Finset.mem_sdiff.mp he
      obtain ⟨i, hi, hui⟩ := hOwner u
      obtain ⟨j, hj, hvj⟩ := hOwner v
      refine ⟨i, hi, j, hj, ?_, fun w hw => ?_⟩
      · intro hEq
        apply hiNotHidden
        refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hiGraph, ?_⟩⟩
        intro x hx
        obtain rfl | rfl := Sym2.mem_iff.mp hx
        · exact hui
        · exact hEq.symm ▸ hvj
      · constructor
        · intro hMem
          obtain ⟨x, hx, hxw⟩ := (Finset.mem_filter.mp hMem).2
          obtain rfl | rfl := Sym2.mem_iff.mp hx
          · exact .inl (hUnique hw hi hxw hui)
          · exact .inr (hUnique hw hj hxw hvj)
        · rintro (rfl | rfl)
          · exact Finset.mem_filter.mpr ⟨he, ⟨u, Sym2.mem_iff.mpr (.inl rfl), hui⟩⟩
          · exact Finset.mem_filter.mpr ⟨he, ⟨v, Sym2.mem_iff.mpr (.inr rfl), hvj⟩⟩
  have hProjection (W : Finset (Sym2 (Fin n))) (i : I) (hi : i ∈ U)
      (v : Fin n) (hv : v ∈ vertices i) :
      ((W ∩ outside i) ∪ (W ∩ inside i)) ∩ G.incidenceFinset v = W ∩ G.incidenceFinset v := by
    ext e
    rw [G.incidenceFinset_eq_filter]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hW, _⟩ | ⟨hW, _⟩, heGraph, hvEdge⟩ <;> exact ⟨hW, heGraph, hvEdge⟩
    · rintro ⟨hW, heGraph, hvEdge⟩
      refine ⟨?_, heGraph, hvEdge⟩
      by_cases heHidden : e ∈ hidden
      · obtain ⟨j, hj, heJ⟩ := Finset.mem_biUnion.mp heHidden
        have hvJ := (Finset.mem_filter.mp heJ).2 v hvEdge
        have hij := hUnique hi hj hv hvJ
        exact .inr ⟨hW, hij.symm ▸ heJ⟩
      · exact .inl ⟨hW, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨heGraph, heHidden⟩, ⟨v, hvEdge, hv⟩⟩⟩
  have hProduct (W : Finset (Sym2 (Fin n))) :
      (∏ v : Fin n, nonisolationIndicator (W ∩ G.incidenceFinset v)) =
        ∏ i ∈ U, f i (W ∩ outside i) (W ∩ inside i) := by
    rw [← hCover, Finset.prod_biUnion hPairwise]
    apply Finset.prod_congr rfl
    intro i hi
    unfold f blockCoverFactor
    apply Finset.prod_congr rfl
    intro v hv
    rw [hProjection W i hi v hv]
  simp_rw [hProduct]
  rw [← hEdges]
  exact sum_prod_le_sqrt_after_private_coordinates U A inside outside f hApart hInside hSub hTwo

#print axioms edge_cover_sum_le_partition_product

end WeissExecutableCount
