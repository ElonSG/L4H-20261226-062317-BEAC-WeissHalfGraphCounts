import WeissEdgeCoverPartition
import WeissPartitionBoundary

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem block_inside_empty_of_singleton {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : blockInsideEdges G {v} = ∅ := by
  ext e
  constructor
  · intro h
    obtain ⟨he, hSub⟩ := Finset.mem_filter.mp h
    apply False.elim
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hx : x = v := Finset.mem_singleton.mp (hSub x (Sym2.mem_iff.mpr (.inl rfl)))
      have hy : y = v := Finset.mem_singleton.mp (hSub y (Sym2.mem_iff.mpr (.inr rfl)))
      exact G.ne_of_adj (G.mem_edgeFinset.mp he) (hx.trans hy.symm)
  · simp

private theorem block_inside_eq_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (hAdj : G.Adj u v) :
    blockInsideEdges G {u,v} = {s(u,v)} := by
  ext e
  constructor
  · intro h
    obtain ⟨he, hSub⟩ := Finset.mem_filter.mp h
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hNe := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have hx := hSub x (Sym2.mem_iff.mpr (.inl rfl))
      have hy := hSub y (Sym2.mem_iff.mpr (.inr rfl))
      obtain hxu | hxv := Finset.mem_insert.mp hx <;> obtain hyu | hyv := Finset.mem_insert.mp hy
      · exact (hNe (hxu.trans hyu.symm)).elim
      · simp [hxu, Finset.mem_singleton.mp hyv]
      · simp [Finset.mem_singleton.mp hxv, hyu]
      · exact (hNe ((Finset.mem_singleton.mp hxv).trans (Finset.mem_singleton.mp hyv).symm)).elim
  · intro h
    rw [Finset.mem_singleton.mp h]
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hAdj, fun x hx => by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Sym2.mem_iff.mp hx)⟩

private theorem block_outside_eq_sdiff {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) (hi : i ∈ U)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) :
    blockOutsideEdges G U vertices i =
      (G.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ vertices i)) \
        blockInsideEdges G (vertices i) := by
  ext e
  simp only [blockOutsideEdges, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨he, hHidden⟩, hTouch⟩
    exact ⟨⟨he, hTouch⟩, fun h => hHidden (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩
  · rintro ⟨⟨he, v, hvEdge, hvI⟩, hNotInside⟩
    refine ⟨⟨he, ?_⟩, ⟨v, hvEdge, hvI⟩⟩
    intro hHidden
    obtain ⟨j, hj, hJ⟩ := Finset.mem_biUnion.mp hHidden
    have hvJ := (Finset.mem_filter.mp hJ).2 v hvEdge
    have hij : i = j := by
      by_contra hNe
      exact Finset.disjoint_left.mp (hPairwise hi hj hNe) hvI hvJ
    exact hNotInside (hij.symm ▸ hJ)

theorem singleton_block_cover_sq_sum {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) (hi : i ∈ U)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) {v : Fin n}
    (hBlock : vertices i = {v}) :
    (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
      (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockCoverFactor G (vertices i) S T)^2) =
        (((2^G.degree v - 1 : ℕ)) : ℝ≥0) := by
  classical
  rw [block_outside_eq_sdiff G U vertices i hi hPairwise, hBlock, block_inside_empty_of_singleton,
    Finset.sdiff_empty]
  have hFilter : G.edgeFinset.filter (fun e => ∃ w ∈ e, w ∈ ({v} : Finset (Fin n))) =
      G.edgeFinset.filter (fun e => v ∈ e) := by
    ext e
    simp
  rw [hFilter, ← G.incidenceFinset_eq_filter]
  have hTerm (S : Finset (Sym2 (Fin n))) (hS : S ∈ (G.incidenceFinset v).powerset) :
      (∑ T ∈ (∅ : Finset (Sym2 (Fin n))).powerset, blockCoverFactor G {v} S T) =
        nonisolationIndicator S := by
    simp [blockCoverFactor, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]
  rw [Finset.sum_congr rfl (fun S hS => congrArg (fun z : ℝ≥0 => z ^ 2) (hTerm S hS))]
  have hChoices : (G.incidenceFinset v).powerset.filter Finset.Nonempty =
      (G.incidenceFinset v).powerset.erase ∅ := by
    ext T
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  simp only [nonisolationIndicator, apply_ite (fun z : ℝ≥0 => z ^ 2), one_pow, zero_pow
      (by decide : 2 ≠ 0), Finset.sum_boole, hChoices,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    G.card_incidenceFinset_eq_degree v]

private theorem adjacent_block_cover_identity {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) (hi : i ∈ U)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) {u v : Fin n}
    (hAdj : G.Adj u v) (hBlock : vertices i = {u,v}) :
    let e := s(u,v)
    let left := (G.incidenceFinset u).erase e
    let right := (G.incidenceFinset v).erase e
    blockOutsideEdges G U vertices i = left ∪ right ∧
      Disjoint left right ∧ left.card = G.degree u - 1 ∧ right.card = G.degree v - 1 ∧
      ∀ S ∈ (left ∪ right).powerset,
        (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockCoverFactor G (vertices i) S T) =
          mergeCoverFactor left right S := by
  classical
  let e := s(u,v)
  let left := (G.incidenceFinset u).erase e
  let right := (G.incidenceFinset v).erase e
  have hNe := G.ne_of_adj hAdj
  have heGraph : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr hAdj
  have heU : e ∈ G.incidenceFinset u := by
    rw [G.incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨heGraph, Sym2.mem_iff.mpr (.inl rfl)⟩
  have heV : e ∈ G.incidenceFinset v := by
    rw [G.incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨heGraph, Sym2.mem_iff.mpr (.inr rfl)⟩
  have hOut : blockOutsideEdges G U vertices i = left ∪ right := by
    rw [block_outside_eq_sdiff G U vertices i hi hPairwise, hBlock, block_inside_eq_of_adj G hAdj]
    ext a
    simp only [left, right, e, G.incidenceFinset_eq_filter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨⟨ha, w, hw, rfl | rfl⟩, hNe'⟩
      · exact .inl ⟨hNe', ha, hw⟩
      · exact .inr ⟨hNe', ha, hw⟩
    · rintro (⟨hNe', ha, hu⟩ | ⟨hNe', ha, hv⟩)
      · exact ⟨⟨ha, u, hu, .inl rfl⟩, hNe'⟩
      · exact ⟨⟨ha, v, hv, .inr rfl⟩, hNe'⟩
  have hDisj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hne, haU⟩ := Finset.mem_erase.mp ha
    have haV := (Finset.mem_erase.mp hb).2
    rw [G.incidenceFinset_eq_filter] at haU haV
    exact hne ((Sym2.mem_and_mem_iff hNe).mp
      ⟨(Finset.mem_filter.mp haU).2, (Finset.mem_filter.mp haV).2⟩)
  have hT (S : Finset (Sym2 (Fin n))) (hS : S ∈ (left ∪ right).powerset) :
      (∑ T ∈ ({e} : Finset (Sym2 (Fin n))).powerset, blockCoverFactor G {u,v} S T) =
        mergeCoverFactor left right S := by
    have heS : e ∉ S := fun he =>
      (show e ∉ left ∪ right by simp [left, right]) (Finset.mem_powerset.mp hS he)
    have hEU : (insert e S ∩ G.incidenceFinset u).Nonempty :=
      ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, heU⟩⟩
    have hEV : (insert e S ∩ G.incidenceFinset v).Nonempty :=
      ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, heV⟩⟩
    have hIntersect (I : Finset (Sym2 (Fin n))) : S ∩ I.erase e = S ∩ I := by
      ext a
      by_cases hEq : a = e <;> simp [hEq, heS]
    rw [show ({e} : Finset (Sym2 (Fin n))) = insert e ∅ by rfl,
      Finset.sum_powerset_insert (Finset.notMem_empty e)]
    simp [blockCoverFactor, Finset.prod_pair hNe, nonisolationIndicator, hEU, hEV,
      mergeCoverFactor, left, right, hIntersect, add_comm]
  have hCardLeft : left.card = G.degree u - 1 := by
    simp [left, Finset.card_erase_of_mem heU, G.card_incidenceFinset_eq_degree u]
  have hCardRight : right.card = G.degree v - 1 := by
    simp [right, Finset.card_erase_of_mem heV, G.card_incidenceFinset_eq_degree v]
  refine ⟨hOut, hDisj, hCardLeft, hCardRight, ?_⟩
  intro S hS
  rw [hBlock, block_inside_eq_of_adj G hAdj]
  exact hT S hS

theorem adjacent_block_cover_sq_sum_le {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) (hi : i ∈ U)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) {u v : Fin n} (hAdj : G.Adj u v)
    (hBlock : vertices i = {u,v}) :
    (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
      (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockCoverFactor G (vertices i) S T)^2) ≤
        (mergeCoverSquaredBound (G.degree u - 1) (G.degree v - 1) : ℝ≥0) := by
  obtain ⟨hOut, hDisj, hLeft, hRight, hSum⟩ :=
    adjacent_block_cover_identity G U vertices i hi hPairwise hAdj hBlock
  rw [hOut, Finset.sum_congr rfl (fun S hS => congrArg (fun z : ℝ≥0 => z ^ 2) (hSum S hS))]
  simpa only [hLeft, hRight] using merge_cover_factor_sq_sum_le_sizes _ _ hDisj

theorem adjacent_block_boundary_sq_sum_le {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) (hi : i ∈ U)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) {u v : Fin n} (hAdj : G.Adj u v)
    (hBlock : vertices i = {u,v}) :
    (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
      (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockBoundaryCoverFactor G (vertices i) S T)^2) ≤
        (mergeCoverSquaredBound (G.degree u - 1) (G.degree v - 1) : ℝ≥0) - 1 := by
  obtain ⟨hOut, hDisj, hLeft, hRight, hSum⟩ :=
    adjacent_block_cover_identity G U vertices i hi hPairwise hAdj hBlock
  rw [hOut]
  let left := (G.incidenceFinset u).erase s(u,v)
  let right := (G.incidenceFinset v).erase s(u,v)
  calc
    _ = ∑ S ∈ (left ∪ right).powerset, boundaryMergeCoverFactor left right S ^ 2 := by
      apply Finset.sum_congr rfl
      intro S hS
      apply congrArg (fun z : ℝ≥0 => z ^ 2)
      by_cases hS' : S.Nonempty
      · simpa only [blockBoundaryCoverFactor, boundaryMergeCoverFactor, ite_eq_left hS'] using hSum S hS
      · simp [blockBoundaryCoverFactor, boundaryMergeCoverFactor, hS']
    _ ≤ _ := by
      have hL : left.card = G.degree u - 1 := hLeft
      have hR : right.card = G.degree v - 1 := hRight
      simpa only [hL, hR] using boundary_merge_sum_sq_le left right hDisj

theorem singleton_block_boundary_sq_sum {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (vertices : I → Finset (Fin n)) (i : I) (hi : i ∈ U)
    (hPairwise : Set.PairwiseDisjoint (↑U : Set I) vertices) {v : Fin n}
    (hBlock : vertices i = {v}) :
    (∑ S ∈ (blockOutsideEdges G U vertices i).powerset,
      (∑ T ∈ (blockInsideEdges G (vertices i)).powerset, blockBoundaryCoverFactor G (vertices i) S T)^2) =
        (((2^G.degree v - 1 : ℕ)) : ℝ≥0) := by
  rw [← singleton_block_cover_sq_sum G U vertices i hi hPairwise hBlock]
  rw [hBlock, block_inside_empty_of_singleton]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.powerset_empty, Finset.sum_singleton]
  by_cases hS : S.Nonempty
  · rw [blockBoundaryCoverFactor, ite_eq_left hS]
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hEmpty, blockBoundaryCoverFactor, blockCoverFactor, nonisolationIndicator]

#print axioms singleton_block_cover_sq_sum
#print axioms adjacent_block_cover_sq_sum_le
#print axioms adjacent_block_boundary_sq_sum_le
#print axioms singleton_block_boundary_sq_sum

end WeissExecutableCount
