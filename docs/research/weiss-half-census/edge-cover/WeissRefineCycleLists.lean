import WeissQuarticCyclePartition

open scoped BigOperators

namespace WeissExecutableCount

abbrev CycleRefinementIndex {n : ℕ} {L : Finset (List (Fin n))}
    (Q : L → List (List (Fin n))) :=
  Σ c : L, Fin (Q c).length

def cycleRefinementList {n : ℕ} {L : Finset (List (Fin n))}
    (Q : L → List (List (Fin n))) (i : CycleRefinementIndex Q) : List (Fin n) :=
  (Q i.1).get i.2

theorem cycle_refinement_partition {n : ℕ} (L : Finset (List (Fin n)))
    (Q : L → List (List (Fin n))) (hPerm : ∀ l : L, List.Perm (Q l).flatten l.1)
    (hCover : L.biUnion List.toFinset = Finset.univ)
    (hDisj : Set.PairwiseDisjoint (↑L : Set (List (Fin n))) List.toFinset)
    (hNodup : ∀ l : L, l.1.Nodup) :
    let U : Finset (CycleRefinementIndex Q) := Finset.univ
    let V := fun i => (cycleRefinementList Q i).toFinset
    U.biUnion V = Finset.univ ∧ Set.PairwiseDisjoint (↑U : Set (CycleRefinementIndex Q)) V ∧
      ∀ i, (cycleRefinementList Q i).Nodup := by
  classical
  let U : Finset (CycleRefinementIndex Q) := Finset.univ
  let V := fun i => (cycleRefinementList Q i).toFinset
  have hSub (i : CycleRefinementIndex Q) : V i ⊆ i.1.1.toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    apply (hPerm i.1).mem_iff.mp
    exact List.mem_flatten.mpr ⟨cycleRefinementList Q i,List.get_mem _ _,List.mem_toFinset.mp hv⟩
  have hFlat (c : L) : (Q c).flatten.Nodup := (hPerm c).nodup_iff.mpr (hNodup c)
  refine ⟨?_,?_,?_⟩
  · ext v
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
    have hv : v ∈ L.biUnion List.toFinset := by rw [hCover]; exact Finset.mem_univ _
    obtain ⟨l,hl,hvl⟩ := Finset.mem_biUnion.mp hv
    let c : L := ⟨l,hl⟩
    have hvFlat : v ∈ (Q c).flatten := (hPerm c).mem_iff.mpr (List.mem_toFinset.mp hvl)
    obtain ⟨t,ht,hvt⟩ := List.mem_flatten.mp hvFlat
    obtain ⟨i,hi⟩ := List.get_of_mem ht
    refine ⟨⟨c,i⟩,List.mem_toFinset.mpr ?_⟩
    change v ∈ (Q c).get i
    rw [hi]
    exact hvt
  · intro a _ b _ hNe
    obtain ⟨c,i⟩ := a
    obtain ⟨d,j⟩ := b
    by_cases hEq : c = d
    · subst d
      have hIdx : i ≠ j := fun h => hNe (congrArg (Sigma.mk c) h)
      have hPairs := (List.nodup_flatten.mp (hFlat c)).2
      have hApart : ((Q c).get i).Disjoint ((Q c).get j) := by
        rcases lt_or_gt_of_ne hIdx with h | h
        · exact (List.pairwise_iff_get.mp hPairs) i j h
        · exact ((List.pairwise_iff_get.mp hPairs) j i h).symm
      exact Finset.disjoint_left.mpr (fun _ x y =>
        hApart (List.mem_toFinset.mp x) (List.mem_toFinset.mp y))
    · exact (hDisj c.property d.property (fun h => hEq (Subtype.ext h))).mono
        (hSub ⟨c,i⟩) (hSub ⟨d,j⟩)
  · intro i
    exact (List.nodup_flatten.mp (hFlat i.1)).1 (cycleRefinementList Q i) (List.get_mem _ _)

#print axioms cycle_refinement_partition

end WeissExecutableCount
