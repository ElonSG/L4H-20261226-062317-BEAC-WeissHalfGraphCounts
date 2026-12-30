import WeissEdgeCoverMerge

open scoped BigOperators NNReal

namespace WeissExecutableCount

private theorem union_inter_left_of_disjoint {E : Type*} [DecidableEq E]
    {A B S T : Finset E} (hDisj : Disjoint A B) (hS : S ⊆ A) (hT : T ⊆ B) :
    (S ∪ T) ∩ A = S := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS,
    Finset.disjoint_iff_inter_eq_empty.mp (hDisj.symm.mono_left hT), Finset.union_empty]

theorem sum_powerset_union_disjoint {E R : Type*} [DecidableEq E] [AddCommMonoid R]
    (A B : Finset E) (hDisj : Disjoint A B) (f : Finset E → R) :
    (∑ S ∈ (A ∪ B).powerset, f S) = ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, f (S ∪ T) := by
  classical
  rw [← Finset.sum_product' A.powerset B.powerset (fun S T => f (S ∪ T))]
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
  · intro p hp q hq hEq
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hq
    have hp1 := Finset.mem_powerset.mp hpA
    have hp2 := Finset.mem_powerset.mp hpB
    have hq1 := Finset.mem_powerset.mp hqA
    have hq2 := Finset.mem_powerset.mp hqB
    apply Prod.ext
    · simpa only [union_inter_left_of_disjoint hDisj hp1 hp2,
        union_inter_left_of_disjoint hDisj hq1 hq2] using congrArg (· ∩ A) hEq
    · have hEq' : p.2 ∪ p.1 = q.2 ∪ q.1 := by simpa only [Finset.union_comm] using hEq
      simpa only [union_inter_left_of_disjoint hDisj.symm hp2 hp1,
        union_inter_left_of_disjoint hDisj.symm hq2 hq1] using congrArg (· ∩ B) hEq'
  · intro S hS
    refine ⟨(S ∩ A, S ∩ B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact (Finset.inter_union_distrib_left S A B).symm.trans
        (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS))
  · intro p hp
    rfl

theorem sum_prod_over_disjoint_powersets {I E R : Type*} [DecidableEq I] [DecidableEq E]
    [CommSemiring R] (U : Finset I) (blocks : I → Finset E) (f : I → Finset E → R)
    (hDisj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (blocks i) (blocks j)) :
    (∑ S ∈ (U.biUnion blocks).powerset, ∏ i ∈ U, f i (S ∩ blocks i)) =
      ∏ i ∈ U, ∑ S ∈ (blocks i).powerset, f i S := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    have hHead : Disjoint (blocks i) (U.biUnion blocks) := by
      apply Finset.disjoint_left.mpr
      intro e he hUnion
      obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp hUnion
      have hij : i ≠ j := fun heq => hi (heq ▸ hj)
      exact Finset.disjoint_left.mp (hDisj i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) hij) he hej
    have hTail (j : I) (hj : j ∈ U) : blocks j ⊆ U.biUnion blocks :=
      fun _ he => Finset.mem_biUnion.mpr ⟨j, hj, he⟩
    rw [Finset.biUnion_insert, sum_powerset_union_disjoint _ _ hHead, Finset.prod_insert hi]
    simp_rw [Finset.prod_insert hi]
    calc
      _ = ∑ S ∈ (blocks i).powerset, f i S *
          ∑ T ∈ (U.biUnion blocks).powerset, ∏ j ∈ U, f j (T ∩ blocks j) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        rw [union_inter_left_of_disjoint hHead (Finset.mem_powerset.mp hS)
          (Finset.mem_powerset.mp hT)]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hSdisj : Disjoint S (blocks j) := hHead.mono (Finset.mem_powerset.mp hS) (hTail j hj)
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hSdisj,
          Finset.empty_union]
      _ = _ := by
        rw [← Finset.sum_mul, ih (fun j hj k hk hjk =>
          hDisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)]

#print axioms sum_prod_over_disjoint_powersets

end WeissExecutableCount
