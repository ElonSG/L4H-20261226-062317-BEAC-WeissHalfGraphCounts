import WeissDisjointPowersets

open scoped BigOperators NNReal

namespace WeissExecutableCount

/-- Eliminate private coordinates by ordinary summation, then apply Cauchy–Schwarz
    on the remaining coordinates, each of which occurs in two factors. -/
theorem sum_prod_le_sqrt_after_private_coordinates {I E : Type*} [DecidableEq I] [DecidableEq E]
    (U : Finset I) (A : Finset E) (inside outside : I → Finset E)
    (f : I → Finset E → Finset E → ℝ≥0)
    (hApart : Disjoint A (U.biUnion inside))
    (hDisj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (inside i) (inside j))
    (hSub : ∀ i ∈ U, outside i ⊆ A)
    (hTwo : ∀ e ∈ A, ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ∀ w ∈ U,
      e ∈ outside w ↔ w = i ∨ w = j) :
    (∑ W ∈ (A ∪ U.biUnion inside).powerset, ∏ i ∈ U, f i (W ∩ outside i) (W ∩ inside i)) ≤
      ∏ i ∈ U, NNReal.sqrt (∑ S ∈ (outside i).powerset,
        (∑ T ∈ (inside i).powerset, f i S T)^2) := by
  classical
  let hidden := U.biUnion inside
  let g := fun i S => ∑ T ∈ (inside i).powerset, f i S T
  have hInner (i : I) (hi : i ∈ U) : inside i ⊆ hidden :=
    fun _ he => Finset.mem_biUnion.mpr ⟨i, hi, he⟩
  calc
    _ = ∑ S ∈ A.powerset, ∑ T ∈ hidden.powerset,
        ∏ i ∈ U, f i (S ∩ outside i) (T ∩ inside i) := by
      rw [sum_powerset_union_disjoint A hidden hApart]
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.prod_congr rfl
      intro i hi
      have hOutside : Disjoint T (outside i) :=
        hApart.symm.mono (Finset.mem_powerset.mp hT) (hSub i hi)
      have hInside : Disjoint S (inside i) :=
        hApart.mono (Finset.mem_powerset.mp hS) (hInner i hi)
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hOutside,
        Finset.union_empty, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp hInside, Finset.empty_union]
    _ = ∑ S ∈ A.powerset, ∏ i ∈ U, g i (S ∩ outside i) := by
      apply Finset.sum_congr rfl
      intro S _
      exact sum_prod_over_disjoint_powersets U inside (fun i T => f i (S ∩ outside i) T) hDisj
    _ ≤ _ := sum_prod_le_sqrt_of_two_supports U A outside g hSub hTwo

#print axioms sum_prod_le_sqrt_after_private_coordinates

end WeissExecutableCount
