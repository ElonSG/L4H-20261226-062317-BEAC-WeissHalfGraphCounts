import WeissDisjointPowersets

open scoped BigOperators

namespace WeissExecutableCount

def nonempty_choice_blocks {I E : Type*} [DecidableEq E]
    (U : Finset I) (blocks : I → Finset E) (S : Finset E) : Finset I :=
  U.filter (fun i => (S ∩ blocks i).Nonempty)

private theorem choice_flag_product {I E : Type*} [DecidableEq I] [DecidableEq E]
    (U : Finset I) (blocks : I → Finset E) (H : Finset I) (W : Finset E)
    (hH : H ⊆ U) :
    (∏ i ∈ U, if i ∈ H ↔ (W ∩ blocks i).Nonempty then (1 : ℕ) else 0) =
      if H = nonempty_choice_blocks U blocks W then 1 else 0 := by
  by_cases hEq : H = nonempty_choice_blocks U blocks W
  · subst H
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i hi
    simp [nonempty_choice_blocks,hi]
  · rw [ite_eq_right hEq]
    have hMismatch : ∃ i ∈ U, ¬ (i ∈ H ↔ (W ∩ blocks i).Nonempty) := by
      by_contra! hMatch
      apply hEq
      ext i
      simp only [nonempty_choice_blocks,Finset.mem_filter]
      constructor
      · intro hi
        exact ⟨hH hi,(hMatch i (hH hi)).mp hi⟩
      · intro hi
        exact (hMatch i hi.1).mpr hi.2
    obtain ⟨i,hi,hFlag⟩ := hMismatch
    exact Finset.prod_eq_zero hi (ite_eq_right hFlag)

private theorem choice_flag_sum {E : Type*} [DecidableEq E] (A : Finset E)
    (b : Prop) [Decidable b] :
    (∑ T ∈ A.powerset, if b ↔ T.Nonempty then (1 : ℕ) else 0) =
      if b then 2^A.card-1 else 1 := by
  classical
  by_cases hb : b
  · simp only [hb,true_iff,ite_true]
    rw [← Finset.sum_filter]
    have hErase : A.powerset.filter Finset.Nonempty = A.powerset.erase ∅ := by
      ext T
      simp [Finset.nonempty_iff_ne_empty,and_comm]
    rw [hErase,Finset.sum_const,Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset]
    simp
  · simp [hb,Finset.not_nonempty_iff_eq_empty,Finset.sum_ite_eq']

theorem sum_over_nonempty_choice_blocks {I E : Type*} [DecidableEq I] [DecidableEq E]
    (U : Finset I) (blocks : I → Finset E) (f : Finset I → ℕ)
    (hDisj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (blocks i) (blocks j)) :
    (∑ W ∈ (U.biUnion blocks).powerset, f (nonempty_choice_blocks U blocks W)) =
      ∑ H ∈ U.powerset, (∏ i ∈ H, (2^(blocks i).card-1)) * f H := by
  classical
  let flag (H : Finset I) (i : I) (T : Finset E) :=
    if i ∈ H ↔ T.Nonempty then (1 : ℕ) else 0
  let indicator (H : Finset I) (W : Finset E) := ∏ i ∈ U, flag H i (W ∩ blocks i)
  have hTag (H : Finset I) (hH : H ⊆ U) (W : Finset E) :
      indicator H W = if H = nonempty_choice_blocks U blocks W then 1 else 0 :=
    choice_flag_product U blocks H W hH
  have hMultiplicity (H : Finset I) (hH : H ⊆ U) :
      (∑ W ∈ (U.biUnion blocks).powerset, indicator H W) = ∏ i ∈ H, (2^(blocks i).card-1) := by
    unfold indicator
    rw [sum_prod_over_disjoint_powersets U blocks (flag H) hDisj]
    simp_rw [flag,choice_flag_sum]
    have hFilter : U.filter (· ∈ H) = H := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hi => ⟨hH hi,hi⟩⟩
    rw [← Finset.prod_filter,hFilter]
  calc
    _ = ∑ W ∈ (U.biUnion blocks).powerset, ∑ H ∈ U.powerset, indicator H W * f H := by
      apply Finset.sum_congr rfl
      intro W hW
      let hit := nonempty_choice_blocks U blocks W
      have hHit : hit ⊆ U := Finset.filter_subset _ _
      rw [Finset.sum_eq_single hit]
      · rw [hTag hit hHit W,ite_eq_left rfl,one_mul]
      · intro H hH hNe
        rw [hTag H (Finset.mem_powerset.mp hH) W,ite_eq_right hNe,zero_mul]
      · intro h
        exact (h (Finset.mem_powerset.mpr hHit)).elim
    _ = ∑ H ∈ U.powerset, ∑ W ∈ (U.biUnion blocks).powerset, indicator H W * f H := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro H hH
      rw [← Finset.sum_mul,hMultiplicity H (Finset.mem_powerset.mp hH)]

#print axioms sum_over_nonempty_choice_blocks

end WeissExecutableCount
