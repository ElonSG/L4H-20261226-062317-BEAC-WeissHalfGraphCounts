import WeissPartitionCuts

open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem block_cuts_covered_of_irrelevant_edges {n : ℕ}
    {V U : Finset (Fin n)} {X Y : Finset (Sym2 (Fin n))}
    (hVU : V ⊆ U) (hOther : ∀ e ∈ Y, ∀ v ∈ e, v ∉ V)
    (hCuts : blockCutsCovered U (X ∪ Y)) :
    blockCutsCovered V X := by
  intro A hA hNonempty
  have hAV := Finset.mem_powerset.mp hA
  obtain ⟨e,he,hIn,hOut⟩ := hCuts A (Finset.mem_powerset.mpr (hAV.trans hVU)) hNonempty
  rcases Finset.mem_union.mp he with hx | hy
  · exact ⟨e,hx,hIn,hOut⟩
  · obtain ⟨v,hve,hvA⟩ := hIn
    exact (hOther e hy v hve (hAV hvA)).elim

theorem block_cut_factor_le_product_after_split {n : ℕ}
    (V W : Finset (Fin n)) (S₁ S₂ T₁ T₂ Z : Finset (Sym2 (Fin n)))
    (hOther₁ : ∀ e ∈ S₂ ∪ T₂, ∀ v ∈ e, v ∉ V)
    (hOther₂ : ∀ e ∈ S₁ ∪ T₁, ∀ v ∈ e, v ∉ W) :
    blockCutFactor (V ∪ W) (S₁ ∪ S₂) (T₁ ∪ T₂ ∪ Z) ≤
      blockCutFactor V (S₁ ∪ Z) T₁ * blockCutFactor W (S₂ ∪ Z) T₂ := by
  by_cases h : blockCutsCovered (V ∪ W) ((S₁ ∪ S₂) ∪ (T₁ ∪ T₂ ∪ Z))
  · have h₁ : blockCutsCovered V ((S₁ ∪ Z) ∪ T₁) :=
      block_cuts_covered_of_irrelevant_edges Finset.subset_union_left hOther₁
        (by simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using h)
    have h₂ : blockCutsCovered W ((S₂ ∪ Z) ∪ T₂) :=
      block_cuts_covered_of_irrelevant_edges (U := V ∪ W) Finset.subset_union_right hOther₂
        (by simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using h)
    simp only [blockCutFactor]
    rw [ite_eq_left h, ite_eq_left h₁, ite_eq_left h₂, one_mul]
  · rw [blockCutFactor, ite_eq_right h]
    exact zero_le

theorem sum_sq_compose_le_sum_sq_mul_sum_sq {U V W : Type*}
    (A : Finset U) (B : Finset V) (C : Finset W)
    (f : U → W → ℝ≥0) (g : V → W → ℝ≥0) :
    (∑ u ∈ A, ∑ v ∈ B, (∑ w ∈ C, f u w * g v w)^2) ≤
      (∑ u ∈ A, ∑ w ∈ C, (f u w)^2) * (∑ v ∈ B, ∑ w ∈ C, (g v w)^2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have h := NNReal.sum_mul_le_sqrt_mul_sqrt C (f u) (g v)
  have hSq := pow_le_pow_left' h 2
  simpa only [mul_pow, NNReal.sq_sqrt] using hSq

#print axioms block_cut_factor_le_product_after_split
#print axioms sum_sq_compose_le_sum_sq_mul_sum_sq

noncomputable def blockCutEnergy {n : ℕ} (V : Finset (Fin n))
    (outside inside : Finset (Sym2 (Fin n))) : ℝ≥0 :=
  ∑ S ∈ outside.powerset, (∑ T ∈ inside.powerset, blockCutFactor V S T)^2

theorem block_cut_energy_coarsen_two_blocks {n : ℕ} (V W : Finset (Fin n))
    (A B I₁ I₂ Z : Finset (Sym2 (Fin n)))
    (hAB : Disjoint A B) (hAZ : Disjoint A Z) (hBZ : Disjoint B Z)
    (hI : Disjoint I₁ I₂) (hZI : Disjoint Z (I₁ ∪ I₂))
    (hOther₁ : ∀ e ∈ B ∪ I₂, ∀ v ∈ e, v ∉ V)
    (hOther₂ : ∀ e ∈ A ∪ I₁, ∀ v ∈ e, v ∉ W) :
    blockCutEnergy (V ∪ W) (A ∪ B) (Z ∪ (I₁ ∪ I₂)) ≤
      blockCutEnergy V (A ∪ Z) I₁ * blockCutEnergy W (B ∪ Z) I₂ := by
  let f (S z : Finset (Sym2 (Fin n))) :=
    ∑ T ∈ I₁.powerset, blockCutFactor V (S ∪ z) T
  let g (S z : Finset (Sym2 (Fin n))) :=
    ∑ T ∈ I₂.powerset, blockCutFactor W (S ∪ z) T
  have hSum {s t : Finset (Sym2 (Fin n))} (hs : s ∈ A.powerset) (ht : t ∈ B.powerset) :
      (∑ R ∈ (Z ∪ (I₁ ∪ I₂)).powerset, blockCutFactor (V ∪ W) (s ∪ t) R) ≤
        ∑ z ∈ Z.powerset, f s z * g t z := by
    rw [sum_powerset_union_disjoint _ _ hZI]
    simp_rw [sum_powerset_union_disjoint _ _ hI]
    apply Finset.sum_le_sum
    intro z hz
    simp only [f, g, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.union_comm z]
    exact block_cut_factor_le_product_after_split V W s t p q z
      (fun e he => hOther₁ e (Finset.union_subset_union
        (Finset.mem_powerset.mp ht) (Finset.mem_powerset.mp hq) he))
      (fun e he => hOther₂ e (Finset.union_subset_union
        (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hp) he))
  unfold blockCutEnergy
  rw [sum_powerset_union_disjoint _ _ hAB, sum_powerset_union_disjoint _ _ hAZ,
    sum_powerset_union_disjoint _ _ hBZ]
  calc
    _ ≤ ∑ s ∈ A.powerset, ∑ t ∈ B.powerset, (∑ z ∈ Z.powerset, f s z * g t z)^2 := by
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.sum_le_sum
      intro t ht
      exact pow_le_pow_left' (hSum hs ht) 2
    _ ≤ _ := sum_sq_compose_le_sum_sq_mul_sum_sq _ _ _ f g

#print axioms block_cut_energy_coarsen_two_blocks

end WeissExecutableCount
