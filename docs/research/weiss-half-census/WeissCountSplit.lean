import WeissFastConnectivity

open scoped Sym2

namespace WeissExecutableCount

private def optionalSubsets {n : ℕ} (C T : Finset (Sym2 (Fin n))) :
    Finset (Finset (Sym2 (Fin n))) :=
  C.powerset.filter fun F => connectedFast (F ∪ T) = true

def conditionalCount {n : ℕ} (C T : Finset (Sym2 (Fin n))) : ℕ :=
  (optionalSubsets C T).card

private def forcedSubsets {n : ℕ} (C T : Finset (Sym2 (Fin n))) :
    Finset (Finset (Sym2 (Fin n))) :=
  (optionalSubsets C T).image (· ∪ T)

private theorem forcedSubsets_inter {n : ℕ} {C D T F : Finset (Sym2 (Fin n))}
    (h : Disjoint C D) (hT : T ⊆ D) (hF : F ∈ forcedSubsets C T) :
    F ∩ D = T := by
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hF
  have hKC := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
  have h0 : K ∩ D = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left hKC)
  rw [Finset.inter_comm, Finset.inter_union_distrib_left, Finset.inter_comm D K, h0,
    Finset.inter_eq_right.mpr hT, Finset.empty_union]

private theorem count_forcedSubsets {n : ℕ} {C T : Finset (Sym2 (Fin n))}
    (h : Disjoint C T) :
    (forcedSubsets C T).card = conditionalCount C T := by
  unfold forcedSubsets conditionalCount
  apply Finset.card_image_of_injOn
  intro F hF K hK hEq
  have hFC := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  have hKC := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
  have removeT (X : Finset (Sym2 (Fin n))) (hX : X ⊆ C) : (X ∪ T) \ T = X := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨he | he, hn⟩
      · exact he
      · exact (hn he).elim
    · intro he
      exact ⟨Or.inl he, fun ht => Finset.disjoint_left.mp h (hX he) ht⟩
  have hf := removeT F hFC
  have hk := removeT K hKC
  have hh := congrArg (fun S : Finset (Sym2 (Fin n)) => S \ T) hEq
  simpa only [hf, hk] using hh

private theorem split_subsets {n : ℕ} (C D : Finset (Sym2 (Fin n))) :
    connectedSubsets (C ∪ D) = D.powerset.biUnion (forcedSubsets C) := by
  ext F
  simp only [connectedSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion]
  constructor
  · rintro ⟨hF, hConn⟩
    have hParts : F ∩ C ∪ F ∩ D = F := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hF]
    refine ⟨F ∩ D, Finset.inter_subset_right, Finset.mem_image.mpr ⟨F ∩ C, ?_, hParts⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      (connectedFast_iff _).mpr (hParts.symm ▸ hConn)⟩
  · rintro ⟨T, hT, h⟩
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hSub, hConn⟩ := Finset.mem_filter.mp hK
    exact ⟨Finset.union_subset_union (Finset.mem_powerset.mp hSub) hT, (connectedFast_iff _).mp hConn⟩

theorem connectedCount_split {n : ℕ} (C D : Finset (Sym2 (Fin n))) (h : Disjoint C D) :
    connectedCount (C ∪ D) = ∑ T ∈ D.powerset, conditionalCount C T := by
  rw [connectedCount, split_subsets, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro T hT
    exact count_forcedSubsets (h.mono_right (Finset.mem_powerset.mp hT))
  · intro T hT K hK hNe
    apply Finset.disjoint_left.mpr
    intro F hf hg
    exact hNe ((forcedSubsets_inter h (Finset.mem_powerset.mp hT) hf).symm.trans
      (forcedSubsets_inter h (Finset.mem_powerset.mp hK) hg))

#print axioms connectedCount_split

end WeissExecutableCount
