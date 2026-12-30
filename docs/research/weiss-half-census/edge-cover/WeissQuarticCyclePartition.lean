import WeissQuarticChunkPlan

open scoped BigOperators

namespace WeissExecutableCount

abbrev QuarticCyclePlanIndex {n : ℕ} (L : Finset (List (Fin n))) :=
  Σ c : L, QuarticChunkIndex c.1

def quarticCyclePlanVertices {n : ℕ} (L : Finset (List (Fin n)))
    (j : QuarticCyclePlanIndex L) : Finset (Fin n) :=
  (quarticChunk j.1.1 j.2).toFinset

theorem cycle_list_length_sum {n : ℕ} (L : Finset (List (Fin n)))
    (hCover : L.biUnion List.toFinset = Finset.univ)
    (hDisj : Set.PairwiseDisjoint (↑L : Set (List (Fin n))) List.toFinset)
    (hNodup : ∀ l ∈ L, l.Nodup) :
    (∑ l ∈ L, l.length) = n := by
  have hCard := congrArg Finset.card hCover
  rw [Finset.card_biUnion hDisj,Finset.card_univ,Fintype.card_fin] at hCard
  calc
    _ = ∑ l ∈ L, l.toFinset.card := Finset.sum_congr rfl
      (fun l hl => (List.toFinset_card_of_nodup (hNodup l hl)).symm)
    _ = _ := hCard

theorem cycle_length_bounds_at_thirteen (L : Finset (List (Fin 13)))
    (hSum : (∑ l ∈ L, l.length) = 13) (hMin : ∀ l ∈ L, 3 ≤ l.length) :
    ∀ l ∈ L, 3 ≤ l.length ∧ l.length < 14 ∧ l.length ≠ 11 ∧ l.length ≠ 12 := by
  classical
  intro l hl
  have hLength : l.length ≤ 13 := by
    have hLe := Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hl
    exact hLe.trans hSum.le
  have hNoGap (hLower : 11 ≤ l.length) (hUpper : l.length ≤ 12) : False := by
    have hErase := Finset.sum_erase_add L List.length hl
    have hEmpty : L.erase l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => by
      have hSmall := Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hw
      have hLarge := hMin w (Finset.mem_of_mem_erase hw)
      omega)
    rw [hEmpty,Finset.sum_empty] at hErase
    omega
  exact ⟨hMin l hl,by omega,fun h => hNoGap (by omega) (by omega),
    fun h => hNoGap (by omega) (by omega)⟩

theorem cycle_plan_vertices_partition {n : ℕ} (L : Finset (List (Fin n)))
    (hCover : L.biUnion List.toFinset = Finset.univ)
    (hDisj : Set.PairwiseDisjoint (↑L : Set (List (Fin n))) List.toFinset)
    (hNodup : ∀ l ∈ L, l.Nodup)
    (hBounds : ∀ l ∈ L, 3 ≤ l.length ∧ l.length < 14 ∧ l.length ≠ 11 ∧ l.length ≠ 12) :
    (Finset.univ : Finset (QuarticCyclePlanIndex L)).biUnion (quarticCyclePlanVertices L) = Finset.univ ∧
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (QuarticCyclePlanIndex L)) :
        Set (QuarticCyclePlanIndex L)) (quarticCyclePlanVertices L) := by
  classical
  have hFlat (l : L) : (quarticChunks l.1).flatten = l.1 := by
    obtain ⟨hMin,hMax,hEleven,hTwelve⟩ := hBounds l.1 l.property
    exact quarticChunks_flatten _ hMin hMax hEleven hTwelve
  have hSub (j : QuarticCyclePlanIndex L) : quarticCyclePlanVertices L j ⊆ j.1.1.toFinset := by
    intro v hv
    have hFlatten : v ∈ (quarticChunks j.1.1).flatten := List.mem_flatten.mpr
      ⟨quarticChunk j.1.1 j.2, quarticChunk_mem _ _, List.mem_toFinset.mp hv⟩
    exact List.mem_toFinset.mpr (hFlat j.1 ▸ hFlatten)
  constructor
  · ext v
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
    obtain ⟨l,hl,hvl⟩ := Finset.mem_biUnion.mp (show v ∈ L.biUnion List.toFinset by rw [hCover]; exact Finset.mem_univ _)
    let c : L := ⟨l,hl⟩
    have hvFlat : v ∈ (quarticChunks l).flatten := (hFlat c).symm ▸ List.mem_toFinset.mp hvl
    obtain ⟨s,hs,hvs⟩ := List.mem_flatten.mp hvFlat
    obtain ⟨j,hj⟩ := List.get_of_mem hs
    let i : QuarticChunkIndex l := ⟨j.val,by simpa only [quarticChunks_length] using j.isLt⟩
    refine ⟨⟨c,i⟩,List.mem_toFinset.mpr ?_⟩
    change v ∈ (quarticChunks l).get j
    rw [hj]
    exact hvs
  · intro a ha b hb hNe
    obtain ⟨l,i⟩ := a
    obtain ⟨m,j⟩ := b
    by_cases h : l = m
    · subst m
      have hIdx : i ≠ j := fun he => hNe (congrArg (Sigma.mk l) he)
      have hChunksNodup : (quarticChunks l.1).flatten.Nodup := (hFlat l).symm ▸ hNodup l.1 l.property
      have hPairs := (List.nodup_flatten.mp hChunksNodup).2
      let i' : Fin (quarticChunks l.1).length := ⟨i.val,by simpa only [quarticChunks_length] using i.isLt⟩
      let j' : Fin (quarticChunks l.1).length := ⟨j.val,by simpa only [quarticChunks_length] using j.isLt⟩
      have hIdx' : i' ≠ j' := by
        intro he
        apply hIdx
        apply Fin.ext
        exact congrArg (fun k : Fin (quarticChunks l.1).length => k.val) he
      have hApart : (quarticChunk l.1 i).Disjoint (quarticChunk l.1 j) := by
        rcases lt_or_gt_of_ne hIdx' with hij | hji
        · exact (List.pairwise_iff_get.mp hPairs) i' j' hij
        · exact ((List.pairwise_iff_get.mp hPairs) j' i' hji).symm
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      exact hApart (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
    · have hVal : l.1 ≠ m.1 := fun he => h (Subtype.ext he)
      exact (hDisj l.property m.property hVal).mono (hSub ⟨l,i⟩) (hSub ⟨m,j⟩)

theorem quartic_cycle_plan_product (L : Finset (List (Fin 13))) :
    (∏ j : QuarticCyclePlanIndex L, quarticBlockCost (quarticChunkShape j.1.1 j.2)) =
      ∏ l ∈ L, quarticCycleCost l.length := by
  classical
  rw [Fintype.prod_sigma]
  calc
    _ = ∏ l : L, quarticCycleCost l.1.length := by
      apply Finset.prod_congr rfl
      intro l hl
      exact Fin.prod_univ_fun_getElem (quarticCycleBlockPlan l.1.length) quarticBlockCost
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.prod_attach L (fun l => quarticCycleCost l.length)

#print axioms cycle_plan_vertices_partition
#print axioms quartic_cycle_plan_product

end WeissExecutableCount
