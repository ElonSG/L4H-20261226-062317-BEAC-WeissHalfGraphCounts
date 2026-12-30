import WeissPackedRootDP

open SimpleGraph

open scoped Sym2

namespace WeissExecutableCount
theorem maskEdges_loopless {n : ℕ} (mask : ℕ) : maskEdges n mask ⊆ edges := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    apply edges_iff.mpr
    intro h
    have hEq : u = v := Sym2.mk_isDiag_iff.mp h
    subst v
    unfold maskEdges asEdges at he
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      List.mem_finRange, true_and] at he
    obtain ⟨⟨a,b⟩,⟨z,w,hw⟩,hab⟩ := he
    split at hw
    · rename_i hTest
      rcases Prod.mk.injEq .. |>.mp (Option.some.inj hw) with ⟨rfl,rfl⟩
      change s(w,z) = s(u,u) at hab
      have hz : z = w := (Sym2.eq_iff.mp hab).elim (fun h => h.2.trans h.1.symm)
        (fun h => h.2.trans h.1.symm)
      exact (Nat.ne_of_gt hTest.1) (congrArg Fin.val hz)
    · contradiction


end WeissExecutableCount

namespace WeissExecutableCount

private def vertexBits (n s : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun v => s.testBit v.val

private def countWeight (n mask s : ℕ) (weights : Array ℕ) : Bool :=
  match (vertexBits n s).head? with
  | none => weights[s]?.getD 0 == 1
  | some v =>
    let rem := s ^^^ (2 ^ v.val)
    let incident := (vertexBits n rem).countP fun u => maskAdj mask u v
    weights[s]?.getD 0 == weights[rem]?.getD 0 * 2^incident

def checkWeights (n mask : ℕ) (weights : Array ℕ) : Bool :=
  (List.range (2^n)).all fun s => countWeight n mask s weights

def checkCountTableFast (n mask : ℕ) (weights counts : Array ℕ) : Bool :=
  checkWeights n mask weights &&
    ((List.range (2^n)).all fun s => counts[s]?.getD 0 == stepWeighted n s counts weights)

end WeissExecutableCount

namespace WeissExecutableCount

private def incidentBelow (n mask s : ℕ) (v : Fin n) : ℕ :=
  (vertexBits n s).countP fun u => maskAdj mask u v

private theorem incidentBelow_correct (n mask s : ℕ) (v : Fin n) (hv : v ∉ asVertices n s) :
    (internal (insert v (asVertices n s)) (maskEdges n mask)).card =
      (internal (asVertices n s) (maskEdges n mask)).card + incidentBelow n mask s v := by
  let S := asVertices n s
  let E := maskEdges n mask
  let A := (vertexBits n s).filter fun u => maskAdj mask u v
  have hCard : A.toFinset.card = incidentBelow n mask s v := by
    unfold A vertexBits
    rw [List.toFinset_card_of_nodup (((List.nodup_finRange n).filter _).filter _)]
    exact List.countP_eq_length_filter.symm
  let B := A.toFinset.image fun u => s(u,v)
  have hB : B.card = A.toFinset.card := by
    apply Finset.card_image_of_injOn
    intro u hu w hw he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h1,h2⟩
    · exact h
    · exact h1.trans h2
  have hDisj : Disjoint (internal S E) B := by
    apply Finset.disjoint_left.mpr
    intro e he hb
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
    exact hv (pair_mem_internal.mp he).2.2
  have hMemA (u : Fin n) : u ∈ A.toFinset ↔ u ∈ S ∧ (graph E).Adj u v := by
    simp [A,vertexBits,S,E,asVertices,maskAdj_correct,and_comm]
  have hUnion : internal (insert v S) E = internal S E ∪ B := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u w =>
      rw [pair_mem_internal,Finset.mem_union]
      constructor
      · rintro ⟨he,hu,hw⟩
        rcases Finset.mem_insert.mp hu with huEq | hu
        · subst u
          rcases Finset.mem_insert.mp hw with hwEq | hw
          · subst w
            exact (edges_iff.mp (maskEdges_loopless mask he) (Sym2.mk_isDiag_iff.mpr rfl)).elim
          · right
            have he' : s(w,v) ∈ E := by rwa [Sym2.eq_swap]
            have hAdj : (graph E).Adj w v := ⟨he',fun heq => hv (heq ▸ hw)⟩
            exact Finset.mem_image.mpr ⟨w,(hMemA w).mpr ⟨hw,hAdj⟩,Sym2.eq_swap⟩
        · rcases Finset.mem_insert.mp hw with hwEq | hw
          · subst w
            right
            have hAdj : (graph E).Adj u v := ⟨he,fun heq => hv (heq ▸ hu)⟩
            exact Finset.mem_image.mpr ⟨u,(hMemA u).mpr ⟨hu,hAdj⟩,rfl⟩
          · exact Or.inl (pair_mem_internal.mpr ⟨he,hu,hw⟩)
      · rintro (h | h)
        · exact pair_mem_internal.mp (internal_mono (Finset.subset_insert _ _) (by rfl) h)
        · obtain ⟨t,ht,hte⟩ := Finset.mem_image.mp h
          obtain ⟨hT,hAdj⟩ := (hMemA t).mp ht
          have hE : s(t,v) ∈ E := hAdj.1
          rcases Sym2.eq_iff.mp hte with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hE,Finset.mem_insert_of_mem hT,Finset.mem_insert_self _ _⟩
          · exact ⟨by rwa [Sym2.eq_swap],Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hT⟩
  change (internal (insert v S) E).card = (internal S E).card + incidentBelow n mask s v
  rw [hUnion, Finset.card_union_of_disjoint hDisj, hB, hCard]

private theorem singletonDecode {n : ℕ} (v : Fin n) : asVertices n (2^v.val) = {v} := by
  ext u
  simp [asVertices,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

private theorem removeVertex {n s : ℕ} (v : Fin n) (h : v ∈ asVertices n s) :
    asVertices n (s ^^^ (2^v.val)) = (asVertices n s).erase v := by
  have hl : 2^v.val < 2^n := Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt
  have hSub : asVertices n (2^v.val) ⊆ asVertices n s := by
    simp [singletonDecode,h]
  rw [mask_sdiff ((mask_subset hl).mp hSub),singletonDecode,Finset.sdiff_singleton_eq_erase]

private theorem removeVertex_lt {n s : ℕ} (hs : s < 2^n) (v : Fin n)
    (h : v ∈ asVertices n s) : s ^^^ (2^v.val) < s := by
  have hl : 2^v.val < 2^n := Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt
  have hBound : s ^^^ (2^v.val) < 2^n := Nat.xor_lt_two_pow hs hl
  have hSub : asVertices n (s ^^^ (2^v.val)) ⊆ asVertices n s := by
    rw [removeVertex v h]
    exact Finset.erase_subset _ _
  have hSame := (mask_subset hBound).mp hSub
  apply lt_of_le_of_ne
  · rw [← hSame]
    exact Nat.and_le_right
  · intro he
    have hRemoved := removeVertex v h
    rw [he] at hRemoved
    exact (Finset.notMem_erase v _) (hRemoved ▸ h)

theorem checkWeights_correct (n mask : ℕ) (weights : Array ℕ)
    (h : checkWeights n mask weights = true) {s : ℕ} (hs : s < 2^n) :
    weights[s]?.getD 0 = 2 ^ (internal (asVertices n s) (maskEdges n mask)).card := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hw := List.all_eq_true.mp h s (List.mem_range.mpr hs)
    unfold countWeight at hw
    cases hHead : (vertexBits n s).head? with
    | none =>
      have hList := List.head?_eq_none_iff.mp hHead
      have hEmpty : asVertices n s = ∅ := by
        ext u
        have hNo : u ∉ vertexBits n s := by simp [hList]
        simpa [asVertices,vertexBits] using hNo
      have hEdge : internal (asVertices n s) (maskEdges n mask) = ∅ := by
        rw [hEmpty]
        ext e
        induction e using Sym2.inductionOn with
        | _ u v => simp [pair_mem_internal]
      rw [hEdge, Finset.card_empty, pow_zero]
      simpa [hHead] using hw
    | some v =>
      have hvL : v ∈ vertexBits n s := by
        cases hList : vertexBits n s with
        | nil => simp [hList] at hHead
        | cons a rest => simpa [hList] using Or.inl (show v = a by simpa [hList,eq_comm] using hHead)
      have hv : v ∈ asVertices n s := by simpa [asVertices,vertexBits] using hvL
      let rem := s ^^^ (2^v.val)
      have ht : rem < s := removeVertex_lt hs v hv
      have hRem : asVertices n rem = (asVertices n s).erase v := removeVertex v hv
      have hNot : v ∉ asVertices n rem := by rw [hRem]; exact Finset.notMem_erase _ _
      have hCount := incidentBelow_correct n mask rem v hNot
      rw [hRem, Finset.insert_erase hv] at hCount
      simp only [hHead, beq_iff_eq] at hw
      rw [hw, ih rem ht (ht.trans hs), hCount, pow_add]
      rw [← hRem]
      rfl

theorem checkCountTableFast_correct (n mask : ℕ) (weights counts : Array ℕ)
    (h : checkCountTableFast n mask weights counts = true) :
    counts[2^n-1]?.getD 0 = connectedCount (maskEdges n mask) := by
  simp only [checkCountTableFast, Bool.and_eq_true] at h
  have hCount : checkCountTable n mask counts = true := by
    apply List.all_eq_true.mpr
    intro s hs
    have hn := List.mem_range.mp hs
    have hc := List.all_eq_true.mp h.2 s hs
    simp only [beq_iff_eq] at hc ⊢
    rw [hc]
    have hit (u : ℕ) (hu : u < 2^n) :
        weights[u]?.getD 0 = (internalWeights n mask)[u]?.getD 0 := by
      exact (checkWeights_correct n mask weights h.1 hu).trans (weight_correct n mask u hu).symm
    by_cases hS : (asVertices n s).Nonempty
    · simp only [stepWeighted, dite_eq_left hS]
      apply congrArg₂ (· - ·) (hit s hn)
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      rw [hit _ (Nat.xor_lt_two_pow hn (ht'.trans hn))]
    · simp only [stepWeighted, dite_eq_right hS]
  exact checkCountTable_full n mask counts hCount

#print axioms checkCountTableFast_correct

end WeissExecutableCount
