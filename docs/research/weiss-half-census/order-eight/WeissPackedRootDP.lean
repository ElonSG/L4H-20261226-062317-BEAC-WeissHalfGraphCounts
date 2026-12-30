import WeissMaskDP
import WeissBitCoverage

open scoped Sym2 BigOperators

namespace WeissExecutableCount

private def edgePairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange n).filterMap fun u =>
      if u.val < v.val then some (u,v) else none

private theorem mem_edgePairs {n : ℕ} (u v : Fin n) :
    (u,v) ∈ edgePairs n ↔ u.val < v.val := by
  simp only [edgePairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a,b,he⟩
    split at he
    · have hp := Prod.mk.injEq .. |>.mp (Option.some.inj he)
      rcases hp with ⟨rfl,rfl⟩
      assumption
    · contradiction
  · intro h
    exact ⟨v,u,by simp [h]⟩

private theorem edgePairs_nodup (n : ℕ) : (edgePairs n).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _ 
    apply List.Nodup.filterMap
    · intro u v' pair hu hv
      change (if u.val < v.val then some (u,v) else none) = some pair at hu
      change (if v'.val < v.val then some (v',v) else none) = some pair at hv
      split at hu <;> split at hv
      · exact congrArg Prod.fst ((Option.some.inj hu).trans (Option.some.inj hv).symm)
      all_goals contradiction
    · exact List.nodup_finRange n
  · apply (List.nodup_finRange n).imp
    intro a b hNe p hpA hpB
    rcases p with ⟨u,v⟩
    obtain ⟨x,_,hxEq⟩ := List.mem_filterMap.mp hpA
    obtain ⟨y,_,hyEq⟩ := List.mem_filterMap.mp hpB
    split at hxEq <;> split at hyEq
    · exact hNe ((congrArg Prod.snd (Option.some.inj hxEq)).trans
        (congrArg Prod.snd (Option.some.inj hyEq)).symm)
    all_goals contradiction

private theorem pair_to_edge_inj {n : ℕ} {p q : Fin n × Fin n}
    (hp : p ∈ edgePairs n) (hq : q ∈ edgePairs n)
    (h : s(p.1,p.2) = s(q.1,q.2)) : p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change s(a,b) = s(c,d) at h
  have hp' := (mem_edgePairs a b).mp hp
  have hq' := (mem_edgePairs c d).mp hq
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · omega

private def inducedPair (mask verts : ℕ) {n : ℕ} (p : Fin n × Fin n) : Bool :=
  verts.testBit p.1.val && verts.testBit p.2.val && maskAdj mask p.1 p.2

def internalEdgeCount (n mask verts : ℕ) : ℕ :=
  (edgePairs n).countP (inducedPair mask verts)

private theorem internalEdgeCount_eq (n mask verts : ℕ) :
    internalEdgeCount n mask verts = (internal (asVertices n verts) (maskEdges n mask)).card := by
  let pairs := (edgePairs n).filter (inducedPair mask verts)
  have hNodup : (pairs.map fun p => s(p.1,p.2)).Nodup := by
    apply (List.nodup_map_iff_inj_on (by
      exact (edgePairs_nodup n).filter _)).mpr
    intro p hp q hq hEq
    exact pair_to_edge_inj (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 hEq
  have hEq : (pairs.map fun p => s(p.1,p.2)).toFinset =
      internal (asVertices n verts) (maskEdges n mask) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [pair_mem_internal, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨a,b⟩,hp,hEq⟩
        obtain ⟨hp,hh⟩ := List.mem_filter.mp hp
        simp only [inducedPair, Bool.and_eq_true] at hh
        have hAdj := (maskAdj_correct mask a b).mp hh.2
        have ha : a ∈ asVertices n verts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1.1⟩
        have hb : b ∈ asVertices n verts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1.2⟩
        have he : s(a,b) ∈ maskEdges n mask := hAdj.1
        rcases Sym2.eq_iff.mp hEq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨he,ha,hb⟩
        · exact ⟨hEq ▸ he,hb,ha⟩
      · rintro ⟨he,hu,hv⟩
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        rcases lt_trichotomy u.val v.val with hLt | hEq | hGt
        · have huNe : u ≠ v := fun hh => (Nat.lt_irrefl u.val) (hh ▸ hLt)
          have hAdj := (maskAdj_correct mask u v).mpr ⟨he,huNe⟩
          exact ⟨(u,v),List.mem_filter.mpr ⟨(mem_edgePairs u v).mpr hLt,by simp [inducedPair,hu',hv',hAdj]⟩,rfl⟩
        · exfalso
          have hUV := Fin.ext hEq
          subst v
          unfold maskEdges asEdges at he
          simp only [List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_filterMap,
            List.mem_finRange, true_and] at he
          obtain ⟨⟨a,b⟩,⟨z,w,hw⟩,hab⟩ := he
          split at hw
          · rename_i hp
            rcases Prod.mk.injEq .. |>.mp (Option.some.inj hw) with ⟨rfl,rfl⟩
            change s(w,z) = s(u,u) at hab
            have hz : z = w := (Sym2.eq_iff.mp hab).elim (fun h => h.2.trans h.1.symm)
              (fun h => h.2.trans h.1.symm)
            exact (Nat.ne_of_gt hp.1) (congrArg Fin.val hz)
          · contradiction
        · have huNe : u ≠ v := fun hh => (Nat.lt_irrefl v.val) (hh ▸ hGt)
          have hAdj := (maskAdj_correct mask v u).mpr ((show (graph (maskEdges n mask)).Adj u v from ⟨he,huNe⟩).symm)
          exact ⟨(v,u),List.mem_filter.mpr ⟨(mem_edgePairs v u).mpr hGt,by simp [inducedPair,hu',hv',hAdj]⟩,Sym2.eq_swap⟩
  rw [← hEq, List.toFinset_card_of_nodup hNodup, List.length_map]
  exact List.countP_eq_length_filter

#print axioms internalEdgeCount_eq

end WeissExecutableCount

namespace WeissExecutableCount

def internalWeights (n mask : ℕ) : Array ℕ :=
  Array.ofFn (fun s : Fin (2^n) => 2 ^ internalEdgeCount n mask s.val)

theorem weight_correct (n mask s : ℕ) (hs : s < 2^n) :
    (internalWeights n mask)[s]?.getD 0 = 2 ^ (internal (asVertices n s) (maskEdges n mask)).card := by
  simp [internalWeights, hs, internalEdgeCount_eq]

private theorem xor_lt_two_pow_of_lt {s t n : ℕ} (hs : s < 2^n) (ht : t < 2^n) :
    s ^^^ t < 2^n := Nat.xor_lt_two_pow hs ht

def stepMaskProper (n s : ℕ) (r : Fin n) : Finset ℕ :=
  (Finset.range s).filter fun t => t &&& s = t ∧ t.testBit r.val = true

theorem stepMaskProper_eq {n s : ℕ} (hs : s < 2^n) (r : Fin n) :
    (stepMaskProper n s r).image (asVertices n) = properRootSubsets (asVertices n s) r := by
  ext T
  simp only [Finset.mem_image, stepMaskProper, Finset.mem_filter, Finset.mem_range,
    properRootSubsets, Finset.mem_erase, rootSubsets, Finset.mem_powerset]
  constructor
  · rintro ⟨t,⟨ht,hSub,hRoot⟩,rfl⟩
    refine ⟨?_,(mask_subset (ht.trans hs)).mpr hSub,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRoot⟩⟩
    intro he
    have hh := congrArg packVertices he
    rw [pack_decode (ht.trans hs), pack_decode hs] at hh
    exact (ne_of_lt ht) hh
  · rintro ⟨hT,hSub,hRoot⟩
    let t := packVertices T
    have hst : t &&& s = t := (mask_subset (pack_lt T)).mp (by simpa only [t, decode_pack] using hSub)
    have hLe : t ≤ s := by rw [← hst]; exact Nat.and_le_right
    have hNe : t ≠ s := by
      intro he
      apply hT
      rw [← he]
      exact (decode_pack T).symm
    exact ⟨t,⟨lt_of_le_of_ne hLe hNe,hst,(pack_bit T r).mpr hRoot⟩,decode_pack T⟩

def stepWeighted (n s : ℕ) (a weights : Array ℕ) : ℕ :=
  let S := asVertices n s
  if h : S.Nonempty then
    let r := S.min' h
    weights[s]?.getD 0 -
      ∑ t ∈ stepMaskProper n s r, a[t]?.getD 0 * weights[s ^^^ t]?.getD 0
  else 0

private theorem stepWeighted_correct (n mask s : ℕ) (a : Array ℕ)
    (hA : ∀ t < s, a[t]?.getD 0 = connectedCountOn (asVertices n t) (maskEdges n mask))
    (hN : s < 2^n) :
    stepWeighted n s a (internalWeights n mask) = connectedCountOn (asVertices n s) (maskEdges n mask) := by
  by_cases h : (asVertices n s).Nonempty
  · simp only [stepWeighted, dite_eq_left h]
    let root := (asVertices n s).min' h
    have hr : root ∈ asVertices n s := Finset.min'_mem _ h
    rw [weight_correct n mask s hN, count_root_recursion _ hr, ← stepMaskProper_eq hN root]
    apply congrArg (fun x : ℕ => 2 ^ (internal (asVertices n s) (maskEdges n mask)).card - x)
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht,hBit,_⟩ := Finset.mem_filter.mp ht
      have hts := Finset.mem_range.mp ht
      rw [hA t hts, weight_correct n mask _ (xor_lt_two_pow_of_lt hN (hts.trans hN)), mask_sdiff hBit]
    · intro t ht u hu he
      have ht' := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1).trans hN
      have hu' := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1).trans hN
      simpa only [pack_decode ht',pack_decode hu'] using congrArg packVertices he
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [stepWeighted, dite_eq_right h]
    rw [hEmpty, connectedCountOn, connectedChoices]
    have hh : ((internal (∅ : VertexSet n) (maskEdges n mask)).powerset.filter (connectedOn ∅)) = ∅ := by
      ext F
      simp [connectedOn]
    simp [hh]

private def weightedTable (n : ℕ) (weights : Array ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | s+1 =>
    let a := weightedTable n weights s
    a.push (stepWeighted n s a weights)

private theorem weightedTable_size (n : ℕ) (w : Array ℕ) (s : ℕ) : (weightedTable n w s).size = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [weightedTable,ih]

private theorem weightedTable_correct (n mask s : ℕ) (hN : s ≤ 2^n) :
    ∀ t < s, (weightedTable n (internalWeights n mask) s)[t]?.getD 0 =
      connectedCountOn (asVertices n t) (maskEdges n mask) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsize := weightedTable_size n (internalWeights n mask) s
    intro t ht
    by_cases ht' : t < s
    · rw [weightedTable, Array.getElem?_push]
      simp only [hsize, ite_eq_right (ne_of_lt ht')]
      exact ih (Nat.le_of_succ_le hN) t ht'
    · have htS : t = s := by omega
      subst t
      rw [weightedTable, Array.getElem?_push, hsize, ite_eq_left rfl]
      exact stepWeighted_correct n mask s _ (ih (Nat.le_of_succ_le hN)) (by omega)

def packedRootCount (n mask : ℕ) : ℕ := (weightedTable n (internalWeights n mask) (2^n))[2^n-1]?.getD 0

theorem packedRootCount_eq (n mask : ℕ) : packedRootCount n mask = connectedCount (maskEdges n mask) := by
  have hFull : asVertices n (2^n-1) = Finset.univ := by
    ext v
    simp [asVertices]
  rw [packedRootCount, weightedTable_correct n mask (2^n) (by rfl) _ (by
    have h : 0 < 2^n := Nat.two_pow_pos n
    omega), hFull, connectedCountOn_univ]

#print axioms packedRootCount_eq

end WeissExecutableCount

namespace WeissExecutableCount

/-- Checks a table of connected counts, including every proper submask dependency. -/
def checkCountTable (n mask : ℕ) (counts : Array ℕ) : Bool :=
  let weights := internalWeights n mask
  (List.range (2^n)).all fun s =>
    counts[s]?.getD 0 == stepWeighted n s counts weights

theorem checkCountTable_correct (n mask : ℕ) (counts : Array ℕ)
    (h : checkCountTable n mask counts = true) {s : ℕ} (hs : s < 2^n) :
    counts[s]?.getD 0 = connectedCountOn (asVertices n s) (maskEdges n mask) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hr := List.all_eq_true.mp h s (List.mem_range.mpr hs)
    simp only [beq_iff_eq] at hr
    rw [hr]
    exact stepWeighted_correct n mask s counts (fun t ht => ih t ht (ht.trans hs)) hs

theorem checkCountTable_full (n mask : ℕ) (counts : Array ℕ)
    (h : checkCountTable n mask counts = true) :
    counts[2^n-1]?.getD 0 = connectedCount (maskEdges n mask) := by
  have hFull : asVertices n (2^n-1) = Finset.univ := by
    ext v
    simp [asVertices]
  rw [checkCountTable_correct n mask counts h (by
    have h : 0 < 2^n := Nat.two_pow_pos n
    omega), hFull, connectedCountOn_univ]

#print axioms checkCountTable_full

end WeissExecutableCount
