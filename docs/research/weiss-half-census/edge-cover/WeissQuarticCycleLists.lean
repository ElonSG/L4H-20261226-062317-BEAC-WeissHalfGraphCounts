import WeissQuarticSuccessor
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open SimpleGraph

namespace WeissExecutableCount

def followsCycle {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length),
    G.Adj (l[i]'hi) (l[(i+1) % l.length]'(Nat.mod_lt _ (by omega)))

theorem quartic_spanning_cycle_lists {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ L : Finset (List (Fin n)), L.biUnion List.toFinset = Finset.univ ∧
      Set.PairwiseDisjoint (↑L : Set (List (Fin n))) List.toFinset ∧
      ∀ l ∈ L, l.Nodup ∧ 3 ≤ l.length ∧ followsCycle G l := by
  classical
  obtain ⟨p,hP⟩ := quartic_has_successor_permutation G hReg
  let U := p.cycleFactorsFinset
  have hSupport : U.biUnion Equiv.Perm.support = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
      (Equiv.Perm.mem_support.mpr (G.ne_of_adj (hP v).1).symm)
  have hDisj : Set.PairwiseDisjoint (↑U : Set (Equiv.Perm (Fin n))) Equiv.Perm.support := by
    intro a ha b hb hNe
    exact (p.cycleFactorsFinset_pairwise_disjoint ha hb hNe).disjoint_support
  have hList (c : U) : ∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      l.toFinset = c.1.support ∧ followsCycle G l := by
    have hC := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property
    obtain ⟨x,hx,_⟩ := hC.1
    let l := c.1.toList x
    have hNodup : l.Nodup := Equiv.Perm.nodup_toList _ _
    have hTwo : 2 ≤ l.length := Equiv.Perm.two_le_length_toList_iff_mem_support.mpr
      (Equiv.Perm.mem_support.mpr hx)
    have hPerm : l.formPerm = c.1 := (Equiv.Perm.formPerm_toList _ _).trans (hC.1.cycleOf_eq hx)
    have hFinset : l.toFinset = c.1.support := by
      rw [← hPerm]
      exact (List.support_formPerm_of_nodup l hNodup (fun v hv => by simp [hv] at hTwo)).symm
    have hMem (i : ℕ) (hi : i < l.length) : l[i] ∈ c.1.support := by
      rw [← hFinset,List.mem_toFinset]
      exact List.getElem_mem hi
    have hNoTwo : l.length ≠ 2 := by
      intro hLen
      have h₀ : 0 < l.length := by omega
      have h₁ : 1 < l.length := by omega
      have ha : c.1 l[0] = l[1] := by
        simpa only [hPerm,hLen,Nat.zero_add,Nat.reduceMod] using
          List.formPerm_apply_getElem l hNodup 0 h₀
      have hb : c.1 l[1] = l[0] := by
        simpa only [hPerm,hLen,Nat.reduceAdd,Nat.reduceMod] using
          List.formPerm_apply_getElem l hNodup 1 h₁
      have hpa := (hC.2 _ (hMem 0 h₀)).symm.trans ha
      have hpb := (hC.2 _ (hMem 1 h₁)).symm.trans hb
      exact (hP l[0]).2 (hpa ▸ hpb)
    refine ⟨l,hNodup,by omega,hFinset,?_⟩
    unfold followsCycle
    intro i hi
    rw [← List.formPerm_apply_getElem l hNodup i hi, hPerm, hC.2 _ (hMem i hi)]
    exact (hP l[i]).1
  choose lists hNodup hLen hFinset hCycle using hList
  have hInjective : Function.Injective lists := by
    intro a b hEq
    by_contra hNe
    have hVal : a.1 ≠ b.1 := fun h => hNe (Subtype.ext h)
    have hDisjoint := hDisj a.property b.property hVal
    have hSame : a.1.support = b.1.support := by rw [← hFinset a,← hFinset b,hEq]
    have hIndex : 0 < (lists a).length := by have h := hLen a; omega
    have hMember : (lists a)[0] ∈ a.1.support := by
      rw [← hFinset a,List.mem_toFinset]
      exact List.getElem_mem hIndex
    exact Finset.disjoint_left.mp hDisjoint hMember (hSame ▸ hMember)
  let listEmbedding : U ↪ List (Fin n) := ⟨lists,hInjective⟩
  let L := U.attach.map listEmbedding
  have hL {l : List (Fin n)} : l ∈ L ↔ ∃ c : U, lists c = l := by simp [L,listEmbedding]
  refine ⟨L,?_,?_,?_⟩
  · ext v
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    obtain ⟨c,hc,hv⟩ := Finset.mem_biUnion.mp (show v ∈ U.biUnion Equiv.Perm.support by simp [hSupport])
    exact ⟨lists ⟨c,hc⟩,hL.mpr ⟨⟨c,hc⟩,rfl⟩,by simpa only [hFinset] using hv⟩
  · intro a ha b hb hNe
    obtain ⟨c,rfl⟩ := hL.mp ha
    obtain ⟨d,rfl⟩ := hL.mp hb
    change Disjoint (lists c).toFinset (lists d).toFinset
    rw [hFinset,hFinset]
    exact hDisj c.property d.property (fun h => hNe (congrArg lists (Subtype.ext h)))
  · intro l hl
    obtain ⟨c,rfl⟩ := hL.mp hl
    exact ⟨hNodup c,hLen c,hCycle c⟩

#print axioms quartic_spanning_cycle_lists

end WeissExecutableCount
