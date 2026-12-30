import WeissCycleWindow
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open SimpleGraph

namespace WeissExecutableCount

theorem large_block_has_three_internal_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) (A : Finset (Fin n))
    (hLarge : n < 2*A.card) (hOuter : ∀ v ∉ A, 2 ≤ ((G.neighborFinset v) \ A).card) :
    ∃ v ∈ A, 3 ≤ ((G.neighborFinset v) ∩ A).card := by
  classical
  by_contra! hNone
  let B : Finset (Fin n) := Finset.univ \ A
  have hLow (v : Fin n) (hv : v ∈ A) : 2 ≤ (B.bipartiteAbove G.Adj v).card := by
    have hEq : B.bipartiteAbove G.Adj v = G.neighborFinset v \ A := by
      ext w
      simp [B,Finset.bipartiteAbove,and_comm]
    rw [hEq]
    have hCard := Finset.card_sdiff_add_card_inter (G.neighborFinset v) A
    rw [G.card_neighborFinset_eq_degree,hReg] at hCard
    have hInner := hNone v hv
    omega
  have hHigh (w : Fin n) (hw : w ∈ B) : (A.bipartiteBelow G.Adj w).card ≤ 2 := by
    have hEq : A.bipartiteBelow G.Adj w = G.neighborFinset w ∩ A := by
      ext v
      simp [Finset.bipartiteBelow,and_comm,SimpleGraph.adj_comm]
    rw [hEq]
    have hCard := Finset.card_sdiff_add_card_inter (G.neighborFinset w) A
    rw [G.card_neighborFinset_eq_degree,hReg] at hCard
    have hOutside := hOuter w (Finset.mem_sdiff.mp hw).2
    omega
  have hCount := Finset.card_nsmul_le_card_nsmul G.Adj (s := A) (t := B) hLow hHigh
  change A.card*2 ≤ B.card*2 at hCount
  have hB : B.card+A.card = n := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) A
    simpa [B] using h
  omega

def hasCyclicChord {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  ∃ (a b : ℕ) (hb : b < l.length) (hab : a+1 < b),
    b+1 < a+l.length ∧ G.Adj (l[a]'(by omega)) (l[b]'hb)

theorem cyclicChord_of_three_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : List (Fin n))
    (v : Fin n) (hv : v ∈ l.toFinset) (hDegree : 3 ≤ (G.neighborFinset v ∩ l.toFinset).card) :
    hasCyclicChord G l := by
  classical
  obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp hv)
  let a := if i.val = 0 then l.length-1 else i.val-1
  let b := if i.val+1 < l.length then i.val+1 else 0
  have ha : a < l.length := by dsimp only [a]; split_ifs <;> omega
  have hb : b < l.length := by dsimp only [b]; split_ifs <;> omega
  by_contra hNo
  have hSub : G.neighborFinset v ∩ l.toFinset ⊆ {l[a]'ha,l[b]'hb} := by
    intro w hw
    obtain ⟨hAdj,hwL⟩ := Finset.mem_inter.mp hw
    obtain ⟨j,hj⟩ := List.get_of_mem (List.mem_toFinset.mp hwL)
    have hAdjacent : G.Adj l[i.val] l[j.val] := by
      change G.Adj (l.get i) (l.get j)
      rw [hi,hj]
      exact (G.mem_neighborFinset v w).mp hAdj
    have hNe : i.val ≠ j.val := fun e => G.irrefl (Fin.ext e ▸ hAdjacent)
    have hIndices : j.val = a ∨ j.val = b := by
      by_contra! hOther
      apply hNo
      obtain ⟨hJA,hJB⟩ := hOther
      dsimp only [a,b] at hJA hJB
      split_ifs at hJA hJB <;>
        rcases lt_or_gt_of_ne hNe with hLt | hGt
      all_goals first
        | exact ⟨i.val,j.val,j.isLt,by omega,by omega,hAdjacent⟩
        | exact ⟨j.val,i.val,i.isLt,by omega,by omega,hAdjacent.symm⟩
    rw [← hj]
    rcases hIndices with h | h
    · have hEq : l.get j = l[a]'ha := by simp only [List.get_eq_getElem,h]
      exact Finset.mem_insert.mpr (.inl hEq)
    · have hEq : l.get j = l[b]'hb := by simp only [List.get_eq_getElem,h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hEq)
  have hCard := Finset.card_le_card hSub
  have hPair : ({l[a]'ha,l[b]'hb} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans_eq (by simp)
  omega

#print axioms large_block_has_three_internal_neighbors
#print axioms cyclicChord_of_three_neighbors

theorem cycle_has_two_internal_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (Fin n)) (hNodup : l.Nodup) (hLength : 3 ≤ l.length) (hCycle : followsCycle G l)
    (v : Fin n) (hv : v ∈ l.toFinset) : 2 ≤ (G.neighborFinset v ∩ l.toFinset).card := by
  classical
  obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp hv)
  let a := if i.val = 0 then l.length-1 else i.val-1
  let b := (i.val+1)%l.length
  have ha : a < l.length := by dsimp only [a]; split_ifs <;> omega
  have hb : b < l.length := Nat.mod_lt _ (by omega)
  have hNext : (a+1)%l.length = i.val := by
    dsimp only [a]
    split_ifs with h
    · rw [Nat.sub_add_cancel (by omega),Nat.mod_self,h]
    · rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt i.isLt]
  have hab : a ≠ b := by
    dsimp only [a,b]
    by_cases hI : i.val+1 < l.length
    · rw [Nat.mod_eq_of_lt hI]
      split_ifs <;> omega
    · rw [show i.val+1 = l.length by omega,Nat.mod_self]
      split_ifs <;> omega
  have hDistinct : l[a]'ha ≠ l[b]'hb := by
    intro h
    have hEq : (⟨a,ha⟩ : Fin l.length) = ⟨b,hb⟩ := hNodup.injective_get h
    exact hab (congrArg Fin.val hEq)
  have hPrevAdj : G.Adj v (l[a]'ha) := by
    have h := hCycle a ha
    rw [← hi]
    have hIndex : (⟨(a+1)%l.length,Nat.mod_lt _ (by omega)⟩ : Fin l.length) = i :=
      Fin.ext hNext
    have hEq : l[(a+1)%l.length]'(Nat.mod_lt _ (by omega)) = l.get i :=
      congrArg l.get hIndex
    exact hEq ▸ h.symm
  have hNextAdj : G.Adj v (l[b]'hb) := by
    rw [← hi]
    exact hCycle i.val i.isLt
  have hSub : ({l[a]'ha,l[b]'hb} : Finset (Fin n)) ⊆ G.neighborFinset v ∩ l.toFinset := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hPrevAdj,
        List.mem_toFinset.mpr (List.getElem_mem ha)⟩
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hNextAdj,
        List.mem_toFinset.mpr (List.getElem_mem hb)⟩
  simpa only [Finset.card_pair hDistinct] using Finset.card_le_card hSub

theorem longest_cycle_has_chord {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hReg : ∀ v, G.degree v = 4)
    (L : Finset (List (Fin n))) (hCover : L.biUnion List.toFinset = Finset.univ)
    (hDisj : Set.PairwiseDisjoint (↑L : Set (List (Fin n))) List.toFinset)
    (hCycles : ∀ l ∈ L, l.Nodup ∧ 3 ≤ l.length ∧ followsCycle G l)
    (l : List (Fin n)) (hl : l ∈ L) (hLarge : n < 2*l.length) :
    hasCyclicChord G l := by
  classical
  have hOut (v : Fin n) (hv : v ∉ l.toFinset) : 2 ≤ (G.neighborFinset v \ l.toFinset).card := by
    have hAll : v ∈ L.biUnion List.toFinset := by rw [hCover]; exact Finset.mem_univ _
    obtain ⟨m,hm,hvM⟩ := Finset.mem_biUnion.mp hAll
    have hNe : m ≠ l := fun h => hv (h ▸ hvM)
    obtain ⟨hNd,hMin,hCycle⟩ := hCycles m hm
    have hDegree := cycle_has_two_internal_neighbors G m hNd hMin hCycle v hvM
    have hApart := hDisj hm hl hNe
    refine hDegree.trans (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨hwN,hwM⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_sdiff.mpr ⟨hwN,fun hwL => Finset.disjoint_left.mp hApart hwM hwL⟩
  have hLen : l.toFinset.card = l.length := List.toFinset_card_of_nodup (hCycles l hl).1
  obtain ⟨v,hv,hDegree⟩ := large_block_has_three_internal_neighbors G hReg l.toFinset
    (by rw [hLen]; exact hLarge) hOut
  exact cyclicChord_of_three_neighbors G l v hv hDegree

#print axioms cycle_has_two_internal_neighbors
#print axioms longest_cycle_has_chord

end WeissExecutableCount
