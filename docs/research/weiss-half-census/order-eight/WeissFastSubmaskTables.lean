import WeissFastCountTables
import WeissSubmaskEnum

open scoped Sym2 BigOperators

namespace WeissExecutableCount

private def properSubmasks (n s r : ℕ) : Finset ℕ :=
  (submaskSet n s).filter fun t => t ≠ s ∧ t.testBit r = true

private theorem properSubmasks_eq {n s : ℕ} (h : s < 2^n) (r : Fin n) :
    properSubmasks n s r.val = stepMaskProper n s r := by
  ext t
  simp only [properSubmasks,Finset.mem_filter,mem_submaskSet h,stepMaskProper,Finset.mem_range]
  constructor
  · rintro ⟨hSub,hNe,hRoot⟩
    have hLe : t ≤ s := by rw [← hSub]; exact Nat.and_le_right
    exact ⟨lt_of_le_of_ne hLe hNe,hSub,hRoot⟩
  · rintro ⟨hLt,hSub,hRoot⟩
    exact ⟨hSub,ne_of_lt hLt,hRoot⟩

private def stepSubmask (n s : ℕ) (counts weights : Array ℕ) : ℕ :=
  if s = 0 then 0 else
    weights[s]?.getD 0 -
      ∑ t ∈ properSubmasks n s s.log2, counts[t]?.getD 0 * weights[s ^^^ t]?.getD 0

private theorem stepSubmask_correct (n mask s : ℕ) (counts weights : Array ℕ)
    (hW : checkWeights n mask weights = true)
    (hC : ∀ t < s, counts[t]?.getD 0 = connectedCountOn (asVertices n t) (maskEdges n mask))
    (hN : s < 2^n) :
    stepSubmask n s counts weights = connectedCountOn (asVertices n s) (maskEdges n mask) := by
  by_cases h : s = 0
  · subst s
    simp only [stepSubmask]
    have hEmpty : asVertices n 0 = ∅ := by ext v; simp [asVertices]
    rw [hEmpty, connectedCountOn, connectedChoices]
    have hh : ((internal (∅ : VertexSet n) (maskEdges n mask)).powerset.filter (connectedOn ∅)) = ∅ := by
      ext F
      simp [connectedOn]
    simp [hh]
  · have hBit := Nat.testBit_log2 h
    have hRoot : s.log2 < n := by
      by_contra! hn
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      rw [Nat.testBit_lt_two_pow (hN.trans_le hp)] at hBit
      contradiction
    let root : Fin n := ⟨s.log2,hRoot⟩
    have hr : root ∈ asVertices n s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hBit⟩
    simp only [stepSubmask,ite_eq_right h]
    change weights[s]?.getD 0 -
      (∑ t ∈ properSubmasks n s root.val, counts[t]?.getD 0 * weights[s ^^^ t]?.getD 0) = _
    rw [properSubmasks_eq hN root, checkWeights_correct n mask weights hW hN,
      count_root_recursion _ hr, ← stepMaskProper_eq hN root]
    apply congrArg (fun x : ℕ => 2 ^ (internal (asVertices n s) (maskEdges n mask)).card - x)
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht,hst,_⟩ := Finset.mem_filter.mp ht
      have htt := Finset.mem_range.mp ht
      rw [hC t htt, checkWeights_correct n mask weights hW (Nat.xor_lt_two_pow hN (htt.trans hN)),
        mask_sdiff hst]
    · intro t ht u hu he
      have ht' := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1).trans hN
      have hu' := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1).trans hN
      simpa only [pack_decode ht',pack_decode hu'] using congrArg packVertices he

def checkSubmaskTable (n mask : ℕ) (weights counts : Array ℕ) : Bool :=
  checkWeights n mask weights &&
    ((List.range (2^n)).all fun s => counts[s]?.getD 0 == stepSubmask n s counts weights)

theorem checkSubmaskTable_correct (n mask : ℕ) (weights counts : Array ℕ)
    (h : checkSubmaskTable n mask weights counts = true) :
    counts[2^n-1]?.getD 0 = connectedCount (maskEdges n mask) := by
  simp only [checkSubmaskTable, Bool.and_eq_true] at h
  have hAll (s : ℕ) (hs : s < 2^n) :
      counts[s]?.getD 0 = connectedCountOn (asVertices n s) (maskEdges n mask) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have hr := List.all_eq_true.mp h.2 s (List.mem_range.mpr hs)
      simp only [beq_iff_eq] at hr
      rw [hr]
      exact stepSubmask_correct n mask s counts weights h.1 (fun t ht => ih t ht (ht.trans hs)) hs
  have hFull : asVertices n (2^n-1) = Finset.univ := by
    ext v
    simp [asVertices]
  rw [hAll _ (by
    have h : 0 < 2^n := Nat.two_pow_pos n
    omega), hFull, connectedCountOn_univ]

#print axioms checkSubmaskTable_correct

end WeissExecutableCount
