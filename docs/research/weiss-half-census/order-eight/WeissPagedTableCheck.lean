import WeissFastSubmaskTables

open scoped BigOperators

namespace WeissExecutableCount

abbrev PagedCounts := Array (Array ℕ)

def pageRead (a : PagedCounts) (s : ℕ) : ℕ :=
  ((a[s/16]?.getD #[])[s%16]?).getD 0

def flatCounts (n : ℕ) (a : PagedCounts) : Array ℕ :=
  Array.ofFn (fun s : Fin (2^n) => pageRead a s.val)

private theorem flat_read (n : ℕ) (a : PagedCounts) (s : ℕ) (hs : s < 2^n) :
    (flatCounts n a)[s]?.getD 0 = pageRead a s := by
  simp [flatCounts,hs]

private def pageBits (n s : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun v => s.testBit v.val

private def weightCheck (n mask s : ℕ) (weights : PagedCounts) : Bool :=
  match (pageBits n s).head? with
  | none => pageRead weights s == 1
  | some v =>
    let rem := s ^^^ (2 ^ v.val)
    let incident := (pageBits n rem).countP fun u => maskAdj mask u v
    pageRead weights s == pageRead weights rem * 2^incident

private def eligible (n s r : ℕ) : Finset ℕ :=
  (submaskSet n s).filter fun t => t ≠ s ∧ t.testBit r = true

private def countCheck (n s : ℕ) (counts weights : PagedCounts) : Bool :=
  pageRead counts s ==
    if s = 0 then 0 else
      pageRead weights s -
        ∑ t ∈ eligible n s s.log2, pageRead counts t * pageRead weights (s ^^^ t)

def checkPagedTables (n mask : ℕ) (weights counts : PagedCounts) : Bool :=
  (List.range (2^n)).all (fun s => weightCheck n mask s weights) &&
    (List.range (2^n)).all (fun s => countCheck n s counts weights)

private theorem mem_eligible_lt {n s r t : ℕ} (hs : s < 2^n) (ht : t ∈ eligible n s r) : t < s := by
  obtain ⟨hMem,hLt,_⟩ := Finset.mem_filter.mp ht
  have hSub := (mem_submaskSet hs t).mp hMem
  apply lt_of_le_of_ne _ hLt
  rw [← hSub]
  exact Nat.and_le_right

theorem checkPagedTables_transport (n mask : ℕ) (weights counts : PagedCounts)
    (h : checkPagedTables n mask weights counts = true) :
    checkSubmaskTable n mask (flatCounts n weights) (flatCounts n counts) = true := by
  simp only [checkPagedTables, Bool.and_eq_true] at h
  show checkSubmaskTable n mask (flatCounts n weights) (flatCounts n counts) = true
  exact (by
    simp only [checkSubmaskTable, Bool.and_eq_true]
    constructor <;> apply List.all_eq_true.mpr <;> intro s hs
    · have hWeight := List.all_eq_true.mp h.1 s hs
      have hn := List.mem_range.mp hs
      change (match (pageBits n s).head? with
      | none => (flatCounts n weights)[s]?.getD 0 == 1
      | some v =>
        let rem := s ^^^ (2 ^ v.val)
        let incident := (pageBits n rem).countP fun u => maskAdj mask u v
        (flatCounts n weights)[s]?.getD 0 == (flatCounts n weights)[rem]?.getD 0 * 2 ^ incident) = true
      simp only [weightCheck] at hWeight
      cases hhead : (pageBits n s).head? with
      | none => simpa only [hhead,flat_read n weights s hn] using hWeight
      | some v =>
        have hPow := Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt
        have hRem := Nat.xor_lt_two_pow hn hPow
        simpa only [hhead,flat_read n weights s hn, flat_read n weights _ hRem] using hWeight
    · have hCount := List.all_eq_true.mp h.2 s hs
      have hn := List.mem_range.mp hs
      change ((flatCounts n counts)[s]?.getD 0 ==
        if s = 0 then 0 else
          (flatCounts n weights)[s]?.getD 0 -
            ∑ t ∈ eligible n s s.log2,
              (flatCounts n counts)[t]?.getD 0 * (flatCounts n weights)[s ^^^ t]?.getD 0) = true
      unfold countCheck at hCount
      rw [flat_read n counts s hn, flat_read n weights s hn]
      by_cases hzero : s = 0
      · simpa [hzero] using hCount
      · rw [ite_eq_right hzero]
        rw [ite_eq_right hzero] at hCount
        convert hCount using 2
        apply congrArg (fun sum : ℕ => pageRead weights s - sum)
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := (mem_eligible_lt hn ht).trans hn
        rw [flat_read n counts t ht', flat_read n weights _ (Nat.xor_lt_two_pow hn ht')])

theorem checkPagedTables_correct (n mask : ℕ) (weights counts : PagedCounts)
    (h : checkPagedTables n mask weights counts = true) :
    pageRead counts (2^n-1) = connectedCount (maskEdges n mask) := by
  have hc := checkPagedTables_transport n mask weights counts h
  have hEq := checkSubmaskTable_correct n mask _ _ hc
  rw [flat_read n counts _ (by have hp := Nat.two_pow_pos n; omega)] at hEq
  exact hEq

#print axioms checkPagedTables_correct

end WeissExecutableCount
