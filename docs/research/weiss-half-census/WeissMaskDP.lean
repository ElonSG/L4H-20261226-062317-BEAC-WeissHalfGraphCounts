import WeissMaskSubsets

open scoped Sym2 BigOperators

namespace WeissExecutableCount

private def maskProper (n s : ℕ) (r : Fin n) : Finset ℕ :=
  (Finset.range s).filter fun t => t &&& s = t ∧ t.testBit r.val = true

private theorem maskProper_eq {n s : ℕ} (hs : s < 2^n) (r : Fin n) :
    (maskProper n s r).image (asVertices n) = properRootSubsets (asVertices n s) r := by
  ext T
  simp only [Finset.mem_image, maskProper, Finset.mem_filter, Finset.mem_range,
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

private theorem lookup_good {n : ℕ} (E : EdgeSet n) (s : ℕ) (a : Array ℕ)
    (hA : ∀ t < s, a[t]?.getD 0 = connectedCountOn (asVertices n t) E)
    (hN : s < 2^n) {r : Fin n} (hR : r ∈ asVertices n s) :
    (2 ^ (internal (asVertices n s) E).card -
      ∑ t ∈ maskProper n s r, a[t]?.getD 0 * 2 ^ (internal (asVertices n (s ^^^ t)) E).card) =
      connectedCountOn (asVertices n s) E := by
  rw [count_root_recursion E hR, ← maskProper_eq hN r]
  apply congrArg (fun x : ℕ => 2 ^ (internal (asVertices n s) E).card - x)
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨ht, hBit, _⟩ := Finset.mem_filter.mp ht
    have hts := Finset.mem_range.mp ht
    rw [hA t hts, mask_sdiff hBit]
  · intro t ht u hu he
    have hst := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1).trans hN
    have hsu := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1).trans hN
    have he' := congrArg packVertices he
    simpa only [pack_decode hst,pack_decode hsu] using he'

private def cachedStep {n : ℕ} (E : EdgeSet n) (s : ℕ) (a : Array ℕ) : ℕ :=
  let S := asVertices n s
  if h : S.Nonempty then
    let r := S.min' h
    2 ^ (internal S E).card -
      ∑ t ∈ maskProper n s r, a[t]?.getD 0 * 2 ^ (internal (asVertices n (s ^^^ t)) E).card
  else 0

private theorem cachedStep_correct {n : ℕ} (E : EdgeSet n) (s : ℕ) (a : Array ℕ)
    (hA : ∀ t < s, a[t]?.getD 0 = connectedCountOn (asVertices n t) E)
    (hN : s < 2^n) : cachedStep E s a = connectedCountOn (asVertices n s) E := by
  by_cases h : (asVertices n s).Nonempty
  · simpa only [cachedStep, dite_eq_left h] using lookup_good E s a hA hN (Finset.min'_mem _ h)
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [cachedStep, dite_eq_right h]
    rw [hEmpty, connectedCountOn, connectedChoices]
    have hh : ((internal (∅ : VertexSet n) E).powerset.filter (connectedOn ∅)) = ∅ := by
      ext F
      simp [connectedOn]
    simp [hh]

private def cachedTable {n : ℕ} (E : EdgeSet n) : ℕ → Array ℕ
  | 0 => #[]
  | s+1 =>
    let a := cachedTable E s
    a.push (cachedStep E s a)

private theorem cachedTable_size {n : ℕ} (E : EdgeSet n) (s : ℕ) :
    (cachedTable E s).size = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [cachedTable,ih]

private theorem cachedTable_correct {n : ℕ} (E : EdgeSet n) (s : ℕ) (hN : s ≤ 2^n) :
    ∀ t < s, (cachedTable E s)[t]?.getD 0 = connectedCountOn (asVertices n t) E := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsize := cachedTable_size E s
    intro t ht
    by_cases ht' : t < s
    · rw [cachedTable, Array.getElem?_push]
      simp only [hsize, ite_eq_right (ne_of_lt ht')]
      exact ih (Nat.le_of_succ_le hN) t ht'
    · have htS : t = s := by omega
      subst t
      rw [cachedTable, Array.getElem?_push, hsize, ite_eq_left rfl]
      change cachedStep E s (cachedTable E s) = _
      exact cachedStep_correct E s _ (ih (Nat.le_of_succ_le hN)) (by omega)

private theorem decode_full_mask (n : ℕ) : asVertices n (2^n-1) = Finset.univ := by
  ext v
  simp [asVertices]

def cachedRootCount {n : ℕ} (E : EdgeSet n) : ℕ := (cachedTable E (2^n))[2^n-1]?.getD 0

theorem cachedRootCount_eq {n : ℕ} (E : EdgeSet n) : cachedRootCount E = connectedCount E := by
  rw [cachedRootCount, cachedTable_correct E (2^n) (by rfl) _ (by
    have h : 0 < 2^n := Nat.two_pow_pos n
    omega), decode_full_mask, connectedCountOn_univ]

#print axioms cachedRootCount_eq

end WeissExecutableCount
