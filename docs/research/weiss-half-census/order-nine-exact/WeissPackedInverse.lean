import WeissExtensionInverseCheck
import WeissPackedDigit
import WeissTernaryIndex

open scoped BigOperators

namespace WeissExecutableCount

private def packDense (base n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range (2^n)).map (fun s => f s * base ^ ternaryIndex n s)).sum

private theorem packDense_eq (base n : ℕ) (f : ℕ → ℕ) :
    packDense base n f = packTerms base (Finset.range (2^n)) f (ternaryIndex n) := by
  unfold packDense packTerms
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  rfl

private theorem restrictProducts {n s : ℕ} (hs : s < 2^n) (f g : ℕ → ℕ) :
    ∑ p ∈ ((Finset.range (2^n)) ×ˢ (Finset.range (2^n))).filter
        (fun p => ternaryIndex n p.1 + ternaryIndex n p.2 = ternaryIndex n s), f p.1 * g p.2 =
      ∑ t ∈ submaskSet n s, f t * g (s ^^^ t) := by
  apply Finset.sum_bij' (fun p _ => p.1) (fun t _ => (t,s ^^^ t))
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact (mem_submaskSet hs a).mpr ((ternaryIndex_sum_iff_submask h.1.1 h.1.2 hs).mp h.2).1
  · intro t h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hBit := (mem_submaskSet hs t).mp h
    have ht : t < 2^n := by
      calc
        t = t &&& s := hBit.symm
        _ ≤ s := Nat.and_le_right
        _ < _ := hs
    have hb := Nat.xor_lt_two_pow hs ht
    exact ⟨⟨ht,hb⟩,(ternaryIndex_sum_iff_submask ht hb hs).mpr ⟨hBit,rfl⟩⟩
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact Prod.ext rfl ((ternaryIndex_sum_iff_submask h.1.1 h.1.2 hs).mp h.2).2.symm
  · intro t _
    rfl
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    rw [← ((ternaryIndex_sum_iff_submask h.1.1 h.1.2 hs).mp h.2).2]

private theorem packedConvolutionDigit {base n s : ℕ}
    (hBase : 0 < base) (hs : s < 2^n)
    (f g : ℕ → ℕ)
    (hBound : (∑ t ∈ Finset.range (2^n), f t) * (∑ t ∈ Finset.range (2^n), g t) < base) :
    packedDigit base (packDense base n f * packDense base n g) (ternaryIndex n s) =
      ∑ t ∈ submaskSet n s, f t * g (s ^^^ t) := by
  rw [packDense_eq, packDense_eq, packTerms_mul, packedDigit_terms hBase, restrictProducts hs]
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact hBound

private def coeffSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range (2^n)).map f).sum

private theorem coeffSum_eq (n : ℕ) (f : ℕ → ℕ) :
    coeffSum n f = ∑ t ∈ Finset.range (2^n), f t := by
  unfold coeffSum
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  rfl

private def indexMask (n width : ℕ) : ℕ :=
  (List.range (2^n)).foldr
    (fun s acc => ((2^width-1) <<< (width * ternaryIndex n s)) ||| acc) 0

private theorem mask_has_bit (n width s j : ℕ) (hs : s < 2^n) (hj : j < width) :
    (indexMask n width).testBit (width * ternaryIndex n s + j) = true := by
  let p := width * ternaryIndex n s + j
  let term := fun a => (2^width-1) <<< (width * ternaryIndex n a)
  have hTerm : (term s).testBit p = true := by
    simp [term, p, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hj]
  have hasTerm (l : List ℕ) (hl : s ∈ l) :
      (l.foldr (fun a acc => term a ||| acc) 0).testBit p = true := by
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rw [List.foldr_cons, Nat.testBit_or]
      rcases List.mem_cons.mp hl with rfl | hm
      · simp [hTerm]
      · simp [ih hm]
  exact hasTerm _ (List.mem_range.mpr hs)

private theorem packedAgreement {n width p m s : ℕ} (hW : 0 < width)
    (hs : s < 2^n) (hz : s ≠ 0)
    (h : indexMask n width &&& (p ^^^ m) = 1) :
    packedDigit (2^width) p (ternaryIndex n s) =
      packedDigit (2^width) m (ternaryIndex n s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [packedDigit, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hj : j < width
  · have hIndex : 0 < ternaryIndex n s := by
      by_contra! hh
      have hZero (k : ℕ) : ternaryIndex k 0 = 0 := by
        induction k with
        | zero => rfl
        | succ k ih => simp [ternaryIndex, ih]
      have hPos := Nat.two_pow_pos n
      have hEq : ternaryIndex n 0 + ternaryIndex n 0 = ternaryIndex n s := by
        rw [hZero, Nat.le_zero.mp hh]
      have hComp := ((ternaryIndex_sum_iff_submask hPos hPos hs).mp hEq).2
      exact hz (by simpa using hComp.symm)
    have hPos : 0 < width * ternaryIndex n s + j :=
      (Nat.mul_pos hW hIndex).trans_le (Nat.le_add_right _ _)
    have hb := congrArg (fun a => a.testBit (width * ternaryIndex n s + j)) h
    rw [Nat.testBit_and, Nat.testBit_xor, mask_has_bit _ _ _ _ hs hj] at hb
    have hOne : (1 : ℕ).testBit (width * ternaryIndex n s + j) = false := by
      rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
      simp [Ne.symm (Nat.ne_of_gt hPos)]
    rw [hOne, Bool.true_and] at hb
    have hh : p.testBit (width * ternaryIndex n s + j) =
        m.testBit (width * ternaryIndex n s + j) := by
      cases hp : p.testBit (width * ternaryIndex n s + j) <;>
        cases hm : m.testBit (width * ternaryIndex n s + j) <;> simp_all
    simpa [hj] using hh
  · simp [hj]

def checkPackedInverse (n width : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ)) : Bool :=
  let base := (2 : ℕ)^width
  let W := pageRead weights
  let P := fun s => (readInverse inverse s).toNat
  let M := fun s => (-readInverse inverse s).toNat
  W 0 == 1 && readInverse inverse 0 == 1 &&
  coeffSum n W * coeffSum n P < base &&
  coeffSum n W * coeffSum n M < base &&
  let prodP := packDense base n W * packDense base n P
  let prodM := packDense base n W * packDense base n M
  indexMask n width &&& (prodP ^^^ prodM) == 1

theorem checkPackedInverse_sound (n width : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (h : checkPackedInverse n width weights inverse = true) :
    checkInverse n weights inverse = true := by
  simp only [checkPackedInverse, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, coeffSum_eq] at h
  obtain ⟨⟨⟨⟨hW0,hI0⟩,hP⟩,hM⟩,hRows⟩ := h
  have hn : 0 < 2^n := Nat.two_pow_pos n
  have hWidth : 0 < width := by
    by_contra! hN
    have h0 : 0 ∈ Finset.range (2^n) := Finset.mem_range.mpr hn
    have hleW := Finset.single_le_sum (f := pageRead weights) (fun _ _ => Nat.zero_le _) h0
    have hleP := Finset.single_le_sum (f := fun s => (readInverse inverse s).toNat)
      (fun _ _ => Nat.zero_le _) h0
    rw [hW0] at hleW
    rw [hI0] at hleP
    have ht := Nat.mul_le_mul hleW hleP
    rw [Nat.le_zero.mp hN, pow_zero] at hP
    exact (not_lt_of_ge ht) hP
  unfold checkInverse
  apply List.all_eq_true.mpr
  intro s hs
  have hs' := List.mem_range.mp hs
  simp only [beq_iff_eq, sum_submaskList]
  by_cases hz : s = 0
  · subst s
    have hEmpty : submaskSet n 0 = {0} := by ext; simp [mem_submaskSet hn, eq_comm]
    simp [hEmpty, hW0, hI0]
  have he := packedAgreement hWidth hs' hz hRows
  rw [packedConvolutionDigit (Nat.two_pow_pos width) hs' _ _ hP,
    packedConvolutionDigit (Nat.two_pow_pos width) hs' _ _ hM] at he
  have he' : (∑ t ∈ submaskSet n s, (pageRead weights t : ℤ) * (readInverse inverse (s ^^^ t)).toNat) =
      (∑ t ∈ submaskSet n s, (pageRead weights t : ℤ) * (-readInverse inverse (s ^^^ t)).toNat) := by
    exact_mod_cast he
  have hsum :
      (∑ t ∈ submaskSet n s, (pageRead weights t : ℤ) * readInverse inverse (s ^^^ t)) =
        (∑ t ∈ submaskSet n s, (pageRead weights t : ℤ) * (readInverse inverse (s ^^^ t)).toNat) -
        (∑ t ∈ submaskSet n s, (pageRead weights t : ℤ) * (-readInverse inverse (s ^^^ t)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    let k := readInverse inverse (s ^^^ t)
    have hk : (k.toNat : ℤ) - ((-k).toNat : ℤ) = k := by
      by_cases hNeg : 0 ≤ k
      · simp [Int.toNat_of_nonpos (Int.neg_nonpos_of_nonneg hNeg), Int.toNat_of_nonneg hNeg]
      · have hLe : k ≤ 0 := by omega
        have hn : 0 ≤ -k := by omega
        simp [Int.toNat_of_nonpos hLe, Int.toNat_of_nonneg hn]
    rw [← mul_sub, hk]
  rw [hsum, he', sub_self, ite_eq_right hz]

#print axioms checkPackedInverse_sound

end WeissExecutableCount
