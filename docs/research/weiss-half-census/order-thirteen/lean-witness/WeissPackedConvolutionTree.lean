import WeissExtensionInverseCheck
import WeissPackedDigit
import WeissTernaryIndex

open scoped BigOperators

namespace WeissExecutableCount

private theorem ternaryIndex_extend_low {n s : ℕ} (hs : s < 2^n) :
    ternaryIndex (n + 1) s = ternaryIndex n s := by
  induction n generalizing s with
  | zero =>
    have hz : s = 0 := by simpa using hs
    subst s
    rfl
  | succ n ih =>
    have hs' : s / 2 < 2^n := by
      rw [pow_succ] at hs
      omega
    change s % 2 + 3 * ternaryIndex (n+1) (s/2) =
      s % 2 + 3 * ternaryIndex n (s/2)
    rw [ih hs']

private theorem ternaryIndex_add_high {n s : ℕ} (hs : s < 2^n) :
    ternaryIndex (n + 1) (2^n+s) = 3^n + ternaryIndex n s := by
  induction n generalizing s with
  | zero =>
    have hz : s = 0 := by simpa using hs
    subst s
    rfl
  | succ n ih =>
    rw [pow_succ] at hs
    have hs' : s / 2 < 2^n := by omega
    change (2^(n+1)+s) % 2 + 3 * ternaryIndex (n+1) ((2^(n+1)+s)/2) =
      3^(n+1) + (s % 2 + 3 * ternaryIndex n (s/2))
    rw [pow_succ (2 : ℕ) n, show (2^n*2+s)%2 = s%2 by omega,
      show (2^n*2+s)/2 = 2^n+s/2 by omega, ih hs', pow_succ]
    ring

private def packDense (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | n+1, f => packDense base n f + base^(3^n) * packDense base n (fun s => f (2^n+s))

private theorem packDense_eq_sum (base n : ℕ) (f : ℕ → ℕ) :
    packDense base n f = ∑ t ∈ Finset.range (2^n), f t * base^(ternaryIndex n t) := by
  induction n generalizing f with
  | zero => simp [packDense, ternaryIndex]
  | succ n ih =>
    rw [packDense, ih, ih, show (2 : ℕ)^(n+1) = 2^n+2^n by rw [pow_succ]; omega,
      Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      rw [ternaryIndex_extend_low (Finset.mem_range.mp ht)]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [ternaryIndex_add_high (Finset.mem_range.mp ht), pow_add]
      ring

private theorem packDense_eq (base n : ℕ) (f : ℕ → ℕ) :
    packDense base n f = packTerms base (Finset.range (2^n)) f (ternaryIndex n) := by
  rw [packDense_eq_sum, packTerms]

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

private def indexMask : ℕ → ℕ → ℕ
  | 0, width => 2^width-1
  | n+1, width =>
    let lower := indexMask n width
    lower ||| (lower <<< (width * 3^n))

private theorem mask_has_bit (n width s j : ℕ) (hs : s < 2^n) (hj : j < width) :
    (indexMask n width).testBit (width * ternaryIndex n s + j) = true := by
  induction n generalizing s with
  | zero => simp [indexMask, ternaryIndex, Nat.testBit_two_pow_sub_one, hj]
  | succ n ih =>
    by_cases hLow : s < 2^n
    · rw [ternaryIndex_extend_low hLow, indexMask, Nat.testBit_or, ih s hLow]
      rfl
    · have hsplit : s = 2^n + (s-2^n) := by omega
      have hHigh : s-2^n < 2^n := by
        rw [pow_succ] at hs
        omega
      have hIndex : ternaryIndex (n+1) s = 3^n + ternaryIndex n (s-2^n) := by
        conv_lhs => rw [hsplit]
        exact ternaryIndex_add_high hHigh
      rw [hIndex, indexMask, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [Nat.mul_add, Nat.add_assoc]
      have hle : width * 3^n ≤ width * 3^n + (width * ternaryIndex n (s-2^n) + j) := by omega
      simp only [hle, decide_true, Bool.true_and, Nat.add_sub_cancel_left,
        ih (s-2^n) hHigh, Bool.or_true]

private theorem packedDigitsEqual {n width p q s : ℕ} (_hW : 0 < width) (hs : s < 2^n)
    (h : indexMask n width &&& (p ^^^ q) = 0) :
    packedDigit (2^width) p (ternaryIndex n s) = packedDigit (2^width) q (ternaryIndex n s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [packedDigit, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j < width
  · have hb := congrArg (fun value : ℕ => value.testBit (width * ternaryIndex n s + j)) h
    rw [Nat.testBit_and, Nat.testBit_xor, mask_has_bit n width s j hs hj] at hb
    simp only [Bool.true_and] at hb
    have hh : p.testBit (width * ternaryIndex n s + j) =
        q.testBit (width * ternaryIndex n s + j) := by
      cases hp : p.testBit (width * ternaryIndex n s + j) <;>
        cases hq : q.testBit (width * ternaryIndex n s + j) <;> simp_all
    simpa [hj] using hh
  · simp [hj]

private theorem packedSingleDigit {base n s : ℕ} (hBase : 0 < base) (hs : s < 2^n)
    (f : ℕ → ℕ) (hBound : (∑ t ∈ Finset.range (2^n), f t) < base) :
    packedDigit base (packDense base n f) (ternaryIndex n s) = f s := by
  have hzero (k : ℕ) : ternaryIndex k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [ternaryIndex,ih]
  have hz := hzero n
  rw [packDense_eq, packedDigit_terms hBase _ _ _ hBound]
  have hFilter :
      (Finset.range (2^n)).filter (fun t => ternaryIndex n t = ternaryIndex n s) = {s} := by
    ext t
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hIndex⟩
      have h := (ternaryIndex_sum_iff_submask ht (Nat.two_pow_pos n) hs).mp (by simpa [hz] using hIndex)
      exact Nat.xor_eq_zero_iff.mp h.2.symm |>.symm
    · intro h
      subst t
      exact ⟨hs,rfl⟩
  rw [hFilter, Finset.sum_singleton]

def checkTreeConvolution (n width : ℕ) (f g expected : ℕ → ℕ) : Bool :=
  let base := (2 : ℕ)^width
  0 < width && coeffSum n f * coeffSum n g < base && coeffSum n expected < base &&
  indexMask n width &&& ((packDense base n f * packDense base n g) ^^^ packDense base n expected) == 0

theorem checkTreeConvolution_sound (n width : ℕ) (f g expected : ℕ → ℕ)
    (h : checkTreeConvolution n width f g expected = true) :
    ∀ s < 2^n, (∑ t ∈ submaskSet n s, f t * g (s ^^^ t)) = expected s := by
  simp only [checkTreeConvolution, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, coeffSum_eq] at h
  obtain ⟨⟨⟨hWidth,hInput⟩,hOutput⟩,hEqual⟩ := h
  intro s hs
  have h := packedDigitsEqual hWidth hs hEqual
  rwa [packedConvolutionDigit (Nat.two_pow_pos _) hs _ _ hInput,
    packedSingleDigit (Nat.two_pow_pos _) hs _ hOutput] at h

#print axioms checkTreeConvolution_sound

end WeissExecutableCount
