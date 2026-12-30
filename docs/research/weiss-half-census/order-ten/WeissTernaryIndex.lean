import WeissSubmaskList

namespace WeissExecutableCount

/-- Encodes the bits as ternary digits, leaving room for sums of two masks without carry. -/
def ternaryIndex : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s => s%2 + 3*ternaryIndex n (s/2)

private def bitDigit (s i : ℕ) : ℕ := if s.testBit i then 1 else 0

private theorem bitDigit_zero (s : ℕ) : bitDigit s 0 = s%2 := by
  unfold bitDigit
  rw [Nat.testBit_zero]
  split <;> simp_all

private theorem bitDigit_succ (s i : ℕ) : bitDigit s (i+1) = bitDigit (s/2) i := by
  simp only [bitDigit, Nat.testBit_add_one]

private theorem ternaryIndex_sum_iff (n a b s : ℕ) :
    ternaryIndex n a + ternaryIndex n b = ternaryIndex n s ↔
      ∀ i < n, bitDigit a i + bitDigit b i = bitDigit s i := by
  induction n generalizing a b s with
  | zero => simp [ternaryIndex]
  | succ n ih =>
    simp only [ternaryIndex]
    constructor
    · intro h i hi
      have hl : a%2 + b%2 = s%2 := by
        have hr := congrArg (· % 3) h
        have hL : a%2 + 3*ternaryIndex n (a/2) + (b%2 + 3*ternaryIndex n (b/2)) =
            (a%2 + b%2) + 3*(ternaryIndex n (a/2) + ternaryIndex n (b/2)) := by ring
        rw [hL, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : a%2+b%2 < 3), Nat.mod_eq_of_lt (by omega : s%2 < 3)] at hr
        exact hr
      have hh : ternaryIndex n (a/2) + ternaryIndex n (b/2) = ternaryIndex n (s/2) := by omega
      cases i with
      | zero => simpa only [bitDigit_zero] using hl
      | succ i => simpa only [bitDigit_succ] using (ih (a/2) (b/2) (s/2)).mp hh i (by omega)
    · intro h
      have hl : a%2 + b%2 = s%2 := by simpa only [bitDigit_zero] using h 0 (by omega)
      have hh : ternaryIndex n (a/2) + ternaryIndex n (b/2) = ternaryIndex n (s/2) := by
        apply (ih (a/2) (b/2) (s/2)).mpr
        intro i hi
        simpa only [bitDigit_succ] using h (i+1) (by omega)
      omega

theorem ternaryIndex_sum_iff_submask {n a b s : ℕ} (ha : a < 2^n) (hb : b < 2^n) (hs : s < 2^n) :
    ternaryIndex n a + ternaryIndex n b = ternaryIndex n s ↔
      a &&& s = a ∧ b = s ^^^ a := by
  rw [ternaryIndex_sum_iff]
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
    · rw [Nat.testBit_and]
      by_cases hi : i < n
      · have hh := h i hi
        cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> cases hs' : s.testBit i <;>
          simp_all [bitDigit]
      · have hp : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
        simp [Nat.testBit_lt_two_pow (ha.trans_le hp)]
    · rw [Nat.testBit_xor]
      by_cases hi : i < n
      · have hh := h i hi
        cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> cases hs' : s.testBit i <;>
          simp_all [bitDigit]
      · have hp : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
        simp [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp),
          Nat.testBit_lt_two_pow (hs.trans_le hp)]
  · rintro ⟨hA,hB⟩ i _
    have hh := congrArg (fun k : ℕ => k.testBit i) hA
    rw [Nat.testBit_and] at hh
    rw [hB]
    unfold bitDigit
    rw [Nat.testBit_xor]
    cases ha' : a.testBit i <;> cases hs' : s.testBit i <;> simp_all

#print axioms ternaryIndex_sum_iff_submask

end WeissExecutableCount
