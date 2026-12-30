import WeissRootRecursion

open scoped Sym2 BigOperators

namespace WeissExecutableCount

def asVertices (n mask : ℕ) : VertexSet n :=
  Finset.univ.filter fun v => mask.testBit v.val

def packVertices {n : ℕ} (S : VertexSet n) : ℕ :=
  S.fold (· ||| ·) 0 (fun v => 2 ^ v.val)

theorem pack_bit {n : ℕ} (S : VertexSet n) (v : Fin n) :
    (packVertices S).testBit v.val = true ↔ v ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [packVertices]
  | insert w T hw ih =>
    have hPack : packVertices (insert w T) = (2 ^ w.val) ||| packVertices T := by
      simp [packVertices, hw]
    rw [hPack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, Finset.mem_insert]
    simp [Fin.ext_iff, eq_comm]

theorem pack_lt {n : ℕ} (S : VertexSet n) : packVertices S < 2^n := by
  induction S using Finset.induction_on with
  | empty => simp [packVertices]
  | insert w T hw ih =>
    have hPack : packVertices (insert w T) = (2 ^ w.val) ||| packVertices T := by
      simp [packVertices, hw]
    rw [hPack]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) w.isLt) ih

theorem decode_pack {n : ℕ} (S : VertexSet n) : asVertices n (packVertices S) = S := by
  ext v
  simp [asVertices, pack_bit]

theorem pack_decode {n mask : ℕ} (h : mask < 2^n) : packVertices (asVertices n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · apply Bool.eq_iff_iff.mpr
    rw [pack_bit _ ⟨i,hi⟩]
    simp [asVertices]
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((pack_lt _).trans_le hpow),
        Nat.testBit_lt_two_pow (h.trans_le hpow)]

theorem mask_subset {n s t : ℕ} (ht : t < 2^n) :
    asVertices n t ⊆ asVertices n s ↔ t &&& s = t := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < n
    · cases ht' : t.testBit i
      · rfl
      · have hV : (⟨i,hi⟩ : Fin n) ∈ asVertices n t := by simp [asVertices,ht']
        have hs' : s.testBit i = true := (Finset.mem_filter.mp (h hV)).2
        simp [hs']
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (ht.trans_le hpow)]
      rfl
  · intro h v hv
    have ht' : t.testBit v.val = true := (Finset.mem_filter.mp hv).2
    have hs' := congrArg (fun a => a.testBit v.val) h
    simp only [Nat.testBit_and, ht', Bool.true_and] at hs'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩

theorem mask_sdiff {n s t : ℕ} (h : t &&& s = t) :
    asVertices n (s ^^^ t) = asVertices n s \ asVertices n t := by
  ext v
  have hv := congrArg (fun a => a.testBit v.val) h
  simp only [Nat.testBit_and] at hv
  simp only [asVertices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Nat.testBit_xor]
  cases ht : t.testBit v.val <;> cases hs : s.testBit v.val <;> simp_all

#print axioms pack_decode
#print axioms mask_subset

end WeissExecutableCount
