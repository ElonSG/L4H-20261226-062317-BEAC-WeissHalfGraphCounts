import WeissExtensionConvolution
import WeissPagedTableCheck
import WeissSubmaskList

open scoped BigOperators

namespace WeissExecutableCount

private def weightBits (n s : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun v => s.testBit v.val

private def checkWeightPageEntry (n mask s : ℕ) (weights : PagedCounts) : Bool :=
  match (weightBits n s).head? with
  | none => pageRead weights s == 1
  | some v =>
    let rem := s ^^^ (2 ^ v.val)
    let incident := (weightBits n rem).countP fun u => maskAdj mask u v
    pageRead weights s == pageRead weights rem * 2^incident

def checkWeightPages (n mask : ℕ) (weights : PagedCounts) : Bool :=
  (List.range (2 ^ n)).all fun s => checkWeightPageEntry n mask s weights

theorem checkWeightPages_sound (n mask : ℕ) (weights : PagedCounts)
    (h : checkWeightPages n mask weights = true) :
    checkWeights n mask (flatCounts n weights) = true := by
  unfold checkWeights
  apply List.all_eq_true.mpr
  intro s hs
  have hWeight := List.all_eq_true.mp h s hs
  have hn := List.mem_range.mp hs
  have hFlat {t : ℕ} (ht : t < 2^n) :
      (flatCounts n weights)[t]?.getD 0 = pageRead weights t := by simp [flatCounts, ht]
  change (match (weightBits n s).head? with
    | none => (flatCounts n weights)[s]?.getD 0 == 1
    | some v =>
      let rem := s ^^^ (2 ^ v.val)
      let incident := (weightBits n rem).countP fun u => maskAdj mask u v
      (flatCounts n weights)[s]?.getD 0 == (flatCounts n weights)[rem]?.getD 0 * 2 ^ incident) = true
  unfold checkWeightPageEntry at hWeight
  cases hHead : (weightBits n s).head? with
  | none => simpa only [hHead, hFlat hn] using hWeight
  | some v =>
    have hPow := Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt
    have hRem := Nat.xor_lt_two_pow hn hPow
    simpa only [hHead, hFlat hn, hFlat hRem] using hWeight

def readInverse (a : Array (Array ℤ)) (s : ℕ) : ℤ :=
  ((a[s / 16]?.getD #[])[s % 16]?).getD 0

def checkInverse (n : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ)) : Bool :=
  (List.range (2 ^ n)).all fun s =>
    ((submaskList n s).map fun t => (pageRead weights t : ℤ) * readInverse inverse (s ^^^ t)).sum ==
      if s = 0 then 1 else 0

theorem sumAsVertices {n s : ℕ} (hs : s < 2 ^ n) (f : VertexSet n → ℤ) :
    ∑ t ∈ submaskSet n s, f (asVertices n t) = ∑ T ∈ (asVertices n s).powerset, f T := by
  apply Finset.sum_bij' (fun t _ => asVertices n t) (fun T _ => packVertices T)
  · intro t ht
    have hBit := (mem_submaskSet hs t).mp ht
    have ht' : t < 2 ^ n := by
      calc
        t = t &&& s := hBit.symm
        _ ≤ s := Nat.and_le_right
        _ < 2 ^ n := hs
    exact Finset.mem_powerset.mpr ((mask_subset ht').mpr hBit)
  · intro T hT
    apply (mem_submaskSet hs _).mpr
    apply (mask_subset (pack_lt T)).mp
    simpa [decode_pack] using Finset.mem_powerset.mp hT
  · intro t ht
    have hb := (mem_submaskSet hs t).mp ht
    apply pack_decode
    calc
      t = t &&& s := hb.symm
      _ ≤ s := Nat.and_le_right
      _ < 2 ^ n := hs
  · intro T _
    exact decode_pack T
  · intro t _
    rfl

theorem checkInverse_correct (n mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (hW : checkWeights n mask (flatCounts n weights) = true)
    (hI : checkInverse n weights inverse = true) :
    subsetConvolution (parentWeight (maskEdges n mask)) (fun S => readInverse inverse (packVertices S)) =
      subsetDelta := by
  funext S
  let s := packVertices S
  have hs : s < 2 ^ n := pack_lt S
  have h := List.all_eq_true.mp hI s (List.mem_range.mpr hs)
  simp only [beq_iff_eq, sum_submaskList] at h
  have hSum := sumAsVertices hs (fun T =>
    parentWeight (maskEdges n mask) T * readInverse inverse (packVertices (asVertices n s \ T)))
  have hWeight {t : ℕ} (ht : t < 2 ^ n) :
      (pageRead weights t : ℤ) = parentWeight (maskEdges n mask) (asVertices n t) := by
    have hWeight := checkWeights_correct n mask _ hW ht
    have hFlat : (flatCounts n weights)[t]?.getD 0 = pageRead weights t := by
      simp [flatCounts, ht]
    rw [hFlat] at hWeight
    simp only [parentWeight, hWeight, Nat.cast_pow, Nat.cast_ofNat]
  have hTerm (t : ℕ) (ht : t ∈ submaskSet n s) :
      (pageRead weights t : ℤ) * readInverse inverse (s ^^^ t) =
      parentWeight (maskEdges n mask) (asVertices n t) *
        readInverse inverse (packVertices (asVertices n s \ asVertices n t)) := by
    have htSub := (mem_submaskSet hs t).mp ht
    have ht' : t < 2 ^ n := by
      calc
        t = t &&& s := htSub.symm
        _ ≤ s := Nat.and_le_right
        _ < 2 ^ n := hs
    rw [hWeight ht', ← mask_sdiff htSub, pack_decode (Nat.xor_lt_two_pow hs ht')]
  rw [Finset.sum_congr rfl hTerm, hSum] at h
  have hEmpty : s = 0 ↔ S = ∅ := by
    constructor
    · intro hz
      have hDecode : asVertices n s = S := decode_pack S
      rw [hz] at hDecode
      simpa [asVertices] using hDecode.symm
    · rintro rfl
      simp [s, packVertices]
  simpa only [s, decode_pack, subsetConvolution, subsetDelta, hEmpty] using h

#print axioms checkInverse_correct

end WeissExecutableCount
