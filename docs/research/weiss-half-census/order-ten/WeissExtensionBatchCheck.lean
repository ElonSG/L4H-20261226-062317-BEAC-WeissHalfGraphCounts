import WeissNeighborhoodRows

open scoped BigOperators

namespace WeissExecutableCount

def extensionRows (n : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ)) : List ℤ :=
  neighborhoodRows n fun t => (pageRead weights t : ℤ) * readInverse inverse ((2^n-1) ^^^ t)

private theorem asVertices_full (n : ℕ) : asVertices n (2^n-1) = Finset.univ := by
  ext v
  simp [asVertices]

private theorem submaskSet_full (n : ℕ) : submaskSet n (2^n-1) = Finset.range (2^n) := by
  have hFull : 2^n-1 < 2^n := by have h := Nat.two_pow_pos n; omega
  ext t
  rw [mem_submaskSet hFull, Finset.mem_range]
  constructor
  · intro h
    calc
      t = t &&& (2^n-1) := h.symm
      _ ≤ 2^n-1 := Nat.and_le_right
      _ < 2^n := hFull
  · intro ht
    exact (mask_subset ht).mp (by simp [asVertices_full])

theorem extensionRows_get (n mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (hW : checkWeights n mask (flatCounts n weights) = true)
    (hI : checkInverse n weights inverse = true) (s : ℕ) (hs : s < 2^n) :
    (extensionRows n weights inverse)[s]?.getD 0 =
      connectedCount (extendEdges (maskEdges n mask) (asVertices n s)) := by
  rw [extensionRows, neighborhoodRows_get _ _ _ hs, neighborhoodTransform_sum,
    connected_extensions_via_inverse _ _ _ (checkInverse_correct n mask weights inverse hW hI)]
  have hFull : 2^n-1 < 2^n := by have h := Nat.two_pow_pos n; omega
  have hSum := sumAsVertices hFull (fun T =>
    parentWeight (maskEdges n mask) T * 2 ^ (T ∩ asVertices n s).card *
      readInverse inverse (packVertices (Finset.univ \ T)))
  rw [asVertices_full, submaskSet_full] at hSum
  rw [← hSum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hWeight := checkWeights_correct n mask _ hW ht'
  have hFlat : (flatCounts n weights)[t]?.getD 0 = pageRead weights t := by simp [flatCounts, ht']
  rw [hFlat] at hWeight
  have hSub : t &&& (2^n-1) = t := (mask_subset ht').mp (by simp [asVertices_full])
  have hComp := mask_sdiff (n := n) hSub
  rw [asVertices_full] at hComp
  simp only [parentWeight, hWeight, Nat.cast_pow, Nat.cast_ofNat, ← hComp,
    pack_decode (Nat.xor_lt_two_pow hFull ht')]
  rw [Finset.inter_comm (asVertices n s) (asVertices n t)]
  ring

#print axioms extensionRows_get

end WeissExecutableCount
