import WeissPackedConvolutionTree
import WeissTwoRootTransform

open scoped BigOperators

namespace WeissExecutableCount

def rootWeightBitsNat (n x t : ℕ) (weights : PagedCounts) : ℕ :=
  pageRead weights t * 2^(asVertices n t ∩ asVertices n x).card

def checkRootCountTable (n width x : ℕ) (weights rootCounts : PagedCounts) : Bool :=
  checkTreeConvolution n width (pageRead rootCounts) (pageRead weights)
    (fun t => rootWeightBitsNat n x t weights)

private theorem weight_read (n mask : ℕ) (weights : PagedCounts)
    (hW : checkWeights n mask (flatCounts n weights) = true) {t : ℕ} (ht : t < 2^n) :
    (pageRead weights t : ℤ) = parentWeight (maskEdges n mask) (asVertices n t) := by
  have h := checkWeights_correct n mask _ hW ht
  rw [show (flatCounts n weights)[t]?.getD 0 = pageRead weights t by simp [flatCounts,ht]] at h
  simp [parentWeight,h]

private theorem checkRootCountTable_sound (n mask width x : ℕ) (weights rootCounts : PagedCounts)
    (hW : checkWeights n mask (flatCounts n weights) = true)
    (h : checkRootCountTable n width x weights rootCounts = true) :
    subsetConvolution (fun S => (pageRead rootCounts (packVertices S) : ℤ))
      (parentWeight (maskEdges n mask)) =
      fun S => parentWeight (maskEdges n mask) S * 2^(S ∩ asVertices n x).card := by
  funext S
  let s := packVertices S
  have hs : s < 2^n := pack_lt S
  let f : VertexSet n → ℤ := fun T =>
    (pageRead rootCounts (packVertices T) : ℤ) *
      parentWeight (maskEdges n mask) (asVertices n s \ T)
  have hSum := sumAsVertices hs f
  rw [show asVertices n s = S from decode_pack S] at hSum
  have hScalar := congrArg (fun k : ℕ => (k : ℤ)) (checkTreeConvolution_sound _ _ _ _ _ h s hs)
  push_cast at hScalar
  have hTerm (t : ℕ) (ht : t ∈ submaskSet n s) :
      f (asVertices n t) = (pageRead rootCounts t : ℤ) * pageRead weights (s ^^^ t) := by
    have htSub := (mem_submaskSet hs t).mp ht
    have ht' : t < 2^n := by
      calc
        t = t &&& s := htSub.symm
        _ ≤ s := Nat.and_le_right
        _ < 2^n := hs
    dsimp [f]
    rw [weight_read n mask weights hW (Nat.xor_lt_two_pow hs ht'),
      pack_decode ht', mask_sdiff htSub]
  rw [← Finset.sum_congr rfl hTerm, hSum] at hScalar
  rw [← decode_pack S]
  simpa [subsetConvolution, f, s,rootWeightBitsNat,weight_read n mask weights hW hs,decode_pack] using hScalar

private theorem checked_root_transform (n mask width x s : ℕ)
    (weights rootCounts : PagedCounts) (inverse : Array (Array ℤ))
    (hW : checkWeights n mask (flatCounts n weights) = true)
    (hI : checkInverse n weights inverse = true)
    (hRoot : checkRootCountTable n width x weights rootCounts = true) (hs : s < 2^n) :
    rootTransformAt n x s weights inverse = pageRead rootCounts s := by
  have hEq := subsetConvolution_cancel _ _ _ _
    (checkRootCountTable_sound n mask width x weights rootCounts hW hRoot)
    (checkInverse_correct n mask weights inverse hW hI)
  have hEval := congrArg (fun f : VertexSet n → ℤ => f (asVertices n s)) hEq
  rw [rootTransformAt_eq n mask x s weights inverse hW hs]
  simpa only [pack_decode hs] using hEval.symm

def separatedTableDot (n : ℕ) (X Y : PagedCounts) : ℕ :=
  ((List.range (2^n)).map fun s => pageRead X s * pageRead Y ((2^n-1) ^^^ s)).sum

theorem separated_transform_eq_dot (n mask width x y : ℕ) (weights X Y : PagedCounts)
    (inverse : Array (Array ℤ))
    (hWeights : checkWeightPages n mask weights = true)
    (hInverse : checkInverse n weights inverse = true)
    (hX : checkRootCountTable n width x weights X = true)
    (hY : checkRootCountTable n width y weights Y = true) :
    separatedTransform n x y weights inverse = separatedTableDot n X Y := by
  have hW := checkWeightPages_sound n mask weights hWeights
  unfold separatedTransform separatedTableDot
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hs' := List.mem_range.mp hs
  have hFull : 2^n-1 < 2^n := by have h := Nat.two_pow_pos n; omega
  simp only [Function.comp_apply,Nat.cast_mul]
  rw [checked_root_transform n mask width x s weights X inverse hW hInverse hX hs',
    checked_root_transform n mask width y ((2^n-1) ^^^ s) weights Y inverse hW hInverse hY
      (Nat.xor_lt_two_pow hFull hs')]

#print axioms separated_transform_eq_dot

end WeissExecutableCount
