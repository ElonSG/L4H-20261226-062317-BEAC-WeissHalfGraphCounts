import WeissTwoRootWeights
import WeissTwoRootInverse
import WeissNeighborhoodTransform

open scoped BigOperators

namespace WeissExecutableCount

private theorem asVertices_full {n : ℕ} : asVertices n (2^n-1) = Finset.univ := by
  ext v
  simp [asVertices]

private theorem full_is_submask {n t : ℕ} (ht : t < 2^n) : t &&& (2^n-1) = t :=
  (mask_subset ht).mp (by simp [asVertices_full])

def rootWeightBits (n x t : ℕ) (weights : PagedCounts) : ℤ :=
  (pageRead weights t : ℤ) * 2^(asVertices n t ∩ asVertices n x).card

def twoRootWeightBits (n x y t : ℕ) (weights : PagedCounts) : ℤ :=
  rootWeightBits n x t weights * 2^(asVertices n t ∩ asVertices n y).card

def rootTransformAt (n x s : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ)) : ℤ :=
  ((submaskList n s).map fun t => rootWeightBits n x t weights * readInverse inverse (s ^^^ t)).sum

def bothTransform (n x y : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ)) : ℤ :=
  (List.range (2^n) |>.map fun t => twoRootWeightBits n x y t weights *
    readInverse inverse ((2^n-1) ^^^ t)).sum

def separatedTransform (n x y : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ)) : ℤ :=
  (List.range (2^n) |>.map fun s => rootTransformAt n x s weights inverse *
    rootTransformAt n y ((2^n-1) ^^^ s) weights inverse).sum

theorem rootTransformAt_eq (n mask x s : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (hW : checkWeights n mask (flatCounts n weights) = true) (hs : s < 2^n) :
    rootTransformAt n x s weights inverse =
      subsetConvolution
        (fun S => parentWeight (maskEdges n mask) S * 2^(S ∩ asVertices n x).card)
        (fun S => readInverse inverse (packVertices S)) (asVertices n s) := by
  let f : VertexSet n → ℤ := fun S =>
    parentWeight (maskEdges n mask) S * 2^(S ∩ asVertices n x).card *
      readInverse inverse (packVertices (asVertices n s \ S))
  rw [rootTransformAt, sum_submaskList, subsetConvolution, ← sumAsVertices hs f]
  apply Finset.sum_congr rfl
  intro t ht
  have htSub := (mem_submaskSet hs t).mp ht
  have ht' : t < 2^n := by
    calc
      t = t &&& s := htSub.symm
      _ ≤ s := Nat.and_le_right
      _ < 2^n := hs
  have hWt := checkWeights_correct n mask _ hW ht'
  have hFlat : (flatCounts n weights)[t]?.getD 0 = pageRead weights t := by
    simp [flatCounts,ht']
  rw [hFlat] at hWt
  change (pageRead weights t : ℤ) * 2^(asVertices n t ∩ asVertices n x).card *
    readInverse inverse (s ^^^ t) = f (asVertices n t)
  simp [f, parentWeight, hWt, ← mask_sdiff htSub,
    pack_decode (Nat.xor_lt_two_pow hs ht')]

private theorem walk_univ_sum (n : ℕ) (f : VertexSet n → ℤ) :
    (∑ t ∈ Finset.range (2^n), f (asVertices n t)) =
      ∑ T ∈ (Finset.univ : VertexSet n).powerset, f T := by
  have hFull : 2^n-1 < 2^n := by have h := Nat.two_pow_pos n; omega
  have hRange : submaskSet n (2^n-1) = Finset.range (2^n) := by
    ext t
    rw [mem_submaskSet hFull, Finset.mem_range]
    constructor
    · intro h
      calc
        t = t &&& (2^n-1) := h.symm
        _ ≤ 2^n-1 := Nat.and_le_right
        _ < 2^n := hFull
    · exact full_is_submask
  simpa only [hRange,asVertices_full] using sumAsVertices hFull f

private theorem list_range_sum_int (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  rfl

private theorem full_inverse_index {n t : ℕ} (ht : t < 2^n) :
    packVertices (Finset.univ \ asVertices n t) = (2^n-1) ^^^ t := by
  have hFull : 2^n-1 < 2^n := by have h := Nat.two_pow_pos n; omega
  rw [← asVertices_full, ← mask_sdiff (full_is_submask ht), pack_decode (Nat.xor_lt_two_pow hFull ht)]

theorem two_root_bit_formula (n mask x y : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (hWeights : checkWeightPages n mask weights = true)
    (hInverse : checkInverse n weights inverse = true) :
    (connectedCount (extendTwoNonadjacent (maskEdges n mask) (asVertices n x) (asVertices n y)) : ℤ) =
      bothTransform n x y weights inverse - separatedTransform n x y weights inverse := by
  let P := maskEdges n mask
  let X := asVertices n x
  let Y := asVertices n y
  let E := extendTwoNonadjacent P X Y
  let I : VertexSet n → ℤ := fun S => readInverse inverse (packVertices S)
  have hW := checkWeightPages_sound n mask weights hWeights
  have hI : subsetConvolution (oldWeight E) I = subsetDelta := by
    have hh : oldWeight E = parentWeight P := funext (two_root_old_weight P X Y)
    rw [hh]
    exact checkInverse_correct n mask weights inverse hW hInverse
  have hX := subsetConvolution_cancel _ _ _ _ (rootX_component_split E) hI
  have hY := subsetConvolution_cancel _ _ _ _ (rootY_component_split E) hI
  have hBoth : subsetConvolution (weightWithBoth E) I Finset.univ =
      bothTransform n x y weights inverse := by
    rw [bothTransform, list_range_sum_int, subsetConvolution, ← walk_univ_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hWt := checkWeights_correct n mask _ hW ht'
    rw [show (flatCounts n weights)[t]?.getD 0 = pageRead weights t by simp [flatCounts,ht']] at hWt
    change weightWithBoth E (asVertices n t) * I (Finset.univ \ asVertices n t) = _
    rw [two_root_weight_both]
    dsimp [I]
    rw [full_inverse_index ht']
    simp [twoRootWeightBits, rootWeightBits, parentWeight, hWt, P, X, Y]
  have hSep : subsetConvolution (connectedWithX E) (connectedWithY E) Finset.univ =
      separatedTransform n x y weights inverse := by
    rw [separatedTransform, list_range_sum_int, subsetConvolution, ← walk_univ_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hFull : 2^n-1 < 2^n := by have h := Nat.two_pow_pos n; omega
    have htComp := Nat.xor_lt_two_pow hFull ht'
    rw [rootTransformAt_eq n mask x t weights inverse hW ht',
      rootTransformAt_eq n mask y ((2^n-1) ^^^ t) weights inverse hW htComp, hX, hY]
    rw [show asVertices n ((2^n-1) ^^^ t) = Finset.univ \ asVertices n t by
      rw [mask_sdiff (full_is_submask ht'),asVertices_full]]
    congr 2 <;> funext S
    · exact two_root_weight_X P X Y S
    · exact two_root_weight_Y P X Y S
  have h := congrArg (fun f : VertexSet n → ℤ => f Finset.univ)
    (two_root_convolution_inverse E I hI)
  simpa only [connectedWithBoth_univ, Pi.sub_apply, hBoth, hSep] using h

#print axioms two_root_bit_formula

end WeissExecutableCount
