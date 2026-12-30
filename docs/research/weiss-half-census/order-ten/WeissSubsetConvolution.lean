import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval

open scoped BigOperators

namespace WeissExecutableCount

section

variable {α : Type*} [DecidableEq α]

def subsetConvolution (f g : Finset α → ℤ) (s : Finset α) : ℤ :=
  ∑ t ∈ s.powerset, f t * g (s \ t)

def subsetDelta (s : Finset α) : ℤ := if s = ∅ then 1 else 0

private def subsetInterval (f : Finset α → ℤ) : IncidenceAlgebra ℤ (Finset α) :=
  ⟨fun a b => if a ⊆ b then f (b \ a) else 0,
    fun _ _ h => ite_eq_right h⟩

private theorem subsetInterval_apply (f : Finset α → ℤ) {a b : Finset α} (h : a ⊆ b) :
    subsetInterval f a b = f (b \ a) := ite_eq_left h

private theorem subsetInterval_injective :
    Function.Injective (subsetInterval (α := α)) := by
  intro f g h
  funext s
  have hh := congrArg (fun v : IncidenceAlgebra ℤ (Finset α) => v ∅ s) h
  simpa only [subsetInterval_apply _ (Finset.empty_subset _), Finset.sdiff_empty] using hh

private theorem subsetInterval_delta :
    subsetInterval (subsetDelta (α := α)) = 1 := by
  ext a b hab
  rw [subsetInterval_apply _ hab, subsetDelta, IncidenceAlgebra.one_apply]
  have hs : b \ a = ∅ ↔ a = b := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hab h, fun h => h ▸ Finset.Subset.refl b⟩
  simp only [hs]

private theorem subsetInterval_mul (f g : Finset α → ℤ) :
    subsetInterval f * subsetInterval g = subsetInterval (subsetConvolution f g) := by
  ext a b hab
  rw [IncidenceAlgebra.mul_apply, subsetInterval_apply _ hab, subsetConvolution]
  apply Finset.sum_bij' (fun x _ => x \ a) (fun t _ => a ∪ t)
  · intro x hx
    obtain ⟨_,hxB⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left _ hxB)
  · intro t ht
    have htB := (Finset.mem_powerset.mp ht).trans Finset.sdiff_subset
    exact Finset.mem_Icc.mpr ⟨Finset.subset_union_left, Finset.union_subset hab htB⟩
  · intro x hx
    exact Finset.union_sdiff_of_subset (Finset.mem_Icc.mp hx).1
  · intro t ht
    have htA : Disjoint a t := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ht)
    exact Finset.union_sdiff_cancel_left htA
  · intro x hx
    obtain ⟨hxA,hxB⟩ := Finset.mem_Icc.mp hx
    rw [subsetInterval_apply _ hxA, subsetInterval_apply _ hxB]
    apply congrArg (fun v => f (x \ a) * g v)
    ext u
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, fun ha => h.2 (hxA ha)⟩, fun hx => h.2 hx.1⟩,
      fun h => ⟨h.1.1, fun hx => h.2 ⟨hx,h.1.2⟩⟩⟩

theorem subsetConvolution_cancel (f g h inverse : Finset α → ℤ)
    (hProduct : subsetConvolution f g = h)
    (hInverse : subsetConvolution g inverse = subsetDelta) :
    f = subsetConvolution h inverse := by
  apply subsetInterval_injective
  rw [← subsetInterval_mul, ← hProduct, ← subsetInterval_mul, mul_assoc,
    subsetInterval_mul, hInverse, subsetInterval_delta, mul_one]

end

#print axioms subsetConvolution_cancel

end WeissExecutableCount
