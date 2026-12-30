import WeissExtensionInverseCheck

open scoped BigOperators

namespace WeissExecutableCount

def neighborhoodTransform : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, _ => f 0
  | n+1, f, s =>
    let lo := neighborhoodTransform n (fun t => f (2*t)) (s/2)
    let hi := neighborhoodTransform n (fun t => f (2*t+1)) (s/2)
    lo + (if s%2 = 1 then 2 else 1) * hi

private def scaleByIntersection : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | n+1, s, t =>
    (if s%2 = 1 ∧ t%2 = 1 then 2 else 1) * scaleByIntersection n (s/2) (t/2)

private theorem scale_even (n s t : ℕ) :
    scaleByIntersection (n+1) s (2*t) = scaleByIntersection n (s/2) t := by
  simp [scaleByIntersection, show 2*t%2 = 0 by omega, show 2*t/2 = t by omega]

private theorem scale_odd (n s t : ℕ) :
    scaleByIntersection (n+1) s (2*t+1) =
      (if s%2 = 1 then 2 else 1) * scaleByIntersection n (s/2) t := by
  simp [scaleByIntersection, show (2*t+1)%2 = 1 by omega, show (2*t+1)/2 = t by omega]

private theorem sum_range_pairs (n : ℕ) (f : ℕ → ℤ) :
    ∑ t ∈ Finset.range (2*n), f t =
      ∑ t ∈ Finset.range n, f (2*t) + ∑ t ∈ Finset.range n, f (2*t+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1) = (2*n+1)+1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun t => f (2*t)), Finset.sum_range_succ (fun t => f (2*t+1))]
    abel

theorem neighborhoodTransform_eq (n : ℕ) (f : ℕ → ℤ) (s : ℕ) :
    neighborhoodTransform n f s =
      ∑ t ∈ Finset.range (2^n), f t * scaleByIntersection n s t := by
  induction n generalizing f s with
  | zero => simp [neighborhoodTransform, scaleByIntersection]
  | succ n ih =>
    rw [neighborhoodTransform, ih, ih, pow_succ, Nat.mul_comm, sum_range_pairs]
    simp only [scale_even, scale_odd, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring

private theorem count_intersection (n s t : ℕ) :
    scaleByIntersection n s t = 2 ^ (asVertices n s ∩ asVertices n t).card := by
  induction n generalizing s t with
  | zero => simp [scaleByIntersection, asVertices, Finset.univ_eq_empty]
  | succ n ih =>
    let smaller := asVertices n (s/2) ∩ asVertices n (t/2)
    let lifted := smaller.map (Fin.succEmb n)
    have hm (u : Fin n) :
        u.succ ∈ asVertices (n+1) s ∩ asVertices (n+1) t ↔ u.succ ∈ lifted := by
      have hh : u.succ ∈ lifted ↔ u ∈ smaller := Finset.mem_map' (Fin.succEmb n)
      rw [hh]
      simp [asVertices, smaller, Nat.testBit_add_one]
    have hz : (0 : Fin (n+1)) ∉ lifted := by
      simp [lifted, Finset.mem_map]
    by_cases h : s % 2 = 1 ∧ t % 2 = 1
    · have hSet : asVertices (n+1) s ∩ asVertices (n+1) t = insert 0 lifted := by
        ext u
        cases u using Fin.cases with
        | zero => simp [asVertices, Nat.testBit_zero, h.1, h.2]
        | succ u => simpa using hm u
      rw [scaleByIntersection, ite_eq_left h, ih, hSet, Finset.card_insert_of_notMem hz,
        Finset.card_map, pow_succ]
      ring
    · have hSet : asVertices (n+1) s ∩ asVertices (n+1) t = lifted := by
        ext u
        cases u using Fin.cases with
        | zero => simp [asVertices, Nat.testBit_zero, h, hz]
        | succ u => exact hm u
      simp [scaleByIntersection, h, ih, hSet, lifted, smaller]

theorem neighborhoodTransform_sum (n : ℕ) (f : ℕ → ℤ) (s : ℕ) :
    neighborhoodTransform n f s =
      ∑ t ∈ Finset.range (2^n), f t * 2 ^ (asVertices n s ∩ asVertices n t).card := by
  simp only [neighborhoodTransform_eq, count_intersection]

#print axioms neighborhoodTransform_sum

end WeissExecutableCount
