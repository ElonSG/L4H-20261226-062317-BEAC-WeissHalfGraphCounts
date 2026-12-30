import Mathlib

open scoped BigOperators

namespace WeissExecutableCount

/-- One coefficient of a base-B encoding. -/
def packedDigit (base encoded index : ℕ) : ℕ := encoded / base^index % base

/-- A finite sum of monomials with nonnegative integer coefficients. -/
def packTerms {α : Type*} (base : ℕ) (terms : Finset α)
    (coefficient exponent : α → ℕ) : ℕ :=
  ∑ x ∈ terms, coefficient x * base^(exponent x)

private theorem sum_range_split {α : Type*} (S : Finset α) (f e : α → ℕ) (i : ℕ) :
    ∑ x ∈ S, f x =
      (∑ x ∈ S.filter (fun x => e x < i), f x) +
      ∑ x ∈ S.filter (fun x => i ≤ e x), f x := by
  simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not S (fun x => e x < i) f).symm

theorem packedDigit_terms {α : Type*} {base : ℕ} (hBase : 0 < base)
    (terms : Finset α) (c e : α → ℕ) (hBound : ∑ x ∈ terms, c x < base) (i : ℕ) :
    packedDigit base (packTerms base terms c e) i =
      ∑ x ∈ terms.filter (fun x => e x = i), c x := by
  classical
  let low := terms.filter (fun x => e x < i)
  let high := terms.filter (fun x => i ≤ e x)
  let value := fun x => c x * base ^ e x
  have hSplit : packTerms base terms c e =
      (∑ x ∈ low, value x) + ∑ x ∈ high, value x := sum_range_split terms value e i
  have hLow : ∑ x ∈ low, value x < base^i := by
    cases i with
    | zero => simp [low]
    | succ i =>
      have hc : ∑ x ∈ low, c x < base :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt hBound
      calc
        ∑ x ∈ low, value x ≤ ∑ x ∈ low, c x * base^i := by
          apply Finset.sum_le_sum
          intro x hx
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBase (Nat.le_of_lt_succ (Finset.mem_filter.mp hx).2))
        _ = (∑ x ∈ low, c x) * base^i := (Finset.sum_mul ..).symm
        _ < base^(i+1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hBase)
  have hHigh : ∑ x ∈ high, value x = base^i * ∑ x ∈ high, c x * base^(e x-i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    change c x * base ^ e x = _
    rw [mul_left_comm (base^i), ← pow_add, Nat.add_sub_of_le hx']
  unfold packedDigit
  rw [hSplit, hHigh, Nat.add_mul_div_left _ _ (Nat.pow_pos hBase), Nat.div_eq_of_lt hLow, zero_add]
  have hSplitHigh : ∑ x ∈ high, c x * base^(e x-i) =
      (∑ x ∈ terms.filter (fun x => e x = i), c x) +
      base * ∑ x ∈ high.filter (fun x => i < e x), c x * base^(e x-(i+1)) := by
    let same := high.filter (fun x => ¬ i < e x)
    let above := high.filter (fun x => i < e x)
    let g := fun x => c x * base^(e x-i)
    have hSame : same = terms.filter (fun x => e x = i) := by
      ext x
      simp only [same,high,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, le_antisymm (Nat.not_lt.mp h.2) h.1.2⟩,
        fun h => ⟨⟨h.1, h.2.ge⟩, fun hc => (ne_of_lt hc) h.2.symm⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not high (fun x => i < e x) g, add_comm]
    change (∑ x ∈ same, g x) + ∑ x ∈ above, g x = _
    rw [hSame, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      simp [g, (Finset.mem_filter.mp hx).2]
    · apply Finset.sum_congr rfl
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have he : e x - i = (e x - (i+1)) + 1 := by omega
      change c x * base^(e x-i) = _
      rw [he, pow_succ']
      ring
  have hDigit : ∑ x ∈ terms.filter (fun x => e x = i), c x < base :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt hBound
  rw [hSplitHigh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hDigit]

theorem packTerms_mul {α β : Type*} (base : ℕ) (s : Finset α) (t : Finset β)
    (f e : α → ℕ) (g d : β → ℕ) :
    packTerms base s f e * packTerms base t g d =
      packTerms base (s ×ˢ t) (fun p => f p.1 * g p.2) (fun p => e p.1 + d p.2) := by
  rw [packTerms, packTerms, packTerms, Finset.sum_product]
  simp_rw [Finset.sum_mul, Finset.mul_sum, pow_add]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

#print axioms packedDigit_terms
#print axioms packTerms_mul

end WeissExecutableCount
