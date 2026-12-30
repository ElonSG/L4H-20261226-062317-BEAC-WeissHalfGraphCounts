import WeissSubmaskEnum

open scoped BigOperators

namespace WeissExecutableCount

def submaskList : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n+1, s =>
    let lower := submaskList n (s/2)
    let even := lower.map (fun x => 2*x)
    if s%2 = 1 then even ++ lower.map (fun x => 2*x+1) else even

theorem submaskList_eq (n s : ℕ) :
    (submaskList n s : Multiset ℕ) = (submaskSet n s).val := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [submaskList, submaskSet]
    split
    · change ((submaskList n (s / 2)).map (fun x => 2*x) : Multiset ℕ) +
        ((submaskList n (s / 2)).map (fun x => 2*x+1) : Multiset ℕ) = _
      rw [← Multiset.map_coe, ← Multiset.map_coe, ih]
      rfl
    · rw [← Multiset.map_coe, ih]
      rfl

theorem sum_submaskList (n s : ℕ) (f : ℕ → ℤ) :
    ((submaskList n s).map f).sum = ∑ t ∈ submaskSet n s, f t := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, submaskList_eq]
  rfl

end WeissExecutableCount
