import WeissMaskSubsets

namespace WeissExecutableCount

private def evenMap : ℕ ↪ ℕ := ⟨fun x => 2*x,by intro a b h; change 2*a = 2*b at h; omega⟩
private def oddMap : ℕ ↪ ℕ := ⟨fun x => 2*x+1,by intro a b h; change 2*a+1 = 2*b+1 at h; omega⟩

private theorem parity_disjoint (S : Finset ℕ) : Disjoint (S.map evenMap) (S.map oddMap) := by
  apply Finset.disjoint_left.mpr
  intro t hEven hOdd
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hEven
  obtain ⟨b,_,h⟩ := Finset.mem_map.mp hOdd
  change 2*b+1 = 2*a at h
  omega

def submaskSet : ℕ → ℕ → Finset ℕ
  | 0, _ => {0}
  | n+1, s =>
    let lower := submaskSet n (s/2)
    let evens := lower.map evenMap
    if s%2 = 1 then evens.disjUnion (lower.map oddMap) (parity_disjoint lower) else evens

private theorem and_bit_iff (t s : ℕ) :
    t &&& s = t ↔ t/2 &&& s/2 = t/2 ∧ (t%2 = 1 → s%2 = 1) := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro k
      have hh := congrArg (fun x => x.testBit (k+1)) h
      change (t &&& s).testBit (k+1) = t.testBit (k+1) at hh
      rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one] at hh
      rw [Nat.testBit_and]
      exact hh
    · intro ht
      have hh := congrArg (fun x => x.testBit 0) h
      simp [Nat.testBit_zero, ht] at hh
      exact hh
  · rintro ⟨h,hl⟩
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [Nat.testBit_and]
      simp only [Nat.testBit_zero]
      by_cases ht : t%2 = 1
      · simp [ht,hl ht]
      · simp [ht]
    | succ k =>
      have hh := congrArg (fun x => x.testBit k) h
      change (t &&& s).testBit (k+1) = t.testBit (k+1)
      rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one]
      rw [Nat.testBit_and] at hh
      exact hh

theorem mem_submaskSet {n s : ℕ} (hs : s < 2^n) (t : ℕ) :
    t ∈ submaskSet n s ↔ t &&& s = t := by
  induction n generalizing s t with
  | zero =>
    have he : s = 0 := by simpa using hs
    subst s
    simp [submaskSet, eq_comm]
  | succ n ih =>
    have hd : s/2 < 2^n := by rw [pow_succ] at hs; omega
    have hMemEven : t ∈ (submaskSet n (s/2)).map evenMap ↔
        t/2 &&& s/2 = t/2 ∧ t%2 = 0 := by
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
        have ha' := (ih hd a).mp ha
        change (2*a)/2 &&& s/2 = (2*a)/2 ∧ (2*a)%2 = 0
        have hDiv : (2*a)/2 = a := by omega
        have hMod : (2*a)%2 = 0 := by omega
        exact ⟨by simpa only [hDiv] using ha',hMod⟩
      · rintro ⟨ha,hEven⟩
        refine Finset.mem_map.mpr ⟨t/2,(ih hd _).mpr ha,?_⟩
        change 2*(t/2) = t
        omega
    have hMemOdd : t ∈ (submaskSet n (s/2)).map oddMap ↔
        t/2 &&& s/2 = t/2 ∧ t%2 = 1 := by
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
        have ha' := (ih hd a).mp ha
        have hDiv : (2*a+1)/2 = a := by omega
        have hMod : (2*a+1)%2 = 1 := by omega
        change (2*a+1)/2 &&& s/2 = (2*a+1)/2 ∧ (2*a+1)%2 = 1
        exact ⟨by simpa only [hDiv] using ha',hMod⟩
      · rintro ⟨ha,hOdd⟩
        refine Finset.mem_map.mpr ⟨t/2,(ih hd _).mpr ha,?_⟩
        change 2*(t/2)+1 = t
        omega
    rw [and_bit_iff]
    by_cases hOdd : s%2 = 1
    · rw [submaskSet,ite_eq_left hOdd,Finset.mem_disjUnion,hMemEven,hMemOdd]
      constructor
      · tauto
      · rintro ⟨h,_⟩
        by_cases ht : t%2 = 0
        · exact Or.inl ⟨h,ht⟩
        · exact Or.inr ⟨h,by omega⟩
    · rw [submaskSet,ite_eq_right hOdd,hMemEven]
      constructor
      · rintro ⟨h,hEven⟩
        exact ⟨h,fun hOne => (by omega : False).elim⟩
      · rintro ⟨h,hImp⟩
        exact ⟨h,by by_contra! hh; exact hOdd (hImp (by omega))⟩

#print axioms mem_submaskSet

end WeissExecutableCount
