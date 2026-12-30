import WeissNeighborhoodTransform

namespace WeissExecutableCount

private def mixRows : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a+b) :: (a+2*b) :: mixRows as bs
  | [], _ => []
  | _ :: _, [] => []

private theorem mixRows_length (a b : List ℤ) (h : a.length = b.length) :
    (mixRows a b).length = 2*a.length := by
  induction a generalizing b with
  | nil => simp [mixRows]
  | cons v as ih =>
    cases b with
    | nil => simp at h
    | cons w bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [mixRows, List.length_cons, ih bs h]
      omega

private theorem mixRows_get (a b : List ℤ) (h : a.length = b.length)
    (s : ℕ) (hs : s / 2 < a.length) :
    (mixRows a b)[s]?.getD 0 = a[s/2]?.getD 0 + (if s%2 = 1 then 2 else 1) * b[s/2]?.getD 0 := by
  induction a generalizing b s with
  | nil => simp at hs
  | cons v as ih =>
    cases b with
    | nil => simp at h
    | cons w bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      match s with
      | 0 => simp [mixRows]
      | 1 => simp [mixRows]
      | k+2 =>
        have hd : (k+2)/2 = k/2 + 1 := by omega
        have hm : (k+2)%2 = k%2 := by omega
        simp only [mixRows, hd, hm, List.getElem?_cons_succ]
        exact ih bs h k (by simp [hd] at hs; omega)

def neighborhoodRows : ℕ → (ℕ → ℤ) → List ℤ
  | 0, f => [f 0]
  | n+1, f => mixRows (neighborhoodRows n (fun t => f (2*t)))
      (neighborhoodRows n (fun t => f (2*t+1)))

theorem neighborhoodRows_length (n : ℕ) (f : ℕ → ℤ) :
    (neighborhoodRows n f).length = 2^n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [neighborhoodRows, mixRows_length _ _ ((ih _).trans (ih _).symm),
      ih, pow_succ, Nat.mul_comm]

theorem neighborhoodRows_get (n : ℕ) (f : ℕ → ℤ) (s : ℕ) (hs : s < 2^n) :
    (neighborhoodRows n f)[s]?.getD 0 = neighborhoodTransform n f s := by
  induction n generalizing f s with
  | zero =>
    simp only [pow_zero] at hs
    have h0 : s = 0 := by omega
    simp [h0, neighborhoodRows, neighborhoodTransform]
  | succ n ih =>
    have h : s/2 < 2^n := by rw [pow_succ] at hs; omega
    rw [neighborhoodRows, mixRows_get, neighborhoodTransform, ih _ _ h, ih _ _ h]
    · simp only [neighborhoodRows_length]
    · simpa only [neighborhoodRows_length] using h

#print axioms neighborhoodRows_get

end WeissExecutableCount
