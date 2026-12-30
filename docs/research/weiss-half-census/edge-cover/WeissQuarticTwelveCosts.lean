import WeissQuarticCycleArithmetic

open scoped BigOperators

namespace WeissExecutableCount

def quarticTwelveCycleCost : ℕ → ℕ
  | 3 => 2844
  | 4 => 40350
  | 5 => 571932
  | 6 => 8106174
  | 7 => 577016 * 210
  | 8 => 577016 * 2978
  | 9 => 577016 * 42210
  | 12 => 8216258^2
  | _ => 0

private theorem cycle_length_sum_ge_three_mul (l : List ℕ) (hMin : ∀ v ∈ l, 3 ≤ v) :
    3*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv := hMin v (List.mem_cons_self ..)
    have hTail := ih (fun w hw => hMin w (List.mem_cons_of_mem _ hw))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem quartic_twelve_cycle_cost_product_lt (l : List ℕ) (hMin : ∀ v ∈ l, 3 ≤ v)
    (hSum : l.sum = 12) : 4*(l.map quarticTwelveCycleCost).prod < 16^12 := by
  have hCard := cycle_length_sum_ge_three_mul l hMin
  rcases l with _ | ⟨a,l⟩
  · simp at hSum
  have ha := hMin a (by simp)
  rcases l with _ | ⟨b,l⟩
  · have h : a = 12 := by simpa using hSum
    subst a
    norm_num [quarticTwelveCycleCost]
  have hb := hMin b (by simp)
  rcases l with _ | ⟨c,l⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hSum
    have hA : a ≤ 9 := by omega
    have hB : b ≤ 9 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at hSum <;>
      norm_num [quarticTwelveCycleCost]
  have hc := hMin c (by simp)
  rcases l with _ | ⟨d,l⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hSum
    have hA : a ≤ 6 := by omega
    have hB : b ≤ 6 := by omega
    have hC : c ≤ 6 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      norm_num at hSum <;> norm_num [quarticTwelveCycleCost]
  have hd := hMin d (by simp)
  have hTail : l = [] := by
    rw [← List.length_eq_zero_iff]
    simp only [List.length_cons] at hCard
    omega
  subst l
  simp only [List.sum_cons,List.sum_nil,add_zero] at hSum
  have hA : a = 3 := by omega
  have hB : b = 3 := by omega
  have hC : c = 3 := by omega
  have hD : d = 3 := by omega
  simp [hA,hB,hC,hD,quarticTwelveCycleCost]

theorem quartic_twelve_cycle_lengths {V : Type*} (L : Finset (List V))
    (hMin : ∀ l ∈ L, 3 ≤ l.length) (hSum : (∑ l ∈ L, l.length) = 12) :
    ∀ l ∈ L, (3 ≤ l.length ∧ l.length ≤ 9) ∨ l.length = 12 := by
  classical
  intro l hl
  have hLower := hMin l hl
  have hLe := Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hl
  have hErase := Finset.sum_erase_add L List.length hl
  by_cases hShort : l.length ≤ 9
  · exact .inl ⟨hLower,hShort⟩
  · have hEmpty : L.erase l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => by
      have hSmall := Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hw
      have hLarge := hMin w (Finset.mem_of_mem_erase hw)
      omega)
    rw [hEmpty,Finset.sum_empty] at hErase
    exact .inr (by omega)

#print axioms quartic_twelve_cycle_cost_product_lt

end WeissExecutableCount
