import WeissHalfMonotone

open scoped Sym2
namespace WeissExecutableCount
theorem scaled_connectedCount_mono {n : ℕ} {E F : Finset (Sym2 (Fin n))}
    (h : E ⊆ F) : (2 ^ (F.card - E.card)) * connectedCount E ≤ connectedCount F := by
  have aux (T : Finset (Sym2 (Fin n))) :
      (2 ^ ((E ∪ T).card - E.card)) * connectedCount E ≤ connectedCount (E ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert e T _ ih =>
      rw [Finset.union_insert]
      by_cases he : e ∈ E ∪ T
      · simpa only [Finset.insert_eq_of_mem he] using ih
      · have hCard := Finset.card_le_card (Finset.subset_union_left (s₁ := E) (s₂ := T))
        have hShift : (E ∪ T).card + 1 - E.card = ((E ∪ T).card - E.card) + 1 := by omega
        rw [Finset.card_insert_of_notMem he, hShift, pow_succ]
        calc
          _ = 2 * ((2 ^ ((E ∪ T).card - E.card)) * connectedCount E) := by ac_rfl
          _ ≤ 2 * connectedCount (E ∪ T) := Nat.mul_le_mul_left 2 ih
          _ ≤ _ := double_connectedCount_le_insert _ he
  have hEq : E ∪ (F \ E) = F := Finset.union_sdiff_of_subset h
  simpa only [hEq] using aux (F \ E)

def lessThanHalf {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  2 * connectedCount E < 2 ^ E.card

theorem lessThanHalf_anti {n : ℕ} {E F : Finset (Sym2 (Fin n))} (hSub : E ⊆ F)
    (h : lessThanHalf F) : lessThanHalf E := by
  unfold lessThanHalf at h ⊢
  by_contra! he
  have hle : E.card ≤ F.card := Finset.card_le_card hSub
  apply not_le_of_gt h
  calc
    2 ^ F.card = 2 ^ E.card * 2 ^ (F.card - E.card) := by
      rw [← pow_add, show E.card + (F.card - E.card) = F.card by omega]
    _ ≤ (2 * connectedCount E) * 2 ^ (F.card - E.card) :=
      Nat.mul_le_mul_right _ he
    _ = 2 * (2 ^ (F.card - E.card) * connectedCount E) := by ac_rfl
    _ ≤ 2 * connectedCount F := Nat.mul_le_mul_left 2 (scaled_connectedCount_mono hSub)

theorem lessThanHalf_not_half {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (h : lessThanHalf E) (hE : ∀ e ∈ E, ¬ e.IsDiag) : ¬ weissHalf (graph E) := by
  intro hg
  have hh := (half_iff E hE).mpr hg
  rw [half, decide_eq_true_eq] at hh
  unfold lessThanHalf at h
  omega

#print axioms lessThanHalf_anti
end WeissExecutableCount
