import WeissEdgeCoverBound

open scoped BigOperators NNReal

namespace WeissExecutableCount

def nonisolationIndicator {E : Type*} [DecidableEq E] (T : Finset E) : ℝ≥0 :=
  if T.Nonempty then 1 else 0

def mergeCoverFactor {E : Type*} [DecidableEq E] (left right T : Finset E) : ℝ≥0 :=
  1 + nonisolationIndicator (T ∩ left) * nonisolationIndicator (T ∩ right)

def mergeCoverSquaredBound (leftSize rightSize : ℕ) : ℕ :=
  2^(leftSize + rightSize) + 3 * ((2^leftSize - 1) * (2^rightSize - 1))

theorem merge_cover_factor_sq_sum_le_sizes {E : Type*} [DecidableEq E]
    (left right : Finset E) (hDisj : Disjoint left right) :
    (∑ T ∈ (left ∪ right).powerset, mergeCoverFactor left right T ^ 2) ≤
      (mergeCoverSquaredBound left.card right.card : ℝ≥0) := by
  classical
  let all := (left ∪ right).powerset
  let meetings := all.filter fun T => (T ∩ left).Nonempty ∧ (T ∩ right).Nonempty
  let choices := (left.powerset.erase ∅) ×ˢ (right.powerset.erase ∅)
  have hAll : all.card = 2^(left.card + right.card) := by
    rw [show all = (left ∪ right).powerset from rfl, Finset.card_powerset,
      Finset.card_union_of_disjoint hDisj]
  have hChoices : choices.card = (2^left.card - 1) * (2^right.card - 1) := by
    simp [choices, Finset.card_erase_of_mem (Finset.empty_mem_powerset _)]
  have hSubset : meetings ⊆ choices.image (fun pair => pair.1 ∪ pair.2) := by
    intro T hT
    obtain ⟨hPow, hA, hB⟩ := Finset.mem_filter.mp hT
    have hInclude := Finset.mem_powerset.mp hPow
    refine Finset.mem_image.mpr ⟨(T ∩ left, T ∩ right), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_erase.mpr ⟨hA.ne_empty, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · exact Finset.mem_erase.mpr ⟨hB.ne_empty, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hInclude]
  have hUpper : (meetings.card : ℝ≥0) ≤ (choices.card : ℝ≥0) := by
    exact_mod_cast (Finset.card_le_card hSubset).trans Finset.card_image_le
  have hTerm (T : Finset E) :
      mergeCoverFactor left right T ^ 2 =
        1 + 3 * (if (T ∩ left).Nonempty ∧ (T ∩ right).Nonempty then (1 : ℝ≥0) else 0) := by
    by_cases hA : (T ∩ left).Nonempty <;> by_cases hB : (T ∩ right).Nonempty <;>
      norm_num [mergeCoverFactor, nonisolationIndicator, hA, hB]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  change (∑ _ ∈ all, (1 : ℝ≥0)) + 3 * (meetings.card : ℝ≥0) ≤ _
  rw [Finset.sum_const, nsmul_one]
  calc
    _ ≤ (all.card : ℝ≥0) + 3 * (choices.card : ℝ≥0) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hUpper (by norm_num)) _
    _ = _ := by rw [hAll, hChoices]; simp only [mergeCoverSquaredBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem merge_cover_factor_sq_sum_le {E : Type*} [DecidableEq E]
    (left right : Finset E) (hDisj : Disjoint left right)
    (hLeft : left.card = 2) (hRight : right.card = 2) :
    (∑ T ∈ (left ∪ right).powerset, mergeCoverFactor left right T ^ 2) ≤ 43 := by
  have hSize : mergeCoverSquaredBound left.card right.card = 43 := by
    norm_num [mergeCoverSquaredBound, hLeft, hRight]
  simpa only [hSize, Nat.cast_ofNat] using merge_cover_factor_sq_sum_le_sizes left right hDisj

def mergedBlocks {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : V) (e : E) (blocks : V → Finset E) (w : V) : Finset E :=
  if w = u then (blocks u ∪ blocks v).erase e else if w = v then ∅ else blocks w

def mergedFactors {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : V) (e : E) (blocks : V → Finset E) (w : V) (T : Finset E) : ℝ≥0 :=
  if w = u then mergeCoverFactor ((blocks u).erase e) ((blocks v).erase e) T
  else if w = v then 1 else nonisolationIndicator T

/-- Sum over a coordinate serving precisely two arguments, and replace the two original
    nonemptiness indicators by their sum over the two values of that coordinate. -/
theorem merged_cover_product_bound {V E : Type*} [DecidableEq V] [DecidableEq E]
    (U : Finset V) (A : Finset E) (blocks : V → Finset E)
    (u v : V) (e : E) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) (he : e ∈ A)
    (hSub : ∀ w ∈ U, blocks w ⊆ A)
    (hOf : ∀ a ∈ A, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∀ w ∈ U,
      a ∈ blocks w ↔ w = x ∨ w = y)
    (hCommon : blocks u ∩ blocks v = {e})
    (hEndpoints : ∀ w ∈ U, e ∈ blocks w ↔ w = u ∨ w = v) :
    (∑ T ∈ A.powerset, ∏ w ∈ U, nonisolationIndicator (T ∩ blocks w)) ≤
      ∏ w ∈ U, NNReal.sqrt
        (∑ T ∈ (mergedBlocks u v e blocks w).powerset, mergedFactors u v e blocks w T ^ 2) := by
  classical
  let shaded := mergedBlocks u v e blocks
  let f := mergedFactors u v e blocks
  let A' := A.erase e
  let rest := (U.erase u).erase v
  have hProd (g : V → ℝ≥0) : (∏ w ∈ U, g w) = g u * g v * ∏ w ∈ rest, g w := by
    have hv' : v ∈ U.erase u := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
    rw [← Finset.prod_erase_mul _ _ hu,← Finset.prod_erase_mul _ _ hv']
    unfold rest
    ac_rfl
  have hShaded : ∀ w ∈ U, shaded w ⊆ A' := by
    intro w hw
    by_cases hwu : w = u
    · subst w
      rw [show shaded u = (blocks u ∪ blocks v).erase e by simp [shaded,mergedBlocks]]
      exact Finset.erase_subset_erase _ (Finset.union_subset (hSub u hu) (hSub v hv))
    by_cases hwv : w = v
    · subst w
      simp [shaded,mergedBlocks,hwu]
    · intro a ha
      have ha' : a ∈ blocks w := by simpa [shaded,mergedBlocks,hwu,hwv] using ha
      exact Finset.mem_erase.mpr ⟨fun eq => ((hEndpoints w hw).mp (eq ▸ ha')).elim hwu hwv,
        hSub w hw ha'⟩
  let group := fun w => if w = v then u else w
  have hGroup (w : V) (hw : w ∈ U) : group w ∈ U := by
    by_cases h : w = v <;> simp [group,h,hu,hw]
  have hNew : ∀ a ∈ A', ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∀ w ∈ U,
      a ∈ shaded w ↔ w = x ∨ w = y := by
    intro a ha
    obtain ⟨hae,haA⟩ := Finset.mem_erase.mp ha
    obtain ⟨x,hx,y,hy,hxy,hxyOf⟩ := hOf a haA
    have hXy' : group x ≠ group y := by
      intro hEq
      have hInside (h : a ∈ blocks u ∩ blocks v) : False := by
        rw [hCommon,Finset.mem_singleton] at h
        exact hae h
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxy (hxv.trans hyv.symm)
      · have hyu : y = u := by simpa only [group,ite_eq_left hxv,ite_eq_right hyv] using hEq.symm
        exact hInside (Finset.mem_inter.mpr
          ⟨(hxyOf u hu).mpr (.inr hyu.symm),(hxyOf v hv).mpr (.inl hxv.symm)⟩)
      · have hxu : x = u := by simpa [group,hxv,hyv] using hEq
        exact hInside (Finset.mem_inter.mpr
          ⟨(hxyOf u hu).mpr (.inl hxu.symm),(hxyOf v hv).mpr (.inr hyv.symm)⟩)
      · exact hxy (by simpa [group,hxv,hyv] using hEq)
    refine ⟨group x,hGroup x hx,group y,hGroup y hy,hXy',?_⟩
    intro w hw
    have hg (p : V) : u = group p ↔ u = p ∨ v = p := by
      by_cases hp : p = v
      · simp [group,hp]
      · have hp' : v ≠ p := Ne.symm hp
        simp only [group,ite_eq_right hp,hp',or_false]
    by_cases hwu : w = u
    · subst w
      simp only [shaded,mergedBlocks,ite_true,Finset.mem_erase,Finset.mem_union,
        hxyOf u hu,hxyOf v hv,hg]
      tauto
    by_cases hwv : w = v
    · subst w
      have hNot (p : V) : v ≠ group p := by
        by_cases hp : p = v
        · simpa only [group,ite_eq_left hp] using hne.symm
        · have hp' : v ≠ p := Ne.symm hp
          simpa only [group,ite_eq_right hp] using hp'
      simp [shaded,mergedBlocks,hwu,hNot]
    · have hg' (p : V) : w = group p ↔ w = p := by
        by_cases hp : p = v <;> simp [group,hp,hwu,hwv]
      simp [shaded,mergedBlocks,hwu,hwv,hxyOf w hw,hg']
  have hSumEq :
      (∑ T ∈ A.powerset, ∏ w ∈ U, nonisolationIndicator (T ∩ blocks w)) =
        ∑ T ∈ A'.powerset, ∏ w ∈ U, f w (T ∩ shaded w) := by
    nth_rw 1 [← Finset.insert_erase he]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase _ _),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have heT : e ∉ T := fun h => (Finset.notMem_erase _ _) (Finset.mem_powerset.mp hT h)
    have hInter (p : V) (hMem : p = u ∨ p = v) :
        (T ∩ ((blocks u ∪ blocks v).erase e)) ∩ (blocks p).erase e =
        T ∩ blocks p := by
      obtain rfl | rfl := hMem <;> ext a <;> by_cases ha : a = e <;> simp [ha,heT] <;> tauto
    have left := hInter u (.inl rfl)
    have right := hInter v (.inr rfl)
    have hOne (w : V) (hw : w = u ∨ w = v) :
        nonisolationIndicator (insert e T ∩ blocks w) = 1 := by
      have hMem := (hEndpoints w (hw.elim (· ▸ hu) (· ▸ hv))).mpr hw
      simp [nonisolationIndicator, show (insert e T ∩ blocks w).Nonempty from ⟨e,by simp [hMem]⟩]
    have hRest (w : V) (hw : w ∈ rest) :
        w ∈ U ∧ w ≠ u ∧ w ≠ v := by
      simpa [rest,and_assoc,and_comm,and_left_comm] using hw
    have hUnchanged :
        (∏ w ∈ rest, nonisolationIndicator (insert e T ∩ blocks w)) =
          ∏ w ∈ rest, nonisolationIndicator (T ∩ blocks w) := by
      apply Finset.prod_congr rfl
      intro w hw
      have hNot : e ∉ blocks w := fun h =>
        ((hEndpoints w (hRest w hw).1).mp h).elim (hRest w hw).2.1 (hRest w hw).2.2
      congr 1
      ext a
      by_cases hEq : a = e <;> simp [hEq,hNot]
    have hRestNew :
        (∏ w ∈ rest, f w (T ∩ shaded w)) =
          ∏ w ∈ rest, nonisolationIndicator (T ∩ blocks w) := by
      apply Finset.prod_congr rfl
      intro w hw
      simp [f,mergedFactors,shaded,mergedBlocks,(hRest w hw).2.1,(hRest w hw).2.2]
    simp only [hProd,hOne u (.inl rfl),hOne v (.inr rfl),hUnchanged]
    rw [hRestNew]
    simp only [f,mergedFactors,shaded,mergedBlocks,hne.symm,ite_true,ite_false,one_mul,
      mergeCoverFactor,left,right]
    ring
  rw [hSumEq]
  exact sum_prod_le_sqrt_of_two_supports U A' shaded f hShaded hNew

#print axioms merged_cover_product_bound

end WeissExecutableCount
