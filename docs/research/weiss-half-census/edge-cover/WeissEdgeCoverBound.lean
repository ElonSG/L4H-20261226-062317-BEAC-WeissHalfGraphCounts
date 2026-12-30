import Mathlib

open scoped BigOperators NNReal

namespace WeissExecutableCount

private theorem two_sample_cauchy (a b c d : ℝ≥0) :
    a*c+b*d ≤ NNReal.sqrt (a^2+b^2) * NNReal.sqrt (c^2+d^2) := by
  let f : Bool → ℝ≥0 := fun i => if i then a else b
  let g : Bool → ℝ≥0 := fun i => if i then c else d
  simpa [f,g,Fintype.univ_bool, add_comm, pow_two] using
    (NNReal.sum_mul_le_sqrt_mul_sqrt Finset.univ f g)

/-- Finite Cauchy–Schwarz for a family in which each coordinate belongs to
    exactly two arguments. -/
theorem sum_prod_le_sqrt_of_two_supports {V E : Type*}
    [DecidableEq V] [DecidableEq E]
    (U : Finset V) (A : Finset E) (blocks : V → Finset E)
    (f : V → Finset E → ℝ≥0)
    (hSub : ∀ v ∈ U, blocks v ⊆ A)
    (hOf : ∀ e ∈ A, ∃ v ∈ U, ∃ w ∈ U, v ≠ w ∧
      ∀ x ∈ U, e ∈ blocks x ↔ x = v ∨ x = w) :
    (∑ S ∈ A.powerset, ∏ v ∈ U, f v (S ∩ blocks v)) ≤
      ∏ v ∈ U, NNReal.sqrt (∑ S ∈ (blocks v).powerset, (f v S)^2) := by
  classical
  induction A using Finset.induction_on generalizing blocks f with
  | empty =>
    simp only [Finset.powerset_empty,Finset.sum_singleton,Finset.empty_inter]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro v hv
    have hEmpty := Finset.subset_empty.mp (hSub v hv)
    simp [hEmpty]
  | @insert e A he ih =>
    obtain ⟨v,hv,w,hw,hvw,hInc⟩ := hOf e (Finset.mem_insert_self _ _)
    let strip := fun x => (blocks x).erase e
    let step := fun x T => if x = v ∨ x = w then
        NNReal.sqrt ((f x T)^2+(f x (insert e T))^2) else f x T
    have hStrip (x : V) (hx : x ∈ U) : strip x ⊆ A := by
      intro a ha
      obtain ⟨hNe,hInside⟩ := Finset.mem_erase.mp ha
      exact (Finset.mem_insert.mp (hSub x hx hInside)).resolve_left hNe
    have hStepSupports (a : E) (ha : a ∈ A) :
        ∃ b ∈ U, ∃ c ∈ U, b ≠ c ∧ ∀ x ∈ U, a ∈ strip x ↔ x = b ∨ x = c := by
      obtain ⟨b,hb,c,hc,hbc,h⟩ := hOf a (Finset.mem_insert_of_mem ha)
      have hNe : a ≠ e := fun hEq => he (hEq ▸ ha)
      exact ⟨b,hb,c,hc,hbc,fun x hx => by simpa [strip,hNe] using h x hx⟩
    have hLower := ih strip step hStrip hStepSupports
    have hProd (g : V → ℝ≥0) :
        (∏ x ∈ U, g x) = g v * g w * ∏ x ∈ (U.erase v).erase w, g x := by
      have hw' : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hvw.symm,hw⟩
      rw [← Finset.prod_erase_mul _ _ hv, ← Finset.prod_erase_mul _ _ hw']
      ac_rfl
    have hRow (T : Finset E) (hT : T ∈ A.powerset) :
        (∏ x ∈ U, f x (T ∩ blocks x)) +
          (∏ x ∈ U, f x (insert e T ∩ blocks x)) ≤
          ∏ x ∈ U, step x (T ∩ strip x) := by
      have heT : e ∉ T := fun ht => he (Finset.mem_powerset.mp hT ht)
      have hStripInter (x : V) : T ∩ blocks x = T ∩ strip x := by
        ext y
        simp only [strip,Finset.mem_inter,Finset.mem_erase]
        exact ⟨fun h => ⟨h.1,fun heq => heT (heq ▸ h.1),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      have hPresent (x : V) (hx : e ∈ blocks x) :
          insert e T ∩ blocks x = insert e (T ∩ strip x) := by
        ext y
        by_cases hy : y = e <;> simp [strip,hy,hx]
      have hAbsent (x : V) (hx : e ∉ blocks x) :
          insert e T ∩ blocks x = T ∩ strip x := by
        ext y
        by_cases hy : y = e <;> simp [strip,hy,hx]
      simp_rw [hProd,hStripInter]
      have hRestPresent :
          (∏ x ∈ (U.erase v).erase w, f x (insert e T ∩ blocks x)) =
            ∏ x ∈ (U.erase v).erase w, f x (T ∩ strip x) := by
        apply Finset.prod_congr rfl
        intro x hx
        obtain ⟨hXW,hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨hXV,hXU⟩ := Finset.mem_erase.mp hx'
        rw [hAbsent x (fun h => ((hInc x hXU).mp h).elim hXV hXW)]
      have hRestStep :
          (∏ x ∈ (U.erase v).erase w, step x (T ∩ strip x)) =
            ∏ x ∈ (U.erase v).erase w, f x (T ∩ strip x) := by
        apply Finset.prod_congr rfl
        intro x hx
        obtain ⟨hXW,hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨hXV,_⟩ := Finset.mem_erase.mp hx'
        simp [step,hXW,hXV]
      rw [hPresent v ((hInc v hv).mpr (.inl rfl)),
        hPresent w ((hInc w hw).mpr (.inr rfl)),hRestPresent,hRestStep,← add_mul]
      simp only [step,true_or,or_true,ite_true]
      exact mul_le_mul_of_nonneg_right (two_sample_cauchy _ _ _ _) (by positivity)
    have hSum :
        (∑ S ∈ (insert e A).powerset, ∏ v ∈ U, f v (S ∩ blocks v)) ≤
          ∑ T ∈ A.powerset, ∏ v ∈ U, step v (T ∩ strip v) := by
      rw [Finset.sum_powerset_insert he,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hRow
    refine hSum.trans (hLower.trans_eq ?_)
    apply Finset.prod_congr rfl
    intro x hx
    congr 1
    by_cases he' : e ∈ blocks x
    · have hSwitch := (hInc x hx).mp he'
      have hCover' : insert e (strip x) = blocks x := Finset.insert_erase he'
      rw [← hCover', Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T _
      simp [step,hSwitch]
    · have hSwitch : ¬ (x = v ∨ x = w) := fun h => he' ((hInc x hx).mpr h)
      simp [step,hSwitch,strip,Finset.erase_eq_of_notMem he']

#print axioms sum_prod_le_sqrt_of_two_supports

end WeissExecutableCount
