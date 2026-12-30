import WeissBlockMarkedEnergy

open scoped Sym2

namespace WeissExecutableCount

private def crossesCut {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  (∃ x ∈ e, x ∈ A) ∧ (∃ x ∈ e, x ∉ A)

private theorem failed_marked_cut {n : ℕ} {V H : Finset (Fin n)} {T : Finset (Sym2 (Fin n))}
    (h : ¬ markedBlockCutsCovered V H T) :
    ∃ A ∈ V.powerset, A.Nonempty ∧ ¬ (A ∩ H).Nonempty ∧
      ∀ e ∈ T, ¬ crossesCut A e := by
  classical
  by_contra hNone
  apply h
  intro A hAV hA
  by_contra hNeither
  exact hNone ⟨A,hAV,hA,fun hHit => hNeither (.inl hHit),
    fun e he hCross => hNeither (.inr ⟨e,he,hCross⟩)⟩

private theorem marked_block_cuts_mono_hit {n : ℕ} {V H K : Finset (Fin n)}
    {T : Finset (Sym2 (Fin n))} (hSub : H ⊆ K)
    (h : markedBlockCutsCovered V H T) : markedBlockCutsCovered V K T := by
  intro A hA hNonempty
  rcases h A hA hNonempty with ⟨v,hv⟩ | hCross
  · obtain ⟨hvA,hvH⟩ := Finset.mem_inter.mp hv
    exact .inl ⟨v,Finset.mem_inter.mpr ⟨hvA,hSub hvH⟩⟩
  · exact .inr hCross

theorem marked_block_replace_chord_by_one_hit {n : ℕ} (V H : Finset (Fin n))
    (T : Finset (Sym2 (Fin n))) (a b : Fin n)
    (h : markedBlockCutsCovered V H (insert s(a,b) T)) :
    markedBlockCutsCovered V (insert a H) T ∨ markedBlockCutsCovered V (insert b H) T := by
  classical
  by_contra hNeither
  obtain ⟨A,hA,hANon,hHitA,hCrossA⟩ := failed_marked_cut (fun hA => hNeither (.inl hA))
  obtain ⟨B,hB,hBNon,hHitB,hCrossB⟩ := failed_marked_cut (fun hB => hNeither (.inr hB))
  have haA : a ∉ A := fun ha => hHitA ⟨a,Finset.mem_inter.mpr ⟨ha,Finset.mem_insert_self _ _⟩⟩
  have hbB : b ∉ B := fun hb => hHitB ⟨b,Finset.mem_inter.mpr ⟨hb,Finset.mem_insert_self _ _⟩⟩
  have hANoHit : ¬ (A ∩ H).Nonempty := fun ⟨x,hx⟩ => by
    obtain ⟨hxA,hxH⟩ := Finset.mem_inter.mp hx
    exact hHitA ⟨x,Finset.mem_inter.mpr ⟨hxA,Finset.mem_insert_of_mem hxH⟩⟩
  have hBNoHit : ¬ (B ∩ H).Nonempty := fun ⟨x,hx⟩ => by
    obtain ⟨hxB,hxH⟩ := Finset.mem_inter.mp hx
    exact hHitB ⟨x,Finset.mem_inter.mpr ⟨hxB,Finset.mem_insert_of_mem hxH⟩⟩
  have hCross (C : Finset (Fin n)) (hC : C ∈ V.powerset) (hNonempty : C.Nonempty)
      (hNoHit : ¬ (C ∩ H).Nonempty) (hNoCross : ∀ e ∈ T, ¬ crossesCut C e) :
      crossesCut C s(a,b) := by
    rcases h C hC hNonempty with hHit | ⟨e,he,hE⟩
    · exact (hNoHit hHit).elim
    · rcases Finset.mem_insert.mp he with rfl | heT
      · exact hE
      · exact (hNoCross e heT hE).elim
  obtain ⟨x,hxe,hxA⟩ := (hCross A hA hANon hANoHit hCrossA).1
  obtain ⟨y,hye,hyB⟩ := (hCross B hB hBNon hBNoHit hCrossB).1
  have hbA : b ∈ A := ((Sym2.mem_iff.mp hxe).resolve_left (fun hx => haA (hx ▸ hxA))) ▸ hxA
  have haB : a ∈ B := ((Sym2.mem_iff.mp hye).resolve_right (fun hy => hbB (hy ▸ hyB))) ▸ hyB
  have hAB : A ∪ B ∈ V.powerset :=
    Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
  have hABHit : ¬ ((A ∪ B) ∩ H).Nonempty := by
    rintro ⟨v,hv⟩
    obtain ⟨hvAB,hvH⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hvAB with hvA | hvB
    · exact hANoHit ⟨v,Finset.mem_inter.mpr ⟨hvA,hvH⟩⟩
    · exact hBNoHit ⟨v,Finset.mem_inter.mpr ⟨hvB,hvH⟩⟩
  have hABCross (e) (he : e ∈ T) : ¬ crossesCut (A ∪ B) e := by
    rintro ⟨⟨v,hve,hv⟩,⟨w,hwe,hw⟩⟩
    rcases Finset.mem_union.mp hv with hvA | hvB
    · exact hCrossA _ he ⟨⟨v,hve,hvA⟩,⟨w,hwe,fun hwA => hw (Finset.mem_union.mpr (.inl hwA))⟩⟩
    · exact hCrossB _ he ⟨⟨v,hve,hvB⟩,⟨w,hwe,fun hwB => hw (Finset.mem_union.mpr (.inr hwB))⟩⟩
  obtain ⟨v,hve,hOut⟩ :=
    (hCross (A ∪ B) hAB ⟨b,Finset.mem_union.mpr (.inl hbA)⟩ hABHit hABCross).2
  rcases Sym2.mem_iff.mp hve with rfl | rfl
  · exact hOut (Finset.mem_union.mpr (.inr haB))
  · exact hOut (Finset.mem_union.mpr (.inl hbA))

theorem marked_chord_choice_square_bound {n : ℕ} (V H : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (a b : Fin n) (he : s(a,b) ∉ E) :
    ((Finset.filter (markedBlockCutsCovered V H) (insert s(a,b) E).powerset).card)^2 ≤
      ((E.powerset.filter (markedBlockCutsCovered V H)).card)^2 +
      ((E.powerset.filter (markedBlockCutsCovered V (insert a H))).card)^2 +
      ((E.powerset.filter (markedBlockCutsCovered V (insert b H))).card)^2 +
      ((E.powerset.filter (markedBlockCutsCovered V (insert a (insert b H)))).card)^2 := by
  classical
  let F₀ := E.powerset.filter (markedBlockCutsCovered V H)
  let Fₐ := E.powerset.filter (markedBlockCutsCovered V (insert a H))
  let Fᵦ := E.powerset.filter (markedBlockCutsCovered V (insert b H))
  let F₁ := E.powerset.filter (markedBlockCutsCovered V (insert a (insert b H)))
  let Fₑ := E.powerset.filter (fun T => markedBlockCutsCovered V H (insert s(a,b) T))
  let addChord : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := insert s(a,b)
  have hImage : (insert s(a,b) E).powerset.filter (markedBlockCutsCovered V H) =
      F₀ ∪ Fₑ.image addChord := by
    rw [Finset.powerset_insert E s(a,b), Finset.filter_union, Finset.filter_image]
  have hInj : Set.InjOn addChord Fₑ := by
    intro p hp q hq hEq
    have hP : s(a,b) ∉ p := fun h => he (Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1 h)
    have hQ : s(a,b) ∉ q := fun h => he (Finset.mem_powerset.mp (Finset.mem_filter.mp hq).1 h)
    simpa [addChord,Finset.erase_insert,hP,hQ] using congrArg (fun T => T.erase s(a,b)) hEq
  have hDisj : Disjoint F₀ (Fₑ.image addChord) := by
    apply Finset.disjoint_left.mpr
    intro T hT hAdded
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hAdded
    exact he (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 (Finset.mem_insert_self _ _))
  have hCard : ((insert s(a,b) E).powerset.filter (markedBlockCutsCovered V H)).card =
      F₀.card+Fₑ.card := by
    rw [hImage,Finset.card_union_of_disjoint hDisj,Finset.card_image_of_injOn hInj]
  have hOff : F₀ ⊆ Fₐ ∩ Fᵦ := by
    intro T hT
    obtain ⟨hSub,hMarked⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨hSub,marked_block_cuts_mono_hit (Finset.subset_insert _ _) hMarked⟩,
        Finset.mem_filter.mpr ⟨hSub,marked_block_cuts_mono_hit (Finset.subset_insert _ _) hMarked⟩⟩
  have hOn : Fₑ ⊆ Fₐ ∪ Fᵦ := by
    intro T hT
    obtain ⟨hSub,hMarked⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_union.mpr ((marked_block_replace_chord_by_one_hit V H T a b hMarked).imp
      (fun h => Finset.mem_filter.mpr ⟨hSub,h⟩) (fun h => Finset.mem_filter.mpr ⟨hSub,h⟩))
  have hBoth : Fₑ ⊆ F₁ := by
    intro T hT
    obtain ⟨hSub,hMarked⟩ := Finset.mem_filter.mp hT
    apply Finset.mem_filter.mpr
    refine ⟨hSub,?_⟩
    rcases marked_block_replace_chord_by_one_hit V H T a b hMarked with ha | hb
    · exact marked_block_cuts_mono_hit (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_self _ _,(Finset.subset_insert b H).trans (Finset.subset_insert _ _)⟩) ha
    · exact marked_block_cuts_mono_hit (Finset.subset_insert _ _) hb
  have h₁ : F₀.card+Fₑ.card ≤ F₀.card+F₁.card := Nat.add_le_add_left (Finset.card_le_card hBoth) _
  have h₂ : F₀.card+Fₑ.card ≤ Fₐ.card+Fᵦ.card := by
    have hCardAdd := Finset.card_union_add_card_inter Fₐ Fᵦ
    have hLower := Finset.card_le_card hOff
    have hUpper := Finset.card_le_card hOn
    omega
  rw [hCard]
  change (F₀.card+Fₑ.card)^2 ≤ F₀.card^2+Fₐ.card^2+Fᵦ.card^2+F₁.card^2
  have hSq₁ : (F₀.card+Fₑ.card)^2 ≤ (F₀.card+F₁.card)^2 := pow_le_pow_left' h₁ _
  have hSq₂ : (F₀.card+Fₑ.card)^2 ≤ (Fₐ.card+Fᵦ.card)^2 := pow_le_pow_left' h₂ _
  zify at hSq₁ hSq₂ ⊢
  nlinarith [sq_nonneg ((F₀.card : ℤ) - F₁.card),sq_nonneg ((Fₐ.card : ℤ) - Fᵦ.card)]

#print axioms marked_block_replace_chord_by_one_hit
#print axioms marked_chord_choice_square_bound

end WeissExecutableCount
