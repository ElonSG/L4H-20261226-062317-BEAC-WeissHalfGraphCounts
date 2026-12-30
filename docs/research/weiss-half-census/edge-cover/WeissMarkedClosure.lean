import WeissQuarticTemplateEnergy

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def markedStep {k : ℕ} (E : Finset (Sym2 (Fin k))) (S : Finset (Fin k)) : Finset (Fin k) :=
  S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, (graph E).Adj u v)

def markedClosure {k : ℕ} (E : Finset (Sym2 (Fin k))) (H : Finset (Fin k)) : ℕ → Finset (Fin k)
  | 0 => H
  | t+1 => markedStep E (markedClosure E H t)

private theorem hit_subset_markedClosure {k : ℕ} (E : Finset (Sym2 (Fin k)))
    (H : Finset (Fin k)) (t : ℕ) : H ⊆ markedClosure E H t := by
  induction t with
  | zero => exact Finset.Subset.refl H
  | succ t ih => exact ih.trans Finset.subset_union_left

private theorem marked_step_card_increases {k : ℕ} (E : Finset (Sym2 (Fin k)))
    (H S : Finset (Fin k)) (hH : H ⊆ S) (hS : S ≠ Finset.univ)
    (hCuts : markedCutsCovered H E) : S.card+1 ≤ (markedStep E S).card := by
  classical
  let A := Finset.univ \ S
  have hA : A.Nonempty := Finset.sdiff_nonempty.mpr
    (fun h => hS (Finset.Subset.antisymm (Finset.subset_univ _) h))
  rcases hCuts A (Finset.mem_powerset.mpr (Finset.subset_univ _)) hA with hHit | hCross
  · obtain ⟨v,hv⟩ := hHit
    obtain ⟨hvA,hvH⟩ := Finset.mem_inter.mp hv
    exact ((Finset.mem_sdiff.mp hvA).2 (hH hvH)).elim
  · obtain ⟨e,he,⟨v,hve,hv⟩,⟨w,hwe,hw⟩⟩ := hCross
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hwS : w ∈ S := by
      by_contra h
      exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    have hne : w ≠ v := fun h => hvS (h ▸ hwS)
    have heEq := (Sym2.mem_and_mem_iff hne).mp ⟨hwe,hve⟩
    have hAdj : (graph E).Adj w v := by
      change s(w,v) ∈ E ∧ w ≠ v
      rw [← heEq]
      exact ⟨he,hne⟩
    have hInsert : insert v S ⊆ markedStep E S := by
      intro x hx
      obtain rfl | hxS := Finset.mem_insert.mp hx
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,w,hwS,hAdj⟩))
      · exact Finset.mem_union.mpr (.inl hxS)
    simpa only [Finset.card_insert_of_notMem hvS] using Finset.card_le_card hInsert

theorem marked_cuts_covered_iff_closure {k : ℕ} (E : Finset (Sym2 (Fin k))) (H : Finset (Fin k)) :
    markedCutsCovered H E ↔ markedClosure E H k = Finset.univ := by
  classical
  constructor
  · intro hCuts
    have hProgress (t : ℕ) : min t k ≤ (markedClosure E H t).card := by
      induction t with
      | zero => simp
      | succ t ih =>
        let S := markedClosure E H t
        by_cases hS : S = Finset.univ
        · have ht : markedClosure E H (t+1) = Finset.univ := by
            apply Finset.eq_univ_of_forall
            intro v
            have hv : v ∈ S := by rw [hS]; exact Finset.mem_univ _
            exact Finset.mem_union.mpr (.inl hv)
          rw [ht,Finset.card_univ,Fintype.card_fin]
          exact min_le_right _ _
        · have hStep := marked_step_card_increases E H S (hit_subset_markedClosure E H t) hS hCuts
          change S.card+1 ≤ (markedClosure E H (t+1)).card at hStep
          change min t k ≤ S.card at ih
          have hlt : S.card < k := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hS⟩)
            simpa using this
          omega
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa using hProgress k
  · intro hFull A hA hNonempty
    by_contra hBad
    have hNoHit : ¬ (A ∩ H).Nonempty := fun h => hBad (.inl h)
    have hAvoid (t : ℕ) : Disjoint (markedClosure E H t) A := by
      apply Finset.disjoint_left.mpr
      induction t with
      | zero =>
        intro v hv ha
        exact hNoHit ⟨v,Finset.mem_inter.mpr ⟨ha,hv⟩⟩
      | succ t ih =>
        intro v hv hvA
        obtain hvOld | hvNew := Finset.mem_union.mp hv
        · exact ih hvOld hvA
        · obtain ⟨_,u,hu,hAdj⟩ := Finset.mem_filter.mp hvNew
          have hNot : u ∉ A := ih hu
          exact hBad (.inr ⟨s(u,v),hAdj.1,⟨v,Sym2.mem_mk_right u v,hvA⟩,
            ⟨u,Sym2.mem_mk_left u v,hNot⟩⟩)
    obtain ⟨v,hv⟩ := hNonempty
    exact Finset.disjoint_left.mp (hAvoid k) (hFull.symm ▸ Finset.mem_univ v) hv

def fastDegreeFourTemplateEnergy {k : ℕ} (E : Finset (Sym2 (Fin k))) : ℕ :=
  ∑ hit ∈ (Finset.univ : Finset (Fin k)).powerset,
    (∏ v ∈ hit, (2^(4-(graph E).degree v)-1)) *
      ((E.powerset.filter (fun T => markedClosure T hit k = Finset.univ)).card)^2

theorem fast_degree_four_template_energy_eq {k : ℕ} (E : Finset (Sym2 (Fin k))) :
    fastDegreeFourTemplateEnergy E = degreeFourTemplateEnergy E := by
  unfold fastDegreeFourTemplateEnergy degreeFourTemplateEnergy
  apply Finset.sum_congr rfl
  intro hit hHit
  have hFilter :
      E.powerset.filter (fun T => markedClosure T hit k = Finset.univ) =
        E.powerset.filter (markedCutsCovered hit) :=
    Finset.filter_congr fun T _ => (marked_cuts_covered_iff_closure T hit).symm
  rw [hFilter]

#print axioms marked_cuts_covered_iff_closure
#print axioms fast_degree_four_template_energy_eq

end WeissExecutableCount
