import WeissQuarticTemplateEnergy
import WeissChordCutMonotonic

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private def templateSlotsAt {n : ℕ} (capacity : Fin n → ℕ) (v : Fin n) :
    Finset (Fin n × ℕ) :=
  (Finset.range (capacity v)).map ⟨fun j => (v,j),fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_templateSlotsAt {n : ℕ} (capacity : Fin n → ℕ) (v : Fin n)
    (p : Fin n × ℕ) : p ∈ templateSlotsAt capacity v ↔ p.1 = v ∧ p.2 < capacity v := by
  rcases p with ⟨u,i⟩
  simp only [templateSlotsAt,Finset.mem_map,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,h⟩
    change (v,j) = (u,i) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨rfl,hj⟩
  · rintro ⟨rfl,hi⟩
    exact ⟨i,hi,rfl⟩

private def degreeFourSlots {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n × ℕ) :=
  Finset.univ.biUnion (templateSlotsAt (fun v => 4-(graph E).degree v))

private theorem mem_degreeFourSlots {n : ℕ} (E : Finset (Sym2 (Fin n))) (p : Fin n × ℕ) :
    p ∈ degreeFourSlots E ↔ p.2 < 4-(graph E).degree p.1 := by
  simp [degreeFourSlots,mem_templateSlotsAt]

private def templateSlotTerm {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n × ℕ)) : ℕ :=
  (E.powerset.filter (markedCutsCovered (S.image Prod.fst))).card^2

private def templateSlotEnergy {n : ℕ} (E : Finset (Sym2 (Fin n))) (B : Finset (Fin n × ℕ)) : ℕ :=
  ∑ S ∈ B.powerset, templateSlotTerm E S

private theorem template_energy_eq_slot_energy {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    degreeFourTemplateEnergy E = templateSlotEnergy E (degreeFourSlots E) := by
  classical
  let c (v : Fin n) := 4-(graph E).degree v
  let f (H : Finset (Fin n)) := (E.powerset.filter (markedCutsCovered H)).card^2
  have hDist (v) (_ : v ∈ (Finset.univ : Finset (Fin n))) (w)
      (_ : w ∈ (Finset.univ : Finset (Fin n))) (hne : v ≠ w) :
      Disjoint (templateSlotsAt c v) (templateSlotsAt c w) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hne (((mem_templateSlotsAt c v p).mp hp).1.symm.trans
      ((mem_templateSlotsAt c w p).mp hq).1)
  have hHits (S : Finset (Fin n × ℕ)) (hS : S ⊆ degreeFourSlots E) :
      nonempty_choice_blocks Finset.univ (templateSlotsAt c) S = S.image Prod.fst := by
    ext v
    simp only [nonempty_choice_blocks,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨hpS,hpV⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_image.mpr ⟨p,hpS,((mem_templateSlotsAt c v p).mp hpV).1⟩
    · intro h
      obtain ⟨p,hpS,hpv⟩ := Finset.mem_image.mp h
      exact ⟨p,Finset.mem_inter.mpr ⟨hpS,(mem_templateSlotsAt c v p).mpr
        ⟨hpv,by simpa only [← hpv] using (mem_degreeFourSlots E p).mp (hS hpS)⟩⟩⟩
  calc
    degreeFourTemplateEnergy E =
        ∑ H ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ v ∈ H, (2^(templateSlotsAt c v).card-1)) * f H := by
        simp only [degreeFourTemplateEnergy,f,templateSlotsAt,Finset.card_map,Finset.card_range,c]
    _ = ∑ S ∈ (degreeFourSlots E).powerset,
        f (nonempty_choice_blocks Finset.univ (templateSlotsAt c) S) :=
      (sum_over_nonempty_choice_blocks Finset.univ (templateSlotsAt c) f hDist).symm
    _ = templateSlotEnergy E (degreeFourSlots E) := by
      unfold templateSlotEnergy
      apply Finset.sum_congr rfl
      intro S hS
      rw [hHits S (Finset.mem_powerset.mp hS)]
      rfl

private theorem template_slot_energy_replace_chord {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (B : Finset (Fin n × ℕ)) (a b : Fin n) (i j : ℕ)
    (he : s(a,b) ∉ E) (ha : (a,i) ∉ B) (hb : (b,j) ∉ B) (hab : a ≠ b) :
    templateSlotEnergy (insert s(a,b) E) B ≤
      templateSlotEnergy E (insert (a,i) (insert (b,j) B)) := by
  classical
  have ha' : (a,i) ∉ insert (b,j) B := by
    simp [Finset.mem_insert,Prod.mk.injEq,hab,ha]
  unfold templateSlotEnergy
  rw [Finset.sum_powerset_insert ha',Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hb,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  have h := marked_chord_choice_square_bound Finset.univ (S.image Prod.fst) E a b he
  simp only [templateSlotTerm, Finset.image_insert] at *
  exact h.trans_eq (by ac_rfl)

private theorem template_degree_insert {n : ℕ} (E : Finset (Sym2 (Fin n))) (a b v : Fin n)
    (hab : a ≠ b) (he : s(a,b) ∉ E) :
    (graph (insert s(a,b) E)).degree v = (graph E).degree v +
      if v = a ∨ v = b then 1 else 0 := by
  let N := (graph E).neighborFinset v
  let N' := (graph (insert s(a,b) E)).neighborFinset v
  have hInsert (w : Fin n) :
      w ∈ N' ↔ w ∈ N ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
    simp only [N,N',SimpleGraph.mem_neighborFinset]
    change (s(v,w) ∈ insert s(a,b) E ∧ v ≠ w) ↔
      (s(v,w) ∈ E ∧ v ≠ w) ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a)
    simp only [Finset.mem_insert,Sym2.eq_iff]
    aesop
  change N'.card = N.card + if v = a ∨ v = b then 1 else 0
  by_cases hva : v = a
  · subst v
    have hNew : N' = insert b N := by
      ext w
      simp [hInsert,hab,or_comm]
    have hAbsent : b ∉ N := fun h => he (((graph E).mem_neighborFinset a b).mp h).1
    rw [hNew,Finset.card_insert_of_notMem hAbsent]
    simp
  · by_cases hvb : v = b
    · subst v
      have hNew : N' = insert a N := by
        ext w
        simp [hInsert,hab.symm,or_comm]
      have hAbsent : a ∉ N := fun h => he (by
        rw [Sym2.eq_swap]
        exact (((graph E).mem_neighborFinset b a).mp h).1)
      rw [hNew,Finset.card_insert_of_notMem hAbsent]
      simp
    · have hNew : N' = N := by
        ext w
        simp [hInsert,hva,hvb]
      simp [hNew,hva,hvb]

private theorem template_slots_insert_chord {n : ℕ} (E : Finset (Sym2 (Fin n))) (a b : Fin n)
    (hab : a ≠ b) (he : s(a,b) ∉ E)
    (hMax : ∀ v, (graph (insert s(a,b) E)).degree v ≤ 4) :
    let i := 4-(graph (insert s(a,b) E)).degree a
    let j := 4-(graph (insert s(a,b) E)).degree b
    degreeFourSlots E =
      insert (a,i) (insert (b,j) (degreeFourSlots (insert s(a,b) E))) := by
  dsimp only
  ext p
  obtain ⟨v,k⟩ := p
  simp only [mem_degreeFourSlots,Finset.mem_insert,Prod.mk.injEq]
  have hd := template_degree_insert E a b v hab he
  by_cases hva : v = a
  · subst v
    simp only [true_or,ite_true] at hd
    simp only [true_and,hab,false_and,false_or]
    have h := hMax a
    omega
  · by_cases hvb : v = b
    · subst v
      simp only [or_true,ite_true] at hd
      simp only [true_and,hab.symm,false_and,false_or]
      have h := hMax b
      omega
    · simp [hva,hvb] at hd ⊢
      rw [hd]

theorem template_energy_insert_chord_le {n : ℕ} (E : Finset (Sym2 (Fin n))) (a b : Fin n)
    (hab : a ≠ b) (he : s(a,b) ∉ E)
    (hMax : ∀ v, (graph (insert s(a,b) E)).degree v ≤ 4) :
    degreeFourTemplateEnergy (insert s(a,b) E) ≤ degreeFourTemplateEnergy E := by
  rw [template_energy_eq_slot_energy,template_energy_eq_slot_energy]
  rw [template_slots_insert_chord E a b hab he hMax]
  apply template_slot_energy_replace_chord _ _ _ _ _ _ he _ _ hab
  · simp only [mem_degreeFourSlots,lt_self_iff_false,not_false_eq_true]
  · simp only [mem_degreeFourSlots,lt_self_iff_false,not_false_eq_true]

theorem template_energy_antitone_of_card_le_five {n : ℕ}
    (E S : Finset (Sym2 (Fin n))) (hn : n ≤ 5)
    (hE : E ⊆ edges) (hS : S ⊆ E) :
    degreeFourTemplateEnergy E ≤ degreeFourTemplateEnergy S := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hEq : S = E
    · rw [hEq]
    have hlt : S ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hS,hEq⟩
    obtain ⟨e,he,heS⟩ := Finset.exists_of_ssubset hlt
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hNE : a ≠ b := by
        simpa only [Sym2.mk_isDiag_iff] using edges_iff.mp (hE he)
      let R := E.erase s(a,b)
      have hR : R ⊆ E := Finset.erase_subset _ _
      have hSmall : R ⊂ E := Finset.erase_ssubset he
      have hSR : S ⊆ R := fun x hx => Finset.mem_erase.mpr ⟨fun h => heS (h ▸ hx),hS hx⟩
      have hGreat : insert s(a,b) R = E := Finset.insert_erase he
      have hMax (v : Fin n) : (graph (insert s(a,b) R)).degree v ≤ 4 := by
        have h := (graph (insert s(a,b) R)).degree_lt_card_verts v
        rw [Fintype.card_fin] at h
        omega
      rw [← hGreat]
      exact (template_energy_insert_chord_le R a b hNE (Finset.notMem_erase _ _) hMax).trans
        (ih R hSmall (hR.trans hE) hSR)

#print axioms template_energy_antitone_of_card_le_five

end WeissExecutableCount
