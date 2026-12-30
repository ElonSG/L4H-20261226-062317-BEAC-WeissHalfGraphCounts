import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

abbrev Labels (n : ℕ) := Vector (Fin n) n

def label {n : ℕ} (L : Labels n) (u : Fin n) : Fin n := L[u.val]

def merges {n : ℕ} (L : Labels n) (u v : Fin n) : Labels n :=
  let a := label L u
  let b := label L v
  L.map fun w => if w = b then a else w

def labelsAgree {n : ℕ} (L : Labels n) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ u v, label L u = label L v ↔ (graph E).Reachable u v

theorem merges_label {n : ℕ} (L : Labels n) (u v w : Fin n) :
    label (merges L u v) w = (if label L w = label L v then label L u else label L w) := by
  simp only [label, merges, Vector.getElem_map]
  exact congrArg (fun d : Decidable (L[w.val] = L[v.val]) =>
    @ite _ (L[w.val] = L[v.val]) d L[u.val] L[w.val]) (Subsingleton.elim _ _)

theorem merges_eq_of_label_eq {n : ℕ} (L : Labels n) (u v : Fin n)
    (h : label L u = label L v) : merges L u v = L := by
  apply Vector.ext
  intro i hi
  change label (merges L u v) ⟨i,hi⟩ = label L ⟨i,hi⟩
  have hh := merges_label L u v ⟨i, hi⟩
  rw [h] at hh
  by_cases he : label L ⟨i, hi⟩ = label L v
  · rw [ite_eq_left he] at hh
    exact hh.trans he.symm
  · rwa [ite_eq_right he] at hh

theorem initial_agrees {n : ℕ} : labelsAgree (Vector.ofFn (id : Fin n → Fin n)) ∅ := by
  intro u v
  simp [label, graph, fromEdgeSet_empty, reachable_bot]

private theorem inserted_adj {n : ℕ} (E : Finset (Sym2 (Fin n))) (u v a b : Fin n)
    (h : (graph (insert s(u,v) E)).Adj a b) :
    (graph E).Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  change s(a,b) ∈ insert s(u,v) E ∧ a ≠ b at h
  rcases Finset.mem_insert.mp h.1 with he | he
  · exact Or.inr (Sym2.eq_iff.mp he)
  · exact Or.inl ⟨he, h.2⟩

theorem merges_agree {n : ℕ} (L : Labels n) (E : Finset (Sym2 (Fin n))) (u v : Fin n)
    (h : labelsAgree L E) : labelsAgree (merges L u v) (insert s(u,v) E) := by
  let F := graph (insert s(u,v) E)
  have hMono : graph E ≤ F := fromEdgeSet_mono (Finset.subset_insert _ _)
  have huv : F.Reachable u v := by
    by_cases huv : u = v
    · subst v
      exact Reachable.rfl
    · exact Adj.reachable ⟨Finset.mem_insert_self _ _, huv⟩
  have target_same : label (merges L u v) u = label (merges L u v) v := by
    simp only [merges_label, ↓reduceIte]
    by_cases he : label L u = label L v <;> simp [he]
  intro x y
  constructor
  · intro he
    rw [merges_label, merges_label] at he
    by_cases hx : label L x = label L v <;> by_cases hy : label L y = label L v
    · exact (h x y |>.mp (hx.trans hy.symm)).mono hMono
    · rw [ite_eq_left hx, ite_eq_right hy] at he
      exact ((h x v |>.mp hx).mono hMono).trans (huv.symm.trans ((h u y |>.mp he).mono hMono))
    · rw [ite_eq_right hx, ite_eq_left hy] at he
      exact ((h x u |>.mp he).mono hMono).trans (huv.trans ((h v y |>.mp hy.symm).mono hMono))
    · rw [ite_eq_right hx, ite_eq_right hy] at he
      exact (h x y |>.mp he).mono hMono
  · intro hr
    have hEdge (a b : Fin n) (hab : F.Adj a b) :
        label (merges L u v) a = label (merges L u v) b := by
      rcases inserted_adj E u v a b hab with hOld | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp only [merges_label, (h a b).mpr hOld.reachable]
      · exact target_same
      · exact target_same.symm
    have hPath := (F.reachable_iff_reflTransGen x y).mp hr
    clear hr
    induction hPath with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hEdge _ _ hab)

def labelsConnected : {n : ℕ} → Labels n → Bool
  | 0, _ => false
  | n+1, L => (List.finRange (n+1)).all fun v => label L v == label L 0

theorem labelsConnected_iff {n : ℕ} (L : Labels n) (E : Finset (Sym2 (Fin n)))
    (h : labelsAgree L E) : labelsConnected L = true ↔ (graph E).Connected := by
  cases n with
  | zero => simp [labelsConnected, connected_iff]
  | succ n =>
    simp only [labelsConnected, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    constructor
    · intro hh
      exact (graph E).connected_iff_exists_forall_reachable.mpr
        ⟨0, fun v => (h 0 v).mp (hh v).symm⟩
    · exact fun hh v => (h v 0).mpr (hh v 0)

#print axioms merges_agree
#print axioms labelsConnected_iff

end WeissExecutableCount
