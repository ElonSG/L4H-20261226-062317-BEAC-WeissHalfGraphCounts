import WeissRootComponentCount

open scoped Sym2 BigOperators

namespace WeissExecutableCount

def properRootSubsets {n : ℕ} (S : VertexSet n) (root : Fin n) : Finset (VertexSet n) :=
  (rootSubsets S root).erase S

theorem properRootSubsets_card_lt {n : ℕ} {S T : VertexSet n} {root : Fin n}
    (h : T ∈ properRootSubsets S root) : T.card < S.card := by
  have hh := Finset.mem_erase.mp h
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hh.2).1,hh.1⟩)

theorem count_root_recursion {n : ℕ} (E : EdgeSet n) {S : VertexSet n} {root : Fin n}
    (hRoot : root ∈ S) :
    connectedCountOn S E =
      2 ^ (internal S E).card -
      ∑ T ∈ properRootSubsets S root,
        connectedCountOn T E * 2 ^ (internal (S \ T) E).card := by
  have hS : S ∈ rootSubsets S root := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl),hRoot⟩
  have h := component_count_sum E hRoot
  rw [← Finset.sum_erase_add _ _ hS] at h
  have hg : internal (S \ S) E = ∅ := by
    rw [Finset.sdiff_self]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v => exact Finset.notMem_empty _ (pair_mem_internal.mp he).2.1
  rw [hg, Finset.card_empty, pow_zero, mul_one] at h
  unfold properRootSubsets
  omega

/-- Computes connected-spanning counts with a designated root in each nonempty subset. -/
def rootCount {n : ℕ} (E : EdgeSet n) (S : VertexSet n) : ℕ :=
  if hS : S.Nonempty then
    let root := S.min' hS
    2 ^ (internal S E).card -
      ∑ T : properRootSubsets S root, rootCount E T.val * 2 ^ (internal (S \ T.val) E).card
  else 0
termination_by S.card
decreasing_by exact properRootSubsets_card_lt T.property

theorem rootCount_correct {n : ℕ} (E : EdgeSet n) (S : VertexSet n) :
    rootCount E S = connectedCountOn S E := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [rootCount]
    split_ifs with hS
    · rw [count_root_recursion E (Finset.min'_mem S hS), ← Finset.sum_coe_sort]
      apply congrArg (fun total : ℕ => 2 ^ (internal S E).card - total)
      apply Finset.sum_congr rfl
      intro T _
      have ht := Finset.mem_erase.mp T.property
      have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht.2).1
      rw [ih T.val (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,ht.1⟩)]
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hS
      rw [hEmpty, connectedCountOn, connectedChoices]
      have hFilter : ((internal (∅ : VertexSet n) E).powerset.filter (connectedOn ∅)) = ∅ := by
        ext F
        simp [connectedOn]
      rw [hFilter, Finset.card_empty]

theorem rootCount_univ {n : ℕ} (E : EdgeSet n) :
    rootCount E Finset.univ = connectedCount E := by
  rw [rootCount_correct, connectedCountOn_univ]

#print axioms count_root_recursion
#print axioms rootCount_univ

end WeissExecutableCount
