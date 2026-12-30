import WeissVertexComponents

open SimpleGraph
open scoped Sym2 BigOperators

namespace WeissExecutableCount

def connectedChoices {n : ℕ} (S : VertexSet n) (E : EdgeSet n) : Finset (EdgeSet n) :=
  (internal S E).powerset.filter (connectedOn S)

def connectedCountOn {n : ℕ} (S : VertexSet n) (E : EdgeSet n) : ℕ :=
  (connectedChoices S E).card

theorem connectedCountOn_univ {n : ℕ} (E : EdgeSet n) :
    connectedCountOn Finset.univ E = connectedCount E := by
  unfold connectedCountOn connectedChoices connectedCount connectedSubsets
  rw [internal_univ]
  congr 1
  ext F
  simp [connectedOn_univ]

private theorem component_of_union {n : ℕ} {S T : VertexSet n} {A B E : EdgeSet n}
    (hSub : T ⊆ S) {r : Fin n} (hr : r ∈ T)
    (hA : A ⊆ internal T E) (hB : B ⊆ internal (S \ T) E) (hConn : connectedOn T A) :
    component S (A ∪ B) r = T := by
  ext v
  rw [mem_component]
  constructor
  · rintro ⟨_,hv⟩
    apply (reachable_restrict_of_closed (T := T) ?_ hr hv).1
    intro u w hu hAdj
    rcases Finset.mem_union.mp hAdj.1 with h | h
    · exact (pair_mem_internal.mp (hA h)).2.2
    · exact ((Finset.mem_sdiff.mp (pair_mem_internal.mp (hB h)).2.1).2 hu).elim
  · intro h
    refine ⟨hSub h, (hConn.2 r hr v h).mono (fromEdgeSet_mono ?_)⟩
    exact Finset.subset_union_left

private theorem internal_union_left {n : ℕ} {T U : VertexSet n} {A B E : EdgeSet n}
    (hDisj : Disjoint T U) (hA : A ⊆ internal T E) (hB : B ⊆ internal U E) :
    internal T (A ∪ B) = A := by
  ext e
  rw [mem_internal, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hT⟩
    · exact h
    · exact (Finset.disjoint_left.mp (internal_disjoint hDisj (A ∪ B) E)
        (mem_internal.mpr ⟨Finset.mem_union_right A h,hT⟩) (hB h)).elim
  · intro h
    exact ⟨Or.inl h,(mem_internal.mp (hA h)).2⟩

private def slices {n : ℕ} (S : VertexSet n) (E : EdgeSet n) (r : Fin n) (T : VertexSet n) :
    Finset (EdgeSet n) :=
  (internal S E).powerset.filter fun F => component S F r = T

private theorem slices_card {n : ℕ} {S T : VertexSet n} (E : EdgeSet n)
    (hSub : T ⊆ S) {r : Fin n} (hr : r ∈ T) :
    (slices S E r T).card = connectedCountOn T E * 2 ^ (internal (S \ T) E).card := by
  rw [connectedCountOn, ← Finset.card_powerset, ← Finset.card_product]
  apply Finset.card_nbij' (fun F => (internal T F,internal (S \ T) F)) (fun p => p.1 ∪ p.2)
  · intro F hF
    obtain ⟨hSubset,hComp⟩ := Finset.mem_filter.mp hF
    have hFe := Finset.mem_powerset.mp hSubset
    have hx : F ⊆ E := hFe.trans (internal_subset S E)
    have hh : connectedOn T (internal T F) := by
      rw [← hComp]
      exact component_connected hFe (hSub hr)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (internal_mono (by rfl) hx),hh⟩,
      Finset.mem_powerset.mpr (internal_mono (by rfl) hx)⟩
  · rintro ⟨A,B⟩ hP
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hP
    obtain ⟨hA,hConn⟩ := Finset.mem_filter.mp hA
    have hAS := Finset.mem_powerset.mp hA
    have hBS := Finset.mem_powerset.mp hB
    have hu : A ∪ B ⊆ internal S E :=
      Finset.union_subset (hAS.trans (internal_mono hSub (by rfl)))
        (hBS.trans (internal_mono Finset.sdiff_subset (by rfl)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,component_of_union hSub hr hAS hBS hConn⟩
  · intro F hF
    obtain ⟨hSubset,hComp⟩ := Finset.mem_filter.mp hF
    change internal T F ∪ internal (S \ T) F = F
    rw [← hComp, component_decompose (Finset.mem_powerset.mp hSubset)]
  · rintro ⟨A,B⟩ hP
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hP
    have hAS := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hBS := Finset.mem_powerset.mp hB
    have hd : Disjoint T (S \ T) := Finset.disjoint_sdiff
    apply Prod.ext
    · exact internal_union_left hd hAS hBS
    · change internal (S \ T) (A ∪ B) = B
      rw [Finset.union_comm]
      exact internal_union_left hd.symm hBS hAS

def rootSubsets {n : ℕ} (S : VertexSet n) (r : Fin n) : Finset (VertexSet n) :=
  S.powerset.filter fun T => r ∈ T

/-- Every spanning subgraph is counted by the component of the chosen root. -/
theorem component_count_sum {n : ℕ} {S : VertexSet n} (E : EdgeSet n) {r : Fin n} (hr : r ∈ S) :
    2 ^ (internal S E).card =
      ∑ T ∈ rootSubsets S r, connectedCountOn T E * 2 ^ (internal (S \ T) E).card := by
  have hUnion : (internal S E).powerset = (rootSubsets S r).biUnion (slices S E r) := by
    ext F
    rw [Finset.mem_biUnion]
    constructor
    · intro hf
      have hT : component S F r ∈ rootSubsets S r := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),mem_component.mpr ⟨hr,Reachable.rfl⟩⟩
      exact ⟨_,hT,Finset.mem_filter.mpr ⟨hf,rfl⟩⟩
    · rintro ⟨T,_,hT⟩
      exact (Finset.mem_filter.mp hT).1
  rw [← Finset.card_powerset, hUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hSub,hRoot⟩ := Finset.mem_filter.mp hT
    exact slices_card E (Finset.mem_powerset.mp hSub) hRoot
  · intro T _ U _ hNe
    apply Finset.disjoint_left.mpr
    intro F hF hF'
    exact hNe ((Finset.mem_filter.mp hF).2.symm.trans (Finset.mem_filter.mp hF').2)

#print axioms component_count_sum

end WeissExecutableCount
