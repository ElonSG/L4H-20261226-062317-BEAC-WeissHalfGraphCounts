import WeissExecutableCount

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

abbrev VertexSet (n : ℕ) := Finset (Fin n)
abbrev EdgeSet (n : ℕ) := Finset (Sym2 (Fin n))

/-- The available edges whose two ends lie in the given vertex set. -/
def internal {n : ℕ} (S : VertexSet n) (E : EdgeSet n) : EdgeSet n :=
  E.filter fun e => ∀ v ∈ e, v ∈ S

theorem mem_internal {n : ℕ} {S : VertexSet n} {E : EdgeSet n} {e : Sym2 (Fin n)} :
    e ∈ internal S E ↔ e ∈ E ∧ ∀ v ∈ e, v ∈ S := by
  simp [internal]

theorem pair_mem_internal {n : ℕ} {S : VertexSet n} {E : EdgeSet n} {u v : Fin n} :
    s(u,v) ∈ internal S E ↔ s(u,v) ∈ E ∧ u ∈ S ∧ v ∈ S := by
  rw [mem_internal]
  constructor
  · exact fun ⟨h,hS⟩ => ⟨h,hS u (Sym2.mem_iff.mpr (Or.inl rfl)),hS v (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  · rintro ⟨h,hu,hv⟩
    refine ⟨h, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

theorem internal_subset {n : ℕ} (S : VertexSet n) (E : EdgeSet n) : internal S E ⊆ E :=
  Finset.filter_subset _ _

theorem internal_mono {n : ℕ} {S T : VertexSet n} {E F : EdgeSet n}
    (hS : S ⊆ T) (hE : E ⊆ F) : internal S E ⊆ internal T F := by
  intro e he
  obtain ⟨hf,hv⟩ := mem_internal.mp he
  exact mem_internal.mpr ⟨hE hf, fun v hv' => hS (hv v hv')⟩

theorem internal_univ {n : ℕ} (E : EdgeSet n) : internal Finset.univ E = E := by
  ext e
  simp [mem_internal]

theorem internal_conserved {n : ℕ} {S : VertexSet n} {F E : EdgeSet n}
    (h : F ⊆ internal S E) : internal S F = F := by
  apply Finset.Subset.antisymm (internal_subset S F)
  intro e he
  exact mem_internal.mpr ⟨he, (mem_internal.mp (h he)).2⟩

theorem internal_disjoint {n : ℕ} {S T : VertexSet n} (h : Disjoint S T) (E F : EdgeSet n) :
    Disjoint (internal S E) (internal T F) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact Finset.disjoint_left.mp h (pair_mem_internal.mp he).2.1 (pair_mem_internal.mp hf).2.1

theorem adj_pair {n : ℕ} {E : EdgeSet n} {u v : Fin n} :
    (graph E).Adj u v ↔ s(u,v) ∈ E ∧ u ≠ v := Iff.rfl

/-- The vertices of (S) in the component of root for the chosen edges. -/
def component {n : ℕ} (S : VertexSet n) (F : EdgeSet n) (root : Fin n) : VertexSet n :=
  S.filter ((graph F).Reachable root)

theorem mem_component {n : ℕ} {S : VertexSet n} {F : EdgeSet n} {root v : Fin n} :
    v ∈ component S F root ↔ v ∈ S ∧ (graph F).Reachable root v := by
  simp [component]

def connectedOn {n : ℕ} (S : VertexSet n) (F : EdgeSet n) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, (graph F).Reachable u v

instance connectedOnDec {n : ℕ} (S : VertexSet n) (F : EdgeSet n) :
    Decidable (connectedOn S F) :=
  inferInstanceAs (Decidable (S.Nonempty ∧
    ∀ u ∈ S, ∀ v ∈ S, (graph F).Reachable u v))

theorem connectedOn_univ {n : ℕ} (F : EdgeSet n) :
    connectedOn Finset.univ F ↔ (graph F).Connected := by
  simp [connectedOn, connected_iff, Preconnected, and_comm, Finset.univ_nonempty_iff]

theorem connectedOn_root {n : ℕ} {S : VertexSet n} {F : EdgeSet n} {r : Fin n}
    (hR : r ∈ S) : connectedOn S F ↔ ∀ v ∈ S, (graph F).Reachable r v := by
  constructor
  · exact fun h v hv => h.2 r hR v hv
  · exact fun h => ⟨⟨r,hR⟩,fun u hu v hv => (h u hu).symm.trans (h v hv)⟩

theorem component_eq_of_connected {n : ℕ} {S : VertexSet n} {F : EdgeSet n} {r : Fin n}
    (hR : r ∈ S) (h : connectedOn S F) : component S F r = S := by
  ext v
  rw [mem_component]
  exact ⟨And.left, fun hV => ⟨hV,h.2 r hR v hV⟩⟩

theorem reachable_restrict_of_closed {n : ℕ} {T : VertexSet n} {F : EdgeSet n}
    (hClosed : ∀ u v, u ∈ T → (graph F).Adj u v → v ∈ T)
    {u v : Fin n} (hu : u ∈ T) (h : (graph F).Reachable u v) :
    v ∈ T ∧ (graph (internal T F)).Reachable u v := by
  rw [(graph F).reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨hu, Reachable.rfl⟩
  | tail _ hAdj ih =>
    have hv := hClosed _ _ ih.1 hAdj
    have hAdj' := adj_pair.mpr ⟨pair_mem_internal.mpr ⟨hAdj.1,ih.1,hv⟩,hAdj.2⟩
    exact ⟨hv, ih.2.trans hAdj'.reachable⟩

theorem component_closed {n : ℕ} {S : VertexSet n} {F E : EdgeSet n} (hF : F ⊆ internal S E)
    (r u v : Fin n) (hu : u ∈ component S F r) (h : (graph F).Adj u v) :
    v ∈ component S F r := by
  obtain ⟨_, hReach⟩ := mem_component.mp hu
  exact mem_component.mpr ⟨(pair_mem_internal.mp (hF h.1)).2.2,hReach.trans h.reachable⟩

theorem component_connected {n : ℕ} {S : VertexSet n} {F E : EdgeSet n}
    (hF : F ⊆ internal S E) {r : Fin n} (hr : r ∈ S) :
    connectedOn (component S F r) (internal (component S F r) F) := by
  have hRoot : r ∈ component S F r := mem_component.mpr ⟨hr, Reachable.rfl⟩
  apply (connectedOn_root hRoot).mpr
  intro v hv
  exact (reachable_restrict_of_closed (component_closed hF r) hRoot (mem_component.mp hv).2).2

theorem component_decompose {n : ℕ} {S : VertexSet n} {F E : EdgeSet n} (hF : F ⊆ internal S E)
    (r : Fin n) :
    internal (component S F r) F ∪ internal (S \ component S F r) F = F := by
  apply Finset.Subset.antisymm (Finset.union_subset (internal_subset _ _) (internal_subset _ _))
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hS := (pair_mem_internal.mp (hF he)).2
    by_cases hDiag : u = v
    · subst v
      by_cases hu : u ∈ component S F r
      · exact Finset.mem_union.mpr (Or.inl (pair_mem_internal.mpr ⟨he,hu,hu⟩))
      · exact Finset.mem_union.mpr (Or.inr (pair_mem_internal.mpr
          ⟨he,Finset.mem_sdiff.mpr ⟨hS.1,hu⟩,Finset.mem_sdiff.mpr ⟨hS.1,hu⟩⟩))
    · have hAdj : (graph F).Adj u v := ⟨he,hDiag⟩
      by_cases hu : u ∈ component S F r
      · exact Finset.mem_union.mpr (Or.inl (pair_mem_internal.mpr
          ⟨he,hu,component_closed hF r _ _ hu hAdj⟩))
      · have hv : v ∉ component S F r := fun hv => hu (component_closed hF r _ _ hv hAdj.symm)
        exact Finset.mem_union.mpr (Or.inr (pair_mem_internal.mpr
          ⟨he,Finset.mem_sdiff.mpr ⟨hS.1,hu⟩,Finset.mem_sdiff.mpr ⟨hS.2,hv⟩⟩))

#print axioms component_decompose

end WeissExecutableCount
