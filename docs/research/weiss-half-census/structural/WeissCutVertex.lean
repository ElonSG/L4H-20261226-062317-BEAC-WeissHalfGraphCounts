import WeissRootComponentCount

open SimpleGraph
open scoped Sym2 BigOperators

namespace WeissExecutableCount

private theorem no_half_product {a b m n : ℕ} (ha : a < 2^m) (hb : b < 2^n) :
    2 * (a*b) ≠ 2^(m+n) := by
  intro h
  have hdA : a ∣ 2^(m+n) := ⟨2*b, by rw [← h]; ring⟩
  have hdB : b ∣ 2^(m+n) := ⟨2*a, by rw [← h]; ring⟩
  obtain ⟨i,_,hi⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hdA
  obtain ⟨j,_,hj⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hdB
  rw [hi] at ha h
  rw [hj] at hb h
  have hm : i < m := (Nat.pow_lt_pow_iff_right (by decide)).mp ha
  have hn : j < n := (Nat.pow_lt_pow_iff_right (by decide)).mp hb
  have hk : i+j+1 < m+n := by omega
  have hPower : (2 : ℕ)^(i+j+1) < 2^(m+n) := Nat.pow_lt_pow_right (by decide) hk
  rw [pow_succ, pow_add] at hPower
  exact (ne_of_lt hPower) (by simpa [mul_comm 2] using h)

private theorem root_union_reaches {n : ℕ} {S T : VertexSet n} {F K : EdgeSet n}
    {r v : Fin n} (hCut : S ∩ T = {r}) (hF : F = internal S F) (hK : K = internal T K)
    (h : (graph (F ∪ K)).Reachable r v) :
    (v ∈ S → (graph F).Reachable r v) ∧ (v ∈ T → (graph K).Reachable r v) := by
  rw [(graph (F ∪ K)).reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨fun _ => Reachable.rfl, fun _ => Reachable.rfl⟩
  | @tail a b _ hEdge ih =>
    have hPair := adj_pair.mp hEdge
    rcases Finset.mem_union.mp hPair.1 with hLeft | hRight
    · have hEdges : s(a,b) ∈ internal S F := hF ▸ hLeft
      obtain ⟨_,ha,hb⟩ := pair_mem_internal.mp hEdges
      refine ⟨fun _ => (ih.1 ha).trans (Adj.reachable (adj_pair.mpr ⟨hLeft,hPair.2⟩)),?_⟩
      intro hBT
      have hh : b = r := by
        have hh : b ∈ S ∩ T := Finset.mem_inter.mpr ⟨hb,hBT⟩
        simpa [hCut] using hh
      exact hh.symm ▸ Reachable.rfl
    · have hEdges : s(a,b) ∈ internal T K := hK ▸ hRight
      obtain ⟨_,ha,hb⟩ := pair_mem_internal.mp hEdges
      refine ⟨?_,fun _ => (ih.2 ha).trans (Adj.reachable (adj_pair.mpr ⟨hRight,hPair.2⟩))⟩
      intro hBS
      have hh : b = r := by
        have hh : b ∈ S ∩ T := Finset.mem_inter.mpr ⟨hBS,hb⟩
        simpa [hCut] using hh
      exact hh.symm ▸ Reachable.rfl

private theorem connectedOn_wedge {n : ℕ} {S T : VertexSet n} {F K : EdgeSet n} {r : Fin n}
    (hrS : r ∈ S) (hrT : r ∈ T) (hCut : S ∩ T = {r})
    (hF : F = internal S F) (hK : K = internal T K) :
    connectedOn (S ∪ T) (F ∪ K) ↔ connectedOn S F ∧ connectedOn T K := by
  rw [connectedOn_root (Finset.mem_union_left T hrS), connectedOn_root hrS, connectedOn_root hrT]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact (root_union_reaches hCut hF hK (h v (Finset.mem_union_left T hv))).1 hv
    · exact (root_union_reaches hCut hF hK (h v (Finset.mem_union_right S hv))).2 hv
  · rintro ⟨hS,hT⟩ v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (hS v hv).mono (fromEdgeSet_mono Finset.subset_union_left)
    · exact (hT v hv).mono (fromEdgeSet_mono Finset.subset_union_right)

end WeissExecutableCount

namespace WeissExecutableCount

private theorem wedge_internal_left {n : ℕ} {S T : VertexSet n} {F K : EdgeSet n}
    {r : Fin n} (hCut : S ∩ T = {r})
    (hF : internal S F = F) (hK : internal T K = K)
    (hKdiag : ∀ e ∈ K, ¬ e.IsDiag) :
    internal S (F ∪ K) = F := by
  ext e
  constructor
  · intro he
    rw [mem_internal] at he
    rcases Finset.mem_union.mp he.1 with h | h
    · exact h
    · exfalso
      have hh : e ∈ internal T K := hK.symm ▸ h
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hu : u ∈ S ∩ T := Finset.mem_inter.mpr
          ⟨he.2 u (Sym2.mem_iff.mpr (.inl rfl)),(pair_mem_internal.mp hh).2.1⟩
        have hv : v ∈ S ∩ T := Finset.mem_inter.mpr
          ⟨he.2 v (Sym2.mem_iff.mpr (.inr rfl)),(pair_mem_internal.mp hh).2.2⟩
        rw [hCut, Finset.mem_singleton] at hu hv
        exact hKdiag _ h (Sym2.mk_isDiag_iff.mpr (hu.trans hv.symm))
  · intro he
    exact internal_mono (by rfl) Finset.subset_union_left (hF.symm ▸ he)

private theorem connected_choices_disjoint {n : ℕ} {S T : VertexSet n} {E : EdgeSet n}
    {r : Fin n} (hCut : S ∩ T = {r}) (hDiag : ∀ e ∈ E, ¬ e.IsDiag) :
    Disjoint (internal S E) (internal T E) := by
  refine Finset.disjoint_left.mpr (fun e hS hT => ?_)
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨he,huS,hvS⟩ := pair_mem_internal.mp hS
    obtain ⟨_,huT,hvT⟩ := pair_mem_internal.mp hT
    have hu := Finset.mem_inter.mpr ⟨huS,huT⟩
    have hv := Finset.mem_inter.mpr ⟨hvS,hvT⟩
    rw [hCut, Finset.mem_singleton] at hu hv
    exact hDiag _ he (Sym2.mk_isDiag_iff.mpr (hu.trans hv.symm))

private theorem connected_count_strict {n : ℕ} {E : EdgeSet n} {S : VertexSet n}
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (hUV : u ≠ v) :
    connectedCountOn S E < 2^(internal S E).card := by
  have hSub : connectedChoices S E ⊂ (internal S E).powerset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro he
    have hEmpty : ∅ ∈ connectedChoices S E := he ▸ Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hReach := (Finset.mem_filter.mp hEmpty).2.2 u hu v hv
    rw [show graph (∅ : EdgeSet n) = ⊥ by simp [graph], SimpleGraph.reachable_bot] at hReach
    exact hUV hReach
  have h := Finset.card_lt_card hSub
  simpa [connectedCountOn] using h

theorem wedge_connected_count {n : ℕ} {E : EdgeSet n} {S T : VertexSet n} {r : Fin n}
    (hrS : r ∈ S) (hrT : r ∈ T)
    (hCover : E = internal S E ∪ internal T E)
    (hCut : S ∩ T = {r})
    (hDiag : ∀ e ∈ E, ¬ e.IsDiag) :
    connectedCountOn (S ∪ T) E = connectedCountOn S E * connectedCountOn T E := by
  let a := connectedChoices S E
  let b := connectedChoices T E
  have hSplit : connectedChoices (S ∪ T) E = (a ×ˢ b).image fun p => p.1 ∪ p.2 := by
    ext F
    rw [connectedChoices, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hF, hConnected⟩
      have hFE : F ⊆ E := hF.trans (internal_subset _ _)
      have hUnion : F = internal S F ∪ internal T F := by
        ext e
        constructor
        · intro he
          rcases Finset.mem_union.mp (hCover ▸ hFE he) with heS | heT
          · exact Finset.mem_union.mpr (.inl (mem_internal.mpr ⟨he,(mem_internal.mp heS).2⟩))
          · exact Finset.mem_union.mpr (.inr (mem_internal.mpr ⟨he,(mem_internal.mp heT).2⟩))
        · intro he
          exact Finset.union_subset (internal_subset _ _) (internal_subset _ _) he
      conv at hConnected => rw [hUnion]
      have hLeft : internal S F = internal S (internal S F) :=
        (internal_conserved (by rfl)).symm
      have hRight : internal T F = internal T (internal T F) :=
        (internal_conserved (by rfl)).symm
      obtain ⟨hcS,hcT⟩ := (connectedOn_wedge hrS hrT hCut hLeft hRight).mp hConnected
      refine ⟨(internal S F,internal T F), Finset.mem_product.mpr ⟨?_,?_⟩, hUnion.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (internal_mono (by rfl) hFE),hcS⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (internal_mono (by rfl) hFE),hcT⟩
    · rintro ⟨⟨A,B⟩,hAB,rfl⟩
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hAB
      obtain ⟨ha',hcA⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb',hcB⟩ := Finset.mem_filter.mp hb
      have hSA := Finset.mem_powerset.mp ha'
      have hTB := Finset.mem_powerset.mp hb'
      refine ⟨Finset.union_subset (hSA.trans (internal_mono Finset.subset_union_left (by rfl)))
        (hTB.trans (internal_mono Finset.subset_union_right (by rfl))),?_⟩
      exact (connectedOn_wedge hrS hrT hCut
        (internal_conserved hSA).symm (internal_conserved hTB).symm).mpr ⟨hcA,hcB⟩
  have hInj : Set.InjOn (fun p : EdgeSet n × EdgeSet n => p.1 ∪ p.2) (↑(a ×ˢ b) : Set _) := by
    rintro ⟨A,B⟩ hp ⟨C,D⟩ hq hEq
    simp only [Finset.mem_coe, Finset.mem_product] at hp hq
    have hA : A ⊆ internal S E := Finset.mem_powerset.mp (Finset.mem_filter.mp hp.1).1
    have hB : B ⊆ internal T E := Finset.mem_powerset.mp (Finset.mem_filter.mp hp.2).1
    have hC : C ⊆ internal S E := Finset.mem_powerset.mp (Finset.mem_filter.mp hq.1).1
    have hD : D ⊆ internal T E := Finset.mem_powerset.mp (Finset.mem_filter.mp hq.2).1
    change A ∪ B = C ∪ D at hEq
    apply Prod.ext
    · rw [← wedge_internal_left hCut (internal_conserved hA) (internal_conserved hB)
        (fun e he => hDiag e (internal_subset _ _ (hB he))), hEq]
      exact wedge_internal_left hCut (internal_conserved hC) (internal_conserved hD)
        (fun e he => hDiag e (internal_subset _ _ (hD he)))
    · have hCut' : T ∩ S = {r} := by rwa [Finset.inter_comm]
      rw [← wedge_internal_left hCut' (internal_conserved hB) (internal_conserved hA)
        (fun e he => hDiag e (internal_subset _ _ (hA he))),
        Finset.union_comm B A, hEq, Finset.union_comm C D]
      exact wedge_internal_left hCut' (internal_conserved hD) (internal_conserved hC)
        (fun e he => hDiag e (internal_subset _ _ (hC he)))
  unfold connectedCountOn
  rw [hSplit, Finset.card_image_of_injOn hInj, Finset.card_product]

theorem half_excludes_wedge {n : ℕ} {E : EdgeSet n} {S T : VertexSet n} {r u v : Fin n}
    (hrS : r ∈ S) (hrT : r ∈ T) (hu : u ∈ S) (hv : v ∈ T) (hur : u ≠ r) (hvr : v ≠ r)
    (hVerts : S ∪ T = Finset.univ)
    (hEdges : E = internal S E ∪ internal T E)
    (hCut : S ∩ T = {r})
    (hDiag : ∀ e ∈ E, ¬ e.IsDiag) :
    ¬ weissHalf (graph E) := by
  intro h
  have hHalf := (half_iff E hDiag).mpr h
  rw [half, decide_eq_true_eq, ← connectedCountOn_univ, ← hVerts,
    wedge_connected_count hrS hrT hEdges hCut hDiag] at hHalf
  have hCard := Finset.card_union_of_disjoint (connected_choices_disjoint hCut hDiag)
  rw [← hEdges] at hCard
  rw [hCard] at hHalf
  exact no_half_product (connected_count_strict hu hrS hur)
    (connected_count_strict hv hrT hvr) hHalf

#print axioms half_excludes_wedge

end WeissExecutableCount

namespace WeissExecutableCount

/-- In a half graph, deletion of any vertex leaves a connected graph
    when there are at least two original vertices. -/
theorem half_delete_vertex_connected {n : ℕ} (hn : 1 < n)
    (G : SimpleGraph (Fin n)) (hHalf : weissHalf G) (r : Fin n) :
    (G.induce {u | u ≠ r}).Connected := by
  classical
  let rest : Set (Fin n) := {u | u ≠ r}
  let H := G.induce rest
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨q,hq⟩ := exists_ne r
  have hNonempty : Nonempty rest := ⟨⟨q,hq⟩⟩
  by_cases h : H.Preconnected
  · exact @SimpleGraph.Connected.mk _ H h hNonempty
  have hN := h
  exfalso
  unfold SimpleGraph.Preconnected at hN
  push Not at hN
  obtain ⟨a,b,hab⟩ := hN
  let S : VertexSet n := insert r (Finset.univ.filter fun u =>
    ∃ z : rest, z.val = u ∧ H.Reachable a z)
  let T : VertexSet n := insert r (Finset.univ \ S)
  have hrS : r ∈ S := Finset.mem_insert_self _ _
  have hrT : r ∈ T := Finset.mem_insert_self _ _
  have hA : a.val ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,rfl,Reachable.rfl⟩⟩)
  have hB : b.val ∉ S := by
    intro hb
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact b.property hb
    · obtain ⟨z,hz,hreach⟩ := (Finset.mem_filter.mp hb).2
      have hz' : z = b := Subtype.ext hz
      exact hab (hz' ▸ hreach)
  have hBt : b.val ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hB⟩)
  have hVs : S ∪ T = Finset.univ := by
    ext u
    simp [T, or_comm]
  have hCut : S ∩ T = {r} := by
    ext u
    simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.2.resolve_right (fun hc => hc h.1),fun h => ⟨h.symm ▸ hrS,Or.inl h⟩⟩
  have hFull (u v : Fin n) (hAdj : G.Adj u v) : (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
    have hR (x y : Fin n) (hx : x ∈ S) (hxr : x ≠ r) (hyr : y ≠ r) (hEdge : G.Adj x y) : y ∈ S := by
      rcases Finset.mem_insert.mp hx with he | he
      · contradiction
      · obtain ⟨z,hz,hReach⟩ := (Finset.mem_filter.mp he).2
        have hStep : H.Adj z ⟨y,hyr⟩ := by
          change G.Adj z.val y
          rwa [hz]
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨y,hyr⟩,rfl,hReach.trans hStep.reachable⟩⟩)
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact Or.inl ⟨hu,hv⟩
    · by_cases he : u = r
      · exact .inr ⟨he.symm ▸ hrT,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩)⟩
      · exact (hv (hR u v hu he (fun he' => hv (he'.symm ▸ hrS)) hAdj)).elim
    · by_cases he : v = r
      · exact .inr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩),he.symm ▸ hrT⟩
      · exact (hu (hR v u hv he (fun he' => hu (he'.symm ▸ hrS)) hAdj.symm)).elim
    · exact .inr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩),
        Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩)⟩
  obtain ⟨E,hE,hGraph⟩ := all_graphs G
  have hDiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he => edges_iff.mp (Finset.mem_powerset.mp hE he)
  have hEdges : E = internal S E ∪ internal T E := by
    ext e
    constructor
    · intro he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := by
          rw [← hGraph]
          exact adj_pair.mpr ⟨he,fun h => hDiag _ he (Sym2.mk_isDiag_iff.mpr h)⟩
        rcases hFull u v hadj with hs | ht
        · exact Finset.mem_union.mpr (.inl (pair_mem_internal.mpr ⟨he,hs.1,hs.2⟩))
        · exact Finset.mem_union.mpr (.inr (pair_mem_internal.mpr ⟨he,ht.1,ht.2⟩))
    · intro he
      exact Finset.union_subset (internal_subset _ _) (internal_subset _ _) he
  apply half_excludes_wedge hrS hrT hA hBt a.property b.property hVs hEdges hCut hDiag
  rwa [hGraph]

#print axioms half_delete_vertex_connected

end WeissExecutableCount
