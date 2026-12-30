import WeissQuarticCutBudget

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem degree_four_odd_components_budget {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4) (hConn : G.Connected)
    (S : Set (Fin n)) (hS : S.Nonempty) :
    9 * ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤
      n + 7*S.ncard + 2 * ∑ v : Fin n, (4-G.degree v) := by
  classical
  let D := (⊤ : G.Subgraph).deleteVerts S
  let H := D.coe
  let U := H.oddComponents.toFinset
  let blocks (i : H.ConnectedComponent) : Finset (Fin n) :=
    i.supp.toFinset.map (.subtype (· ∈ D.verts))
  have hMem {i : H.ConnectedComponent} {v : Fin n} :
      v ∈ blocks i ↔ ∃ w : D.verts, w ∈ i.supp ∧ w.1 = v := by
    simp [blocks]
  have hDisj : Set.PairwiseDisjoint (↑U : Set H.ConnectedComponent) blocks := by
    intro i hi j hj hNe
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨x,hx,hxv⟩ := hMem.mp hvi
    obtain ⟨y,hy,hyv⟩ := hMem.mp hvj
    have hxy : x = y := Subtype.ext (hxv.trans hyv.symm)
    exact hNe (ConnectedComponent.eq_of_common_vertex hx (hxy.symm ▸ hy))
  have hApart (i : H.ConnectedComponent) (_ : i ∈ U) : Disjoint (blocks i) S.toFinset := by
    apply Finset.disjoint_left.mpr
    intro v hv hvS
    obtain ⟨x,_,hxv⟩ := hMem.mp hv
    exact x.property.2 (hxv.symm ▸ Set.mem_toFinset.mp hvS)
  have hOdd (i : H.ConnectedComponent) (hi : i ∈ U) : Odd (blocks i).card := by
    change i ∈ H.oddComponents.toFinset at hi
    unfold blocks
    rw [Finset.card_map,← Set.ncard_eq_toFinset_card']
    have hiOdd : i ∈ H.oddComponents := Set.mem_toFinset.mp hi
    exact hiOdd
  have hOutside (i : H.ConnectedComponent) (_ : i ∈ U) (v : Fin n) (hv : v ∈ blocks i)
      (w : Fin n) (hvw : G.Adj v w) (hw : w ∉ blocks i) : w ∈ S.toFinset := by
    by_contra hwS
    have hwNot : w ∉ S := fun h => hwS (Set.mem_toFinset.mpr h)
    obtain ⟨x,hx,hxv⟩ := hMem.mp hv
    let y : D.verts := ⟨w,by exact ⟨by trivial,hwNot⟩⟩
    have hAdj : D.Adj x y := Subgraph.deleteVerts_adj.mpr
      ⟨x.property.1,x.property.2,by trivial,hwNot,by simpa [hxv] using hvw⟩
    have hY := (ConnectedComponent.mem_supp_congr_adj i (Subgraph.Adj.coe hAdj)).mp hx
    exact hw (hMem.mpr ⟨y,hY,rfl⟩)
  obtain ⟨s,hs⟩ := hS
  have hS' : S.toFinset.Nonempty := ⟨s,Set.mem_toFinset.mpr hs⟩
  have hBudget := degree_four_odd_block_budget G hMax hConn S.toFinset hS' U blocks hDisj
    hApart hOdd hOutside
  simpa only [U,H,D,← Set.ncard_eq_toFinset_card'] using hBudget

theorem quartic_odd_components_budget {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) (hConn : G.Connected)
    (S : Set (Fin n)) (hS : S.Nonempty) :
    9 * ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ n + 7*S.ncard := by
  simpa [hReg] using degree_four_odd_components_budget G (fun v => le_of_eq (hReg v)) hConn S hS

theorem odd_components_ncard_le_one_of_connected {V : Type*} [Finite V]
    (G : SimpleGraph V) (hConn : G.Connected) : G.oddComponents.ncard ≤ 1 := by
  obtain ⟨v⟩ := hConn.nonempty
  have hSub : G.oddComponents ⊆ {G.connectedComponentMk v} := by
    intro c hc
    obtain ⟨w,hw⟩ := c.exists_rep
    exact Set.mem_singleton_iff.mpr
      (hw.symm.trans (ConnectedComponent.sound (hConn.preconnected w v)))
  simpa using Set.ncard_le_ncard hSub

#print axioms quartic_odd_components_budget
#print axioms odd_components_ncard_le_one_of_connected

theorem deleted_vertex_card {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts = Nat.card V - S.ncard := by
  rw [Nat.card_coe_set_eq,Subgraph.deleteVerts_verts]
  change (Set.univ \ S).ncard = Nat.card V - S.ncard
  rw [← Set.compl_eq_univ_sdiff,Set.ncard_compl]

theorem connected_delete_no_vertices {V : Type*} (G : SimpleGraph V) (hConn : G.Connected) :
    ((⊤ : G.Subgraph).deleteVerts ∅).coe.Connected := by
  have hTop : ((⊤ : G.Subgraph).deleteVerts ∅) = ⊤ := Subgraph.deleteVerts_empty
  exact (congrArg (fun M : G.Subgraph => M.coe.Connected) hTop).mpr
    ((Subgraph.topIso (G := G)).connected_iff.mpr hConn)

theorem quartic_connected_even_small_perfect_matching {n : ℕ} (hn : n < 20) (heven : Even n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (hConn : G.Connected) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply (SimpleGraph.tutte (G := G)).mpr
  intro S hViol
  let H := ((⊤ : G.Subgraph).deleteVerts S).coe
  let q := H.oddComponents.ncard
  change S.ncard < q at hViol
  have hParity : Odd q ↔ Odd (n - S.ncard) := by
    rw [show Odd q ↔ Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts) from
      odd_ncard_oddComponents H, deleted_vertex_card, Nat.card_fin]
  have hsBound : S.ncard ≤ n := by
    rw [Set.ncard_eq_toFinset_card']
    simpa using Finset.card_le_univ S.toFinset
  have hEven : n % 2 = 0 := Nat.even_iff.mp heven
  have hGap : S.ncard + 2 ≤ q := by
    simp only [Nat.odd_iff] at hParity
    omega
  by_cases hS : S.Nonempty
  · have hBudget := quartic_odd_components_budget G hReg hConn S hS
    change 9*q ≤ n + 7*S.ncard at hBudget
    have hsPos := hS.ncard_pos
    omega
  · have hEmpty := Set.not_nonempty_iff_eq_empty.mp hS
    subst S
    have hH : H.Connected := connected_delete_no_vertices G hConn
    have hQ : q ≤ 1 := odd_components_ncard_le_one_of_connected H hH
    simp only [Set.ncard_empty] at hGap
    omega

#print axioms quartic_connected_even_small_perfect_matching

end WeissExecutableCount
