import WeissQuarticCyclePartition
import WeissQuarticBlockTransport

open SimpleGraph
open scoped BigOperators NNReal

namespace WeissExecutableCount

def quarticShapeSkeleton (s : ℕ × Bool) :=
  if s.2 then templateCycleEdges s.1 else templatePathEdges s.1

private theorem allowed_quartic_shape_bounds (s : ℕ × Bool) (h : s ∈ allowedQuarticShapes) :
    2 ≤ s.1 ∧ s.1 ≤ 5 := by
  simp [allowedQuarticShapes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem no_regular_half_order_thirteen_of_template_envelopes
    (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (hEnvelopes : ∀ s ∈ allowedQuarticShapes, ∀ E ∈ (edges : Finset (Sym2 (Fin s.1))).powerset,
      quarticShapeSkeleton s ⊆ E → degreeFourTemplateEnergy E ≤ quarticBlockCost s) :
    ¬ weissHalf G := by
  classical
  intro hHalf
  obtain ⟨L,hCover,hDisj,hCycles⟩ := quartic_spanning_cycle_lists G hReg
  have hSum := cycle_list_length_sum L hCover hDisj (fun l hl => (hCycles l hl).1)
  have hBounds := cycle_length_bounds_at_thirteen L hSum (fun l hl => (hCycles l hl).2.1)
  let I := QuarticCyclePlanIndex L
  let U : Finset I := Finset.univ
  let V := quarticCyclePlanVertices L
  let shape (z : I) := quarticChunkShape z.1.1 z.2
  let p (z : I) := quarticChunk z.1.1 z.2
  obtain ⟨hAll,hPairwise⟩ :=
    cycle_plan_vertices_partition L hCover hDisj (fun l hl => (hCycles l hl).1) hBounds
  have hProps (z : I) : (p z).Nodup ∧ (p z).length = (shape z).1 ∧
      shape z ∈ allowedQuarticShapes ∧ followsPath G (p z) ∧
        ((shape z).2 = true → followsCycle G (p z)) := by
    obtain ⟨hMin,hMax,hEleven,hTwelve⟩ := hBounds z.1.1 z.1.property
    obtain ⟨hNd,_,hCycle⟩ := hCycles z.1.1 z.1.property
    exact quarticChunk_properties z.1.1 hMin hMax hEleven hTwelve hNd hCycle z.2
  have hProper (z : I) (_ : z ∈ U) : (V z).Nonempty ∧ (V z).card < 13 := by
    obtain ⟨hNd,hLen,hShape,_,_⟩ := hProps z
    obtain ⟨hMin,hMax⟩ := allowed_quartic_shape_bounds _ hShape
    have hCard : (V z).card = (shape z).1 :=
      (List.toFinset_card_of_nodup hNd).trans hLen
    exact ⟨Finset.card_pos.mp (by omega),by omega⟩
  have hCost (z : I) (hz : z ∈ U) :
      blockCutEnergy (V z) (blockOutsideEdges G U V z) (blockInsideEdges G (V z)) ≤
        (quarticBlockCost (shape z) : ℝ≥0) := by
    obtain ⟨hNd,hLen,hShape,hPath,hCycle⟩ := hProps z
    let f := listVertexEmbedding (p z) hNd
    let s := ((p z).length,(shape z).2)
    have hV : V z = Finset.univ.map f := list_toFinset_eq_vertex_embedding (p z) hNd
    have hsEq : s = shape z := by
      change ((p z).length,(shape z).2) = shape z
      rw [hLen,Prod.eta]
    have hs : s ∈ allowedQuarticShapes := hsEq.symm ▸ hShape
    rw [quartic_block_cut_energy_eq_template G hReg U V hPairwise hz f hV]
    have hTemplate : quarticShapeSkeleton s ⊆ (G.comap f).edgeFinset := by
      unfold quarticShapeSkeleton
      split_ifs with hCycleFlag
      · have hLong : 1 < (p z).length := by
          have h := (allowed_quartic_shape_bounds s hs).1
          change 2 ≤ (p z).length at h
          omega
        exact templateCycleEdges_subset_of_list G (p z) hNd hLong (hCycle hCycleFlag)
      · exact templatePathEdges_subset_of_list G (p z) hNd hPath
    have hSet : (G.comap f).edgeFinset ∈
        (edges : Finset (Sym2 (Fin (p z).length))).powerset :=
      Finset.mem_powerset.mpr (fun e he => edges_iff.mpr ((G.comap f).not_isDiag_of_mem_edgeFinset he))
    have hNat := hEnvelopes s hs _ hSet hTemplate
    exact_mod_cast (hNat.trans_eq (congrArg quarticBlockCost hsEq))
  let C := connectedCount G.edgeFinset
  have hConnect : (C : ℝ≥0)^2 ≤ ∏ z ∈ U, blockCutEnergy
      (V z) (blockOutsideEdges G U V z) (blockInsideEdges G (V z)) := by
    have h := connected_count_le_partition_cut_product G U V hAll hPairwise
      (fun z hz => (hProper z hz).2)
    simpa only [C,← Finset.prod_pow,NNReal.sq_sqrt,blockCutEnergy] using
      pow_le_pow_left₀ (by positivity) h 2
  have hNat : C^2 ≤ ∏ z : I, quarticBlockCost (shape z) := by
    have h := hConnect.trans (Finset.prod_le_prod hCost)
    rw [← Nat.cast_prod] at h
    exact_mod_cast h
  have hBudget : 4*(∏ z : I, quarticBlockCost (shape z)) < 16^13 := by
    rw [show (∏ z : I, quarticBlockCost (shape z)) = ∏ l ∈ L, quarticCycleCost l.length from
      quartic_cycle_plan_product L]
    have hListSum : (L.toList.map List.length).sum = 13 :=
      (Finset.sum_map_toList L List.length).trans hSum
    have hListMin : ∀ v ∈ L.toList.map List.length, 3 ≤ v := by
      intro v hv
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      exact (hBounds l (Finset.mem_toList.mp hl)).1
    have h := degree_four_cycle_sum_at_thirteen _ hListMin hListSum
    simpa only [List.map_map,Finset.prod_map_toList,Function.comp_apply] using h
  have hE : G.edgeFinset.card = 26 := by
    have hn := G.sum_degrees_eq_twice_card_edges
    simp only [hReg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hn
    omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeFinset he
  have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq,hE] at hHalf'
  have hExact : C = 33554432 := by
    change 2*C = 2^26 at hHalf'
    norm_num at hHalf'
    omega
  have hSquare : 16^13 = 4*C^2 := by rw [hExact]; norm_num
  exact (not_lt_of_ge (hSquare.symm ▸ Nat.mul_le_mul_left 4 hNat)) hBudget

#print axioms no_regular_half_order_thirteen_of_template_envelopes

end WeissExecutableCount
