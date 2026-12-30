import WeissQuarticTwelvePlan
import WeissRefineCycleLists
import WeissQuarticBlockTransport

open SimpleGraph
open scoped BigOperators NNReal

namespace WeissExecutableCount

theorem no_regular_half_order_twelve_of_block_bounds
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (hBounds : ∀ l (hNd : l.Nodup) b, QuarticTwelveBlock G l b →
      degreeFourTemplateEnergy (G.comap (listVertexEmbedding l hNd)).edgeFinset ≤ b) :
    ¬ weissHalf G := by
  classical
  intro hHalf
  obtain ⟨L,hCover,hDisj,hCycles⟩ := quartic_spanning_cycle_lists G hReg
  have hMin (l) (hl : l ∈ L) : 3 ≤ l.length := (hCycles l hl).2.1
  have hNodup (l : L) : l.1.Nodup := (hCycles l.1 l.property).1
  have hSum := cycle_list_length_sum L hCover hDisj (fun l hl => hNodup ⟨l,hl⟩)
  have hLen := quartic_twelve_cycle_lengths L hMin hSum
  have hPlan (l : L) := quartic_twelve_choose_blocks_for_cycle G hReg L hCover hDisj hCycles l
    (hLen l.1 l.property)
  choose plan hPerm hProd hBlock using hPlan
  let Q (l : L) := (plan l).map Prod.fst
  let I := CycleRefinementIndex Q
  let U : Finset I := Finset.univ
  let p := cycleRefinementList Q
  let V (i : I) := (p i).toFinset
  obtain ⟨hAll,hPairwise,hNd⟩ := cycle_refinement_partition L Q hPerm hCover hDisj hNodup
  let planIdx (i : I) : Fin (plan i.1).length :=
    ⟨i.2.val,by simpa only [Q,List.length_map] using i.2.isLt⟩
  let bound (i : I) := ((plan i.1).get (planIdx i)).2
  have hType (i : I) : QuarticTwelveBlock G (p i) (bound i) := by
    have h := hBlock i.1 _ (List.get_mem (plan i.1) (planIdx i))
    simpa only [p,cycleRefinementList,Q,List.get_eq_getElem,List.getElem_map,bound,planIdx] using h
  have hProper (i : I) (_ : i ∈ U) : (V i).card < 12 := by
    have hSize := (quartic_twelve_block_length (hType i)).2
    change (p i).toFinset.card < 12
    rw [List.toFinset_card_of_nodup (hNd i)]
    change (p i).length < 12
    omega
  have hCost (i : I) (hi : i ∈ U) :
      blockCutEnergy (V i) (blockOutsideEdges G U V i) (blockInsideEdges G (V i)) ≤
        (bound i : ℝ≥0) := by
    let f := listVertexEmbedding (p i) (hNd i)
    have hV : V i = Finset.univ.map f := list_toFinset_eq_vertex_embedding (p i) (hNd i)
    rw [quartic_block_cut_energy_eq_template G hReg U V hPairwise hi f hV]
    exact_mod_cast hBounds (p i) (hNd i) (bound i) (hType i)
  have hProdBound : (∏ i : I, bound i) = ∏ l ∈ L, quarticTwelveCycleCost l.length := by
    rw [Fintype.prod_sigma]
    calc
      _ = ∏ l : L, quarticTwelveCycleCost l.1.length := by
        apply Finset.prod_congr rfl
        intro l _
        have h := Fin.prod_univ_fun_getElem (plan l) Prod.snd
        change (∏ i : Fin (Q l).length, ((plan l).get (planIdx ⟨l,i⟩)).2) = _
        rw [← hProd l,← h]
        apply Fintype.prod_equiv (finCongr (List.length_map Prod.fst))
        intro i
        rfl
      _ = _ := by
        rw [Finset.univ_eq_attach]
        exact Finset.prod_attach L (fun l => quarticTwelveCycleCost l.length)
  have hBudget : 4*(∏ i : I, bound i) < 16^12 := by
    rw [hProdBound]
    have hListSum : (L.toList.map List.length).sum = 12 :=
      (Finset.sum_map_toList L List.length).trans hSum
    have hListMin : ∀ v ∈ L.toList.map List.length, 3 ≤ v := by
      intro v hv
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      exact hMin l (Finset.mem_toList.mp hl)
    have h := quartic_twelve_cycle_cost_product_lt _ hListMin hListSum
    simpa only [List.map_map,Finset.prod_map_toList,Function.comp_apply] using h
  let C := connectedCount G.edgeFinset
  have hConnect : (C : ℝ≥0)^2 ≤ ∏ i ∈ U, blockCutEnergy
      (V i) (blockOutsideEdges G U V i) (blockInsideEdges G (V i)) := by
    have h := connected_count_le_partition_cut_product G U V hAll hPairwise hProper
    simpa only [C,← Finset.prod_pow,NNReal.sq_sqrt,blockCutEnergy] using
      pow_le_pow_left₀ (by positivity) h 2
  have hNat : C^2 ≤ ∏ i : I, bound i := by
    have h := hConnect.trans (Finset.prod_le_prod hCost)
    rw [← Nat.cast_prod] at h
    exact_mod_cast h
  have hE : G.edgeFinset.card = 24 := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hReg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at h
    omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hHalf' := (half_iff G.edgeFinset (fun _ he => G.not_isDiag_of_mem_edgeFinset he)).mpr
    (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq,hE] at hHalf'
  have hExact : C = 8388608 := by
    change 2*C = 2^24 at hHalf'
    norm_num at hHalf'
    omega
  have hSquare : 16^12 = 4*C^2 := by rw [hExact]; norm_num
  exact (not_lt_of_ge (hSquare.symm ▸ Nat.mul_le_mul_left 4 hNat)) hBudget

#print axioms no_regular_half_order_twelve_of_block_bounds

end WeissExecutableCount
