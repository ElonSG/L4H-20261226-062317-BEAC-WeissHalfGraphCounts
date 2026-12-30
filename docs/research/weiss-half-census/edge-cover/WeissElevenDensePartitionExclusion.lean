import WeissDeficitMarkedEnergy
import WeissQuarticListBlocks
import WeissBalancedBlockEdges

open SimpleGraph
open scoped NNReal BigOperators Sym2

namespace WeissExecutableCount

theorem no_half_order_eleven_of_dense_partition_bounds (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (A B : Finset (Fin 11)) (hAll : A ∪ B = Finset.univ) (hDisj : Disjoint A B)
    (hSizeA : A.card = 5) (hSizeB : B.card = 6)
    (hDenseA : 6 ≤ (G.induce (A : Set (Fin 11))).edgeFinset.card)
    (hDenseB : 7 ≤ (G.induce (B : Set (Fin 11))).edgeFinset.card)
    (hFive : ∀ E : Finset (Sym2 (Fin 5)), E ⊆ edges → (∀ v, (graph E).degree v ≤ 4) →
      6 ≤ E.card → degreeFourTemplateEnergy E ≤ 553250)
    (hSix : ∀ E : Finset (Sym2 (Fin 6)), E ⊆ edges → (∀ v, (graph E).degree v ≤ 4) →
      7 ≤ E.card → degreeFourTemplateEnergy E ≤ 7923444) :
    ¬ weissHalf G := by
  classical
  intro hHalf
  let V (flag : Bool) := if flag then A else B
  let U : Finset Bool := Finset.univ
  have hCover : U.biUnion V = Finset.univ := by
    ext v
    rw [← hAll]
    simp only [Finset.mem_biUnion,U,Finset.mem_univ,true_and,Finset.mem_union,V]
    constructor
    · rintro ⟨i,hi⟩
      cases i
      · exact .inr hi
      · exact .inl hi
    · rintro (ha | hb)
      · exact ⟨true,ha⟩
      · exact ⟨false,hb⟩
  have hPairwise : Set.PairwiseDisjoint (↑U : Set Bool) V := by
    intro a _ b _ hNe
    cases a <;> cases b
    · exact (hNe rfl).elim
    · exact hDisj.symm
    · exact hDisj
    · exact (hNe rfl).elim
  have hProper (i : Bool) (_ : i ∈ U) : (V i).card < 11 := by cases i <;> simp [V,hSizeA,hSizeB]
  let cost (i : Bool) : ℕ := if i then 553250 else 7923444
  have hCost (i : Bool) (hi : i ∈ U) : (2 : ℝ≥0)^(∑ v ∈ V i, (4-G.degree v)) *
      blockCutEnergy (V i) (blockOutsideEdges G U V i) (blockInsideEdges G (V i)) ≤ (cost i : ℝ≥0) := by
    let list := (V i).toList
    let f := listVertexEmbedding list (Finset.nodup_toList _)
    let H := G.comap f
    have hBlock : V i = Finset.univ.map f := by
      rw [← list_toFinset_eq_vertex_embedding]
      exact (Finset.toList_toFinset _).symm
    apply (block_cut_energy_degree_four_deficit_bound G hMax U V hPairwise hi f hBlock).trans
    have hNd : list.Nodup := Finset.nodup_toList _
    have hSet : list.toFinset = V i := Finset.toList_toFinset _
    have hE := list_comap_edge_count_eq_induce G list hNd
    have hEdges : H.edgeFinset ⊆ edges := fun _ h => edges_iff.mpr (H.not_isDiag_of_mem_edgeFinset h)
    have hD (v : Fin list.length) : (graph H.edgeFinset).degree v ≤ 4 := by
      have hGraph : graph H.edgeFinset = H := by
        rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
      have hDegree : (graph H.edgeFinset).degree v = H.degree v := by
        simp only [← SimpleGraph.ncard_neighborSet,hGraph]
      rw [hDegree]
      refine le_trans ?_ (hMax (f v))
      rw [← G.card_neighborFinset_eq_degree,← H.card_neighborFinset_eq_degree]
      have hSub : (H.neighborFinset v).map f ⊆ G.neighborFinset (f v) := by
        intro w hw
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
        exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hu)
      simpa only [Finset.card_map] using Finset.card_le_card hSub
    have hCaseFive (j : ℕ) (hLen : j = 5) (E : Finset (Sym2 (Fin j))) (hSub : E ⊆ edges)
        (hD : ∀ v, (graph E).degree v ≤ 4) (hBig : 6 ≤ E.card) :
        degreeFourTemplateEnergy E ≤ 553250 := by subst j; exact hFive E hSub hD hBig
    have hCaseSix (j : ℕ) (hLen : j = 6) (E : Finset (Sym2 (Fin j))) (hSub : E ⊆ edges)
        (hD : ∀ v, (graph E).degree v ≤ 4) (hBig : 7 ≤ E.card) :
        degreeFourTemplateEnergy E ≤ 7923444 := by subst j; exact hSix E hSub hD hBig
    cases i
    · have hLen : list.length = 6 := by simp [list,V,hSizeB]
      have hBig : 7 ≤ H.edgeFinset.card := by
        change 7 ≤ (G.comap (listVertexEmbedding list hNd)).edgeFinset.card
        rw [hE,hSet]
        exact hDenseB
      change (degreeFourTemplateEnergy H.edgeFinset : ℝ≥0) ≤ 7923444
      exact_mod_cast hCaseSix _ hLen H.edgeFinset hEdges hD hBig
    · have hLen : list.length = 5 := by simp [list,V,hSizeA]
      have hBig : 6 ≤ H.edgeFinset.card := by
        change 6 ≤ (G.comap (listVertexEmbedding list hNd)).edgeFinset.card
        rw [hE,hSet]
        exact hDenseA
      change (degreeFourTemplateEnergy H.edgeFinset : ℝ≥0) ≤ 553250
      exact_mod_cast hCaseFive _ hLen H.edgeFinset hEdges hD hBig
  let D := ∑ v : Fin 11, (4-G.degree v)
  let C := connectedCount G.edgeFinset
  let m := G.edgeFinset.card
  have hC := connected_count_sq_degree_four_deficit_bound G U V hCover hPairwise hProper cost hCost
  have hScore : 2^D*C^2 ≤ 553250*7923444 := by
    simpa [D,C,U,cost,Fintype.prod_bool,mul_comm] using hC
  have hSum : (∑ v : Fin 11, G.degree v) + D = 44 := by
    unfold D
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin 11, (4 : ℕ) := Finset.sum_congr rfl (fun v _ => Nat.add_sub_of_le (hMax v))
      _ = _ := by decide
  have hBudget : D + m*2 = 44 := by
    rw [G.sum_degrees_eq_twice_card_edges] at hSum
    unfold m
    omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hHalf' := (half_iff G.edgeFinset (fun _ he => G.not_isDiag_of_mem_edgeFinset he)).mpr
    (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq] at hHalf'
  change 2*C = 2^m at hHalf'
  have hScale : (2 : ℕ)^44 = 4*(2^D*C^2) := by
    calc
      _ = 2^(D + m*2) := by rw [hBudget]
      _ = 2^D*(2^m)^2 := by rw [pow_add,pow_mul]
      _ = _ := by rw [← hHalf']; ring
  have hImpossible : (2 : ℕ)^44 ≤ 4*(553250*7923444) :=
    hScale.trans_le (Nat.mul_le_mul_left 4 hScore)
  norm_num at hImpossible

#print axioms no_half_order_eleven_of_dense_partition_bounds

end WeissExecutableCount
