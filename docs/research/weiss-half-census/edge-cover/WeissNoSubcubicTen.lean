import WeissEdgeCoverMerge
import WeissSubcubicTenReduction

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem cube_edge_pair_bound (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hCube : ∀ v, G.degree v = 3) : (connectedCount G.edgeFinset)^2 ≤ 43*7^8 := by
  classical
  let A := G.edgeFinset
  let blocks : Fin 10 → Finset (Sym2 (Fin 10)) := fun v => G.incidenceFinset v
  have hCard (w : Fin 10) : (blocks w).card = 3 :=
    (G.card_incidenceFinset_eq_degree w).trans (hCube w)
  have hFilter (w : Fin 10) : blocks w = A.filter (fun e => w ∈ e) :=
    G.incidenceFinset_eq_filter w
  have hSub (w : Fin 10) (_ : w ∈ Finset.univ) : blocks w ⊆ A := G.incidenceFinset_subset w
  have hEndpoints (a : Sym2 (Fin 10)) (ha : a ∈ A) :
      ∃ x ∈ (Finset.univ : Finset (Fin 10)), ∃ y ∈ (Finset.univ : Finset (Fin 10)), x ≠ y ∧
        ∀ w ∈ (Finset.univ : Finset (Fin 10)), a ∈ blocks w ↔ w = x ∨ w = y := by
    induction a using Sym2.inductionOn with
    | _ u v =>
      refine ⟨u,Finset.mem_univ _,v,Finset.mem_univ _,?_,fun w _ => ?_⟩
      · exact G.ne_of_adj (G.mem_edgeFinset.mp ha)
      · simp [hFilter,ha,Sym2.mem_iff]
  let u : Fin 10 := 0
  have hNonempty : (G.neighborFinset u).Nonempty := by
    exact Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree,hCube]; decide)
  obtain ⟨v,hvSet⟩ := hNonempty
  have hv : G.Adj u v := (G.mem_neighborFinset u v).mp hvSet
  have hNe := G.ne_of_adj hv
  let e := s(u,v)
  have he : e ∈ A := G.mem_edgeFinset.mpr hv
  have hHere (w : Fin 10) (_ : w ∈ Finset.univ) : e ∈ blocks w ↔ w = u ∨ w = v := by
    simp [hFilter,e,he,Sym2.mem_iff]
  have hCommon : blocks u ∩ blocks v = {e} := by
    ext a
    induction a using Sym2.inductionOn with
    | _ x y =>
      simp only [e,hFilter,Finset.mem_inter,Finset.mem_filter,Finset.mem_singleton,
        Sym2.mem_iff,Sym2.eq_iff]
      constructor
      · rintro ⟨⟨_,hU⟩,⟨_,hV⟩⟩
        rcases hU with huX | huY <;> rcases hV with hvX | hvY
        · exact (hNe (huX.trans hvX.symm)).elim
        · exact .inl ⟨huX.symm,hvY.symm⟩
        · exact .inr ⟨hvX.symm,huY.symm⟩
        · exact (hNe (huY.trans hvY.symm)).elim
      · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
        · rw [hx,hy]
          exact ⟨⟨he,.inl rfl⟩,⟨he,.inr rfl⟩⟩
        · have he' : s(v,u) ∈ A := by rw [Sym2.eq_swap]; exact he
          rw [hx,hy]
          exact ⟨⟨he',.inr rfl⟩,⟨he',.inl rfl⟩⟩
  have hMerge := merged_cover_product_bound
    (V := Fin 10) (E := Sym2 (Fin 10)) Finset.univ A blocks u v e
    (Finset.mem_univ _) (Finset.mem_univ _) hNe he hSub hEndpoints hCommon hHere
  have hConn :
      (connectedCount A : ℝ≥0) ≤
        ∑ T ∈ A.powerset, ∏ w : Fin 10, nonisolationIndicator (T ∩ blocks w) := by
    let meets := fun T => ∀ w ∈ (Finset.univ : Finset (Fin 10)), (T ∩ blocks w).Nonempty
    have hInclude : connectedSubsets A ⊆ A.powerset.filter meets := by
      intro T hT
      obtain ⟨hPow,hConnected⟩ := Finset.mem_filter.mp hT
      apply Finset.mem_filter.mpr
      refine ⟨hPow,?_⟩
      intro w _
      obtain ⟨z,hz⟩ := exists_adj_iff_not_isIsolated.mpr (hConnected.1.not_isIsolated w)
      exact ⟨s(w,z),Finset.mem_inter.mpr ⟨hz.1,by
        rw [hFilter]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hPow hz.1,Sym2.mem_iff.mpr (.inl rfl)⟩⟩⟩
    calc
      _ ≤ ((A.powerset.filter meets).card : ℝ≥0) := by exact_mod_cast Finset.card_le_card hInclude
      _ = ∑ T ∈ A.powerset, if meets T then 1 else 0 := Finset.natCast_card_filter meets _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases hMeets : meets T <;> simp [meets, nonisolationIndicator, Finset.prod_boole] at hMeets ⊢
  let q : Fin 10 → ℝ≥0 := fun w =>
    ∑ T ∈ (mergedBlocks u v e blocks w).powerset, mergedFactors u v e blocks w T ^ 2
  have hSq := pow_le_pow_left₀ (by positivity) (hConn.trans hMerge) 2
  have hProduct : (connectedCount A : ℝ≥0)^2 ≤ ∏ w : Fin 10, q w := by
    simpa only [q,← Finset.prod_pow,NNReal.sq_sqrt] using hSq
  have hue := (hHere u (Finset.mem_univ _)).mpr (.inl rfl)
  have hve := (hHere v (Finset.mem_univ _)).mpr (.inr rfl)
  have hDisj : Disjoint ((blocks u).erase e) ((blocks v).erase e) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hMem := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ha).2,(Finset.mem_erase.mp hb).2⟩
    rw [hCommon,Finset.mem_singleton] at hMem
    exact (Finset.mem_erase.mp ha).1 hMem
  have hU : q u ≤ 43 := by
    simpa [q,mergedBlocks,mergedFactors,Finset.erase_union_distrib] using
      merge_cover_factor_sq_sum_le ((blocks u).erase e) ((blocks v).erase e) hDisj
        (by rw [Finset.card_erase_of_mem hue,hCard]) (by rw [Finset.card_erase_of_mem hve,hCard])
  have hV : q v = 1 := by simp [q,mergedBlocks,mergedFactors,hNe.symm]
  have hRest (w : Fin 10) (hwu : w ≠ u) (hwv : w ≠ v) : q w = 7 := by
    have hChoices : (blocks w).powerset.filter Finset.Nonempty = (blocks w).powerset.erase ∅ := by
      ext T
      simp [Finset.nonempty_iff_ne_empty,and_comm]
    simp only [q,mergedBlocks,mergedFactors,hwu,hwv,ite_false,nonisolationIndicator,
      apply_ite (fun q : ℝ≥0 => q^2),one_pow,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_boole,hChoices,Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset,hCard]
    norm_num
  let rest := ((Finset.univ : Finset (Fin 10)).erase u).erase v
  have hv' : v ∈ (Finset.univ : Finset (Fin 10)).erase u := by simp [hNe.symm]
  have hRestCard : rest.card = 8 := by
    unfold rest
    rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem (Finset.mem_univ u)]
    decide
  have hRestProd : (∏ w ∈ rest, q w) = 7^8 := by
    calc
      _ = ∏ w ∈ rest, (7 : ℝ≥0) := by
        apply Finset.prod_congr rfl
        intro w hw
        obtain ⟨hwv,hw'⟩ := Finset.mem_erase.mp hw
        exact hRest w (Finset.mem_erase.mp hw').1 hwv
      _ = _ := by rw [Finset.prod_const,hRestCard]
  have hCastBound : (connectedCount A : ℝ≥0)^2 ≤ 43*7^8 := by
    apply hProduct.trans
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ u), ← Finset.prod_erase_mul _ _ hv']
    change ((∏ w ∈ rest, q w) * q v)*q u ≤ 43*7^8
    rw [hRestProd,hV,mul_one,mul_comm (7^8)]
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  exact_mod_cast hCastBound

theorem no_subcubic_half_order_ten (G : SimpleGraph (Fin 10))
    [DecidableRel G.Adj] (hDegree : ∀ v, G.degree v ≤ 3) : ¬ weissHalf G := by
  intro hHalf
  have hCube := half_subcubic_order_ten_is_cubic G hHalf hDegree
  have hBound := cube_edge_pair_bound G hCube
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp [hCube] at hSum
  have hCard : G.edgeFinset.card = 15 := by omega
  have hGraph : graph G.edgeFinset = G := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hLoop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeFinset he
  have hHalf' := (half_iff G.edgeFinset hLoop).mpr (hGraph.symm ▸ hHalf)
  rw [half,decide_eq_true_eq,hCard] at hHalf'
  have hExact : connectedCount G.edgeFinset = 16384 := by norm_num at hHalf'; omega
  norm_num [hExact] at hBound

#print axioms no_subcubic_half_order_ten

theorem half_subcubic_order_le_nine {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hDegree : ∀ v, G.degree v ≤ 3) :
    n ≤ 9 := by
  have hUpper := half_subcubic_order_le_ten G hHalf hDegree
  by_contra! hLarge
  have hn : n = 10 := by omega
  subst n
  exact no_subcubic_half_order_ten G hDegree hHalf

#print axioms half_subcubic_order_le_nine

end WeissExecutableCount
