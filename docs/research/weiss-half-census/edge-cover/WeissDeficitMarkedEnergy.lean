import WeissBlockMarkedEnergy
import WeissQuarticBlockGeometry
import WeissQuarticBlockTransport
import WeissMarkedMaskClosure

open SimpleGraph
open scoped BigOperators Sym2 NNReal

namespace WeissExecutableCount

def capacityEnergy {n : ℕ} (E : Finset (Sym2 (Fin n))) (slots : Fin n → ℕ) : ℕ :=
  ∑ H ∈ (Finset.univ : Finset (Fin n)).powerset,
    (∏ v ∈ H, (2^(slots v)-1)) * (E.powerset.filter (markedCutsCovered H)).card^2

private theorem marked_choice_count_monotone {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (H K : Finset (Fin n)) (hSub : H ⊆ K) :
    (E.powerset.filter (markedCutsCovered H)).card ≤
      (E.powerset.filter (markedCutsCovered K)).card := by
  classical
  apply Finset.card_le_card
  intro T hT
  obtain ⟨hT,hCuts⟩ := Finset.mem_filter.mp hT
  refine Finset.mem_filter.mpr ⟨hT,fun A hA hNonempty => ?_⟩
  rcases hCuts A hA hNonempty with ⟨v,hv⟩ | hCross
  · obtain ⟨hvA,hvH⟩ := Finset.mem_inter.mp hv
    exact .inl ⟨v,Finset.mem_inter.mpr ⟨hvA,hSub hvH⟩⟩
  · exact .inr hCross

private theorem capacity_energy_halving {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (slots : Fin n → ℕ) (a : Fin n) (ha : 0 < slots a) :
    2*capacityEnergy E (Function.update slots a (slots a-1)) ≤ capacityEnergy E slots := by
  classical
  let U : Finset (Fin n) := Finset.univ.erase a
  let weight (s : Fin n → ℕ) (H : Finset (Fin n)) := ∏ v ∈ H, (2^(s v)-1)
  let count (H : Finset (Fin n)) := (E.powerset.filter (markedCutsCovered H)).card
  let f (s : Fin n → ℕ) (H : Finset (Fin n)) := weight s H * (count H)^2
  let slots' := Function.update slots a (slots a-1)
  have haU : a ∉ U := Finset.notMem_erase _ _
  have hU : insert a U = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hSplit (s : Fin n → ℕ) : capacityEnergy E s =
      ∑ H ∈ U.powerset, (f s H + f s (insert a H)) := by
    unfold capacityEnergy
    rw [← hU,Finset.sum_powerset_insert haU,← Finset.sum_add_distrib]
  rw [hSplit slots',hSplit slots,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro H hH
  have haH : a ∉ H := fun h => haU (Finset.mem_powerset.mp hH h)
  have hWeight : weight slots' H = weight slots H := by
    unfold weight
    apply Finset.prod_congr rfl
    intro v hv
    have hNe : v ≠ a := fun h => haH (h ▸ hv)
    simp [slots',Function.update_of_ne hNe]
  have hF (s : Fin n → ℕ) :
      f s (insert a H) = (2^(s a)-1)*weight s H*(count (insert a H))^2 := by
    simp [f,weight,Finset.prod_insert haH]
  rw [hF slots',hF slots]
  unfold f
  rw [hWeight]
  have hSlots : slots' a = slots a-1 := by simp [slots']
  rw [hSlots]
  have hMon := pow_le_pow_left' (marked_choice_count_monotone E H (insert a H)
    (Finset.subset_insert _ _)) 2
  have hPow : 2^(slots a) = 2*2^(slots a-1) := by
    calc
      2^(slots a) = 2^((slots a-1)+1) := congrArg (fun q : ℕ => 2^q) (by omega)
      _ = _ := by rw [pow_succ,Nat.mul_comm]
  have hPos : 0 < 2^(slots a-1) := by positivity
  rw [hPow]
  let x := count H ^ 2
  let y := count (insert a H) ^ 2
  change 2*(weight slots H*x+(2^(slots a-1)-1)*weight slots H*y) ≤
      weight slots H*x+(2*2^(slots a-1)-1)*weight slots H*y
  have hBound : x ≤ y := hMon
  have hMain : 2*(x+(2^(slots a-1)-1)*y) ≤ x+(2*2^(slots a-1)-1)*y := by
    zify [show 1 ≤ 2^(slots a-1) by omega,show 1 ≤ 2*2^(slots a-1) by omega]
    nlinarith
  calc
    _ = (weight slots H)*(2*(x+(2^(slots a-1)-1)*y)) := by ring
    _ ≤ (weight slots H)*(x+(2*2^(slots a-1)-1)*y) := Nat.mul_le_mul_left _ hMain
    _ = _ := by ring

#print axioms capacity_energy_halving

theorem capacity_energy_compare {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (small large : Fin n → ℕ) (hLe : ∀ v, small v ≤ large v) :
    2^(∑ v : Fin n, (large v-small v)) * capacityEnergy E small ≤ capacityEnergy E large := by
  classical
  let gap (s : Fin n → ℕ) := ∑ v : Fin n, (s v-small v)
  by_cases hEq : small = large
  · subst large
    simp
  have hSome : ∃ a, small a < large a := by
    by_contra! hNone
    exact hEq (funext (fun a => le_antisymm (hLe a) (hNone a)))
  obtain ⟨a,ha⟩ := hSome
  let reduced := Function.update large a (large a-1)
  have hNew (v) : small v ≤ reduced v := by
    by_cases hv : v = a
    · subst v
      simp only [reduced,Function.update_self]
      omega
    · simpa only [reduced,Function.update_of_ne hv] using hLe v
  have hGap : gap large = gap reduced + 1 := by
    unfold gap
    have hLocal (v : Fin n) : large v-small v = reduced v-small v + (if v = a then 1 else 0) := by
      by_cases hv : v = a
      · subst v
        simp only [reduced,Function.update_self,ite_true]
        omega
      · simp [reduced,hv]
    simp_rw [hLocal]
    rw [Finset.sum_add_distrib]
    simp
  have hRec : 2^(gap reduced) * capacityEnergy E small ≤ capacityEnergy E reduced :=
    capacity_energy_compare E small reduced hNew
  change 2^(gap large) * capacityEnergy E small ≤ capacityEnergy E large
  rw [hGap,pow_succ,mul_comm (2^(gap reduced)),mul_assoc]
  exact (Nat.mul_le_mul_left 2 hRec).trans (capacity_energy_halving E large a (by omega))
termination_by ∑ v : Fin n, (large v-small v)
decreasing_by
  change gap reduced < gap large
  omega

#print axioms capacity_energy_compare

private theorem capacity_powerset_map_eq {A B : Type*} (s : Finset A) (g : A ↪ B) :
    (s.map g).powerset = s.powerset.map (Finset.mapEmbedding g).toEmbedding := by
  ext t
  rw [Finset.mem_powerset,Finset.subset_map_iff]
  simp only [Finset.mem_map,Finset.mem_powerset]
  constructor <;> rintro ⟨u,hu,rfl⟩ <;> exact ⟨u,hu,rfl⟩

theorem capacity_energy_of_collected_block {n k : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (blocks : I → Finset (Fin n)) (hDisj : Set.PairwiseDisjoint (↑U : Set I) blocks)
    {i : I} (hi : i ∈ U) (f : Fin k ↪ Fin n)
    (hBlock : blocks i = (Finset.univ : Finset (Fin k)).map f) :
    blockCutEnergy (blocks i) (blockOutsideEdges G U blocks i) (blockInsideEdges G (blocks i)) =
      (capacityEnergy (G.comap f).edgeFinset (fun v => G.degree (f v)-(G.comap f).degree v) : ℝ≥0) := by
  classical
  let E := (G.comap f).edgeFinset
  let B := blockOutsideEdges G U blocks i
  let V := blocks i
  let I₀ := blockInsideEdges G V
  have hBoundary (e) (he : e ∈ B) : ∃ u ∈ V, ∃ v ∉ V, e = s(u,v) :=
    ((block_outside_edges_iff_crossing G U blocks hDisj hi e).mp he).2
  rw [block_cut_energy_eq_marked_choice_sum V B _ hBoundary]
  have hV : V = Finset.univ.map f := hBlock
  have hE : I₀ = E.map f.sym2Map := by
    change blockInsideEdges G V = E.map f.sym2Map
    rw [hV]
    exact (mapped_comap_edges_eq_block_inside G f).symm
  have hCounts (H : Finset (Fin k)) :
      (I₀.powerset.filter (markedBlockCutsCovered V (H.map f))).card =
        (E.powerset.filter (markedCutsCovered H)).card := by
    rw [hE,hV,capacity_powerset_map_eq,Finset.filter_map,Finset.card_map]
    congr 1
    exact Finset.filter_congr fun T _ => marked_block_cuts_map_iff f H T
  unfold capacityEnergy
  rw [show V.powerset = ((Finset.univ : Finset (Fin k)).powerset).map (Finset.mapEmbedding f).toEmbedding
    from (congrArg Finset.powerset hV).trans (capacity_powerset_map_eq Finset.univ f),Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro H _
  change (∏ v ∈ H.map f, (2^(boundaryEdgesAt B v).card-1)) *
      (I₀.powerset.filter (markedBlockCutsCovered V (H.map f))).card^2 = _
  rw [hCounts,Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (fun j : ℕ => 2^j-1)
    (boundary_slot_card_eq_degree_sub_comap G U blocks hDisj hi f hBlock v)

#print axioms capacity_energy_of_collected_block

theorem degree_four_capacity_bound_aux {n : ℕ} (E : Finset (Sym2 (Fin n))) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hGraph : graph E = H) (d : Fin n → ℕ)
    (hMin : ∀ v, H.degree v ≤ d v) (hMax : ∀ v, d v ≤ 4) :
    2^(∑ v : Fin n, (4-d v)) * capacityEnergy E (fun v => d v-H.degree v) ≤
      degreeFourTemplateEnergy E := by
  let small (v : Fin n) := d v-H.degree v
  let large (v : Fin n) := 4-H.degree v
  have hLe (v) : small v ≤ large v := Nat.sub_le_sub_right (hMax v) _
  have hDelta : (∑ v : Fin n, (large v-small v)) = ∑ v : Fin n, (4-d v) := by
    apply Finset.sum_congr rfl
    intro v _
    have hd := hMin v
    have hD := hMax v
    dsimp [small,large]
    omega
  have hEnergy : capacityEnergy E large = degreeFourTemplateEnergy E := by
    unfold capacityEnergy degreeFourTemplateEnergy
    apply Finset.sum_congr rfl
    intro L _
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    have hDegree : (graph E).degree v = H.degree v := by
      simp only [← SimpleGraph.ncard_neighborSet,hGraph]
    rw [hDegree]
  have h := capacity_energy_compare E small large hLe
  rwa [hDelta,hEnergy] at h

#print axioms degree_four_capacity_bound_aux

theorem block_cut_energy_degree_four_deficit_bound {n k : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (U : Finset I) (V : I → Finset (Fin n)) (hDisj : Set.PairwiseDisjoint (↑U : Set I) V)
    {i : I} (hi : i ∈ U) (f : Fin k ↪ Fin n) (hBlock : V i = Finset.univ.map f) :
    (2 : ℝ≥0)^(∑ v ∈ V i, (4-G.degree v)) *
      blockCutEnergy (V i) (blockOutsideEdges G U V i) (blockInsideEdges G (V i)) ≤
        (degreeFourTemplateEnergy (G.comap f).edgeFinset : ℝ≥0) := by
  classical
  let H := G.comap f
  have hGraph : graph H.edgeFinset = H := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hMin (v : Fin k) : H.degree v ≤ G.degree (f v) := by
    rw [← G.card_neighborFinset_eq_degree,← H.card_neighborFinset_eq_degree]
    have hSub : (H.neighborFinset v).map f ⊆ G.neighborFinset (f v) := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hu)
    simpa only [Finset.card_map] using Finset.card_le_card hSub
  have h := degree_four_capacity_bound_aux H.edgeFinset H hGraph
    (fun v => G.degree (f v)) hMin (fun v => hMax (f v))
  rw [capacity_energy_of_collected_block G U V hDisj hi f hBlock,hBlock,Finset.sum_map]
  exact_mod_cast h

theorem connected_count_sq_degree_four_deficit_bound {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset I) (V : I → Finset (Fin n))
    (hCover : U.biUnion V = Finset.univ) (hDisj : Set.PairwiseDisjoint (↑U : Set I) V)
    (hProper : ∀ i ∈ U, (V i).card < n) (cost : I → ℕ)
    (hCost : ∀ i ∈ U, (2 : ℝ≥0)^(∑ v ∈ V i, (4-G.degree v)) *
      blockCutEnergy (V i) (blockOutsideEdges G U V i) (blockInsideEdges G (V i)) ≤
        (cost i : ℝ≥0)) :
    2^(∑ v : Fin n, (4-G.degree v)) * (connectedCount G.edgeFinset)^2 ≤ ∏ i ∈ U, cost i := by
  classical
  let C := connectedCount G.edgeFinset
  let W (i : I) := blockCutEnergy (V i) (blockOutsideEdges G U V i) (blockInsideEdges G (V i))
  have hConnect : (C : ℝ≥0)^2 ≤ ∏ i ∈ U, W i := by
    have h := connected_count_le_partition_cut_product G U V hCover hDisj hProper
    simpa only [C,W,← Finset.prod_pow,NNReal.sq_sqrt,blockCutEnergy] using
      pow_le_pow_left₀ (by positivity) h 2
  have hDeficit : (∑ i ∈ U, ∑ v ∈ V i, (4-G.degree v)) = ∑ v : Fin n, (4-G.degree v) := by
    rw [← Finset.sum_biUnion hDisj,hCover]
  have hProduct := Finset.prod_le_prod hCost
  change (∏ i ∈ U, (2 : ℝ≥0)^(∑ v ∈ V i, (4-G.degree v))*W i) ≤ _ at hProduct
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hDeficit] at hProduct
  have result := (mul_le_mul_of_nonneg_left hConnect (show (0 : ℝ≥0) ≤ (2 : ℝ≥0)^_ by positivity)).trans
    hProduct
  rw [← Nat.cast_prod] at result
  exact_mod_cast result

#print axioms connected_count_sq_degree_four_deficit_bound

end WeissExecutableCount
