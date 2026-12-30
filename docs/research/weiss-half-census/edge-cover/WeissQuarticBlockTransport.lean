import WeissBlockMarkedEnergy
import WeissQuarticBlockGeometry
import WeissQuarticTemplateEnergy

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

private theorem powerset_map_eq {A B : Type*} (s : Finset A) (f : A ↪ B) :
    (s.map f).powerset = s.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  ext t
  rw [Finset.mem_powerset,Finset.subset_map_iff]
  simp only [Finset.mem_map,Finset.mem_powerset]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩

private theorem edge_crosses_map_iff {k n : ℕ} (f : Fin k ↪ Fin n)
    (e : Sym2 (Fin k)) (A : Finset (Fin k)) :
    ((∃ v ∈ f.sym2Map e, v ∈ A.map f) ∧ (∃ v ∈ f.sym2Map e, v ∉ A.map f)) ↔
      (∃ v ∈ e, v ∈ A) ∧ (∃ v ∈ e, v ∉ A) := by
  constructor
  · rintro ⟨⟨v,hv,hvA⟩,⟨w,hw,hwA⟩⟩
    obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
    obtain ⟨y,hy,rfl⟩ := Sym2.mem_map.mp hw
    exact ⟨⟨x,hx,(Finset.mem_map' f).mp hvA⟩,
      ⟨y,hy,fun hyA => hwA ((Finset.mem_map' f).mpr hyA)⟩⟩
  · rintro ⟨⟨v,hv,hvA⟩,⟨w,hw,hwA⟩⟩
    exact ⟨⟨f v,Sym2.mem_map.mpr ⟨v,hv,rfl⟩,(Finset.mem_map' f).mpr hvA⟩,
      ⟨f w,Sym2.mem_map.mpr ⟨w,hw,rfl⟩,fun h => hwA ((Finset.mem_map' f).mp h)⟩⟩

theorem marked_block_cuts_map_iff {k n : ℕ} (f : Fin k ↪ Fin n)
    (hit : Finset (Fin k)) (T : Finset (Sym2 (Fin k))) :
    markedBlockCutsCovered (Finset.univ.map f) (hit.map f) (T.map f.sym2Map) ↔
      markedCutsCovered hit T := by
  have hCut (A : Finset (Fin k)) :
      ((A.map f ∩ hit.map f).Nonempty ∨
        ∃ e ∈ T.map f.sym2Map, (∃ v ∈ e, v ∈ A.map f) ∧ (∃ v ∈ e, v ∉ A.map f)) ↔
        (A ∩ hit).Nonempty ∨ ∃ e ∈ T, (∃ v ∈ e, v ∈ A) ∧ (∃ v ∈ e, v ∉ A) := by
    rw [← Finset.map_inter,Finset.map_nonempty]
    apply or_congr_right
    constructor
    · rintro ⟨e,he,hCross⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
      exact ⟨p,hp,(edge_crosses_map_iff f p A).mp hCross⟩
    · rintro ⟨p,hp,hCross⟩
      exact ⟨f.sym2Map p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,(edge_crosses_map_iff f p A).mpr hCross⟩
  constructor
  · intro h A hA hNonempty
    have hSub : A.map f ⊆ (Finset.univ : Finset (Fin k)).map f :=
      Finset.map_subset_map.mpr (Finset.subset_univ _)
    exact (hCut A).mp (h (A.map f) (Finset.mem_powerset.mpr hSub)
      (Finset.map_nonempty.mpr hNonempty))
  · intro h A hA hNonempty
    obtain ⟨B,_,rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hA)
    exact (hCut B).mpr (h B (Finset.mem_powerset.mpr (Finset.subset_univ _))
      (Finset.map_nonempty.mp hNonempty))

private theorem marked_choice_count_map {k n : ℕ} (f : Fin k ↪ Fin n)
    (hit : Finset (Fin k)) (E : Finset (Sym2 (Fin k))) :
    (((E.map f.sym2Map).powerset.filter (markedBlockCutsCovered
      (Finset.univ.map f) (hit.map f))).card) =
        (E.powerset.filter (markedCutsCovered hit)).card := by
  classical
  rw [powerset_map_eq,Finset.filter_map,Finset.card_map]
  congr 1
  exact Finset.filter_congr fun T _ => marked_block_cuts_map_iff f hit T

theorem quartic_block_cut_energy_eq_template {n k : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (U : Finset I) (blocks : I → Finset (Fin n))
    (hDisj : Set.PairwiseDisjoint (↑U : Set I) blocks) {i : I} (hi : i ∈ U)
    (f : Fin k ↪ Fin n) (hBlock : blocks i = (Finset.univ : Finset (Fin k)).map f) :
    blockCutEnergy (blocks i) (blockOutsideEdges G U blocks i) (blockInsideEdges G (blocks i)) =
      (degreeFourTemplateEnergy (G.comap f).edgeFinset : ℝ≥0) := by
  classical
  let E := (G.comap f).edgeFinset
  let B := blockOutsideEdges G U blocks i
  let V := blocks i
  have hBoundary (e) (he : e ∈ B) : ∃ u ∈ V, ∃ v ∉ V, e = s(u,v) :=
    ((block_outside_edges_iff_crossing G U blocks hDisj hi e).mp he).2
  rw [block_cut_energy_eq_marked_choice_sum V B _ hBoundary]
  have hPow : V.powerset = ((Finset.univ : Finset (Fin k)).powerset).map
      (Finset.mapEmbedding f).toEmbedding := by
    change (blocks i).powerset = _
    rw [hBlock,powerset_map_eq]
  have hI : blockInsideEdges G V = E.map f.sym2Map := by
    change blockInsideEdges G (blocks i) = E.map f.sym2Map
    rw [hBlock]
    exact (mapped_comap_edges_eq_block_inside G f).symm
  have hGraph : graph E = G.comap f := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  unfold degreeFourTemplateEnergy
  exact_mod_cast (show (∑ H ∈ V.powerset, (∏ i ∈ H, (2^(boundaryEdgesAt B i).card-1)) *
      ((blockInsideEdges G V).powerset.filter (markedBlockCutsCovered V H)).card^2) =
        ∑ H ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ v ∈ H, (2^(4-(graph E).degree v)-1)) *
            ((E.powerset.filter (markedCutsCovered H)).card)^2 from by
    rw [hPow, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro H hH
    change (∏ u ∈ H.map f, (2^(boundaryEdgesAt B u).card-1)) *
      ((blockInsideEdges G V).powerset.filter (markedBlockCutsCovered V (H.map f))).card^2 = _
    have hCount : ((blockInsideEdges G V).powerset.filter
          (markedBlockCutsCovered V (H.map f))).card =
        (E.powerset.filter (markedCutsCovered H)).card := by
      rw [hI, show V = Finset.univ.map f from hBlock]
      exact marked_choice_count_map f H E
    rw [hCount,Finset.prod_map]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    dsimp only [boundaryEdgesAt]
    rw [show B = blockOutsideEdges G U blocks i from rfl,
      boundary_slot_card_eq_degree_sub_comap G U blocks hDisj hi f hBlock a,hReg]
    simp_rw [← SimpleGraph.ncard_neighborSet,hGraph])

#print axioms marked_block_cuts_map_iff
#print axioms quartic_block_cut_energy_eq_template

end WeissExecutableCount
