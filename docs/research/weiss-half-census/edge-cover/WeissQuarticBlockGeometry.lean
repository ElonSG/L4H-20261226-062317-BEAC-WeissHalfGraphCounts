import WeissPartitionGeometry

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

theorem block_outside_edges_iff_crossing {n : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (blocks : I → Finset (Fin n))
    (hDisj : Set.PairwiseDisjoint (↑U : Set I) blocks) {i : I} (hi : i ∈ U)
    (e : Sym2 (Fin n)) :
    e ∈ blockOutsideEdges G U blocks i ↔
      e ∈ G.edgeFinset ∧ ∃ u ∈ blocks i, ∃ v ∉ blocks i, e = s(u,v) := by
  classical
  constructor
  · intro he
    obtain ⟨he',u,huE,hu⟩ := Finset.mem_filter.mp he
    obtain ⟨heG,heNot⟩ := Finset.mem_sdiff.mp he'
    obtain ⟨v,rfl⟩ := huE
    have hv : v ∉ blocks i := by
      intro h
      apply heNot
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr
        ⟨heG,fun w hw => (Sym2.mem_iff.mp hw).elim (fun h' => h'.symm ▸ hu) (fun h' => h'.symm ▸ h)⟩⟩
    exact ⟨heG,u,hu,v,hv,rfl⟩
  · rintro ⟨heG,u,hu,v,hv,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG,?_⟩,u,Sym2.mem_mk_left u v,hu⟩
    intro hHidden
    obtain ⟨j,hj,hInside⟩ := Finset.mem_biUnion.mp hHidden
    have hEnds := (Finset.mem_filter.mp hInside).2
    have huJ := hEnds u (Sym2.mem_mk_left u v)
    have hvJ := hEnds v (Sym2.mem_mk_right u v)
    have hij : i = j := by
      by_contra hNe
      exact Finset.disjoint_left.mp (hDisj hi hj hNe) hu huJ
    exact hv (hij.symm ▸ hvJ)

theorem mapped_comap_edges_eq_block_inside {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin k ↪ Fin n) :
    ((G.comap f).edgeFinset.map f.sym2Map) =
      blockInsideEdges G ((Finset.univ : Finset (Fin k)).map f) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    induction p using Sym2.inductionOn with
    | _ a b =>
      have hAdj : G.Adj (f a) (f b) := (G.comap f).mem_edgeFinset.mp hp
      change s(f a,f b) ∈ blockInsideEdges G (Finset.univ.map f)
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hAdj,fun v hv => ?_⟩
      obtain rfl | rfl := Sym2.mem_iff.mp hv
      · exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
  · intro he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hG,hAll⟩ := Finset.mem_filter.mp he
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (hAll u (Sym2.mem_mk_left u v))
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (hAll v (Sym2.mem_mk_right (f a) v))
      have hAdj : (G.comap f).Adj a b := G.mem_edgeFinset.mp hG
      exact Finset.mem_map.mpr ⟨s(a,b),(G.comap f).mem_edgeFinset.mpr hAdj,rfl⟩

theorem boundary_slot_card_eq_degree_sub_comap {n k : ℕ} {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset I)
    (blocks : I → Finset (Fin n))
    (hDisj : Set.PairwiseDisjoint (↑U : Set I) blocks) {i : I} (hi : i ∈ U)
    (f : Fin k ↪ Fin n) (hBlock : blocks i = (Finset.univ : Finset (Fin k)).map f)
    (a : Fin k) :
    ((blockOutsideEdges G U blocks i).filter (fun e => f a ∈ e)).card =
      G.degree (f a) - (G.comap f).degree a := by
  classical
  let u := f a
  let send : Fin n ↪ Sym2 (Fin n) := ⟨fun w => s(u,w),fun _ _ h => Sym2.congr_right.mp h⟩
  have hu : u ∈ blocks i := hBlock.symm ▸ Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hOuter : (blockOutsideEdges G U blocks i).filter (fun e => u ∈ e) =
      (G.neighborFinset u \ blocks i).map send := by
    ext e
    constructor
    · intro he
      obtain ⟨heOut,huE⟩ := Finset.mem_filter.mp he
      obtain ⟨heG,w,hw,z,hz,rfl⟩ := (block_outside_edges_iff_crossing G U blocks hDisj hi e).mp heOut
      have huw : u = w := (Sym2.mem_iff.mp huE).resolve_right (fun h => hz (h ▸ hu))
      subst w
      exact Finset.mem_map.mpr ⟨z,Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset u z).mpr (G.mem_edgeFinset.mp heG),hz⟩,rfl⟩
    · intro he
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨hwG,hwOut⟩ := Finset.mem_sdiff.mp hw
      have huAdj := (G.mem_neighborFinset u w).mp hwG
      exact Finset.mem_filter.mpr ⟨(block_outside_edges_iff_crossing G U blocks hDisj hi _).mpr
        ⟨G.mem_edgeFinset.mpr huAdj,u,hu,w,hwOut,rfl⟩,Sym2.mem_mk_left u w⟩
  have hInner : (G.neighborFinset u ∩ blocks i) = ((G.comap f).neighborFinset a).map f := by
    ext v
    constructor
    · intro hv
      obtain ⟨hNeighbor,hB⟩ := Finset.mem_inter.mp hv
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (hBlock ▸ hB)
      have hAdj : (G.comap f).Adj a b := (G.mem_neighborFinset u (f b)).mp hNeighbor
      exact Finset.mem_map.mpr ⟨b,((G.comap f).mem_neighborFinset a b).mpr hAdj,rfl⟩
    · intro hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
      have hAdj : G.Adj u (f b) := ((G.comap f).mem_neighborFinset a b).mp hb
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u (f b)).mpr hAdj,
        hBlock.symm ▸ Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
  have hCard := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (blocks i)
  rw [hInner,Finset.card_map,card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hCard
  change ((blockOutsideEdges G U blocks i).filter (fun e => u ∈ e)).card =
    G.degree u - (G.comap f).degree a
  rw [hOuter,Finset.card_map]
  omega

#print axioms block_outside_edges_iff_crossing
#print axioms mapped_comap_edges_eq_block_inside
#print axioms boundary_slot_card_eq_degree_sub_comap

end WeissExecutableCount
