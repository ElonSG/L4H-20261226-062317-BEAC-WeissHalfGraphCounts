import WeissMatchingSelection
import Mathlib.Combinatorics.SimpleGraph.Tutte

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

theorem matching_pairs_of_subgraph {n : ℕ} (G : SimpleGraph (Fin n)) (H : G.Subgraph)
    (hMatch : H.IsMatching) :
    ∃ M : Finset (Fin n × Fin n), 2*M.card = H.verts.ncard ∧
      (∀ p ∈ M, G.Adj p.1 p.2) ∧
      Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
        (fun p => ({p.1,p.2} : Finset (Fin n))) := by
  classical
  let orient : Sym2 (Fin n) ↪ Fin n × Fin n :=
    ⟨Quot.out, fun e f h => by
      calc
        e = s(e.out.1,e.out.2) := (Sym2.mk_fst_out_snd_out e).symm
        _ = s(f.out.1,f.out.2) := congrArg (fun p : Fin n × Fin n => s(p.1,p.2)) h
        _ = f := Sym2.mk_fst_out_snd_out f⟩
  let E := H.spanningCoe.edgeFinset
  let M := E.map orient
  have hEdge (e : Sym2 (Fin n)) : s((orient e).1,(orient e).2) = e :=
    Sym2.mk_fst_out_snd_out e
  have hE {e : Sym2 (Fin n)} : e ∈ E ↔ e ∈ H.edgeSet := by
    simpa only [E,SimpleGraph.coe_edgeFinset,Subgraph.edgeSet_spanningCoe] using
      (show e ∈ E ↔ e ∈ (↑E : Set (Sym2 (Fin n))) from Iff.rfl)
  have hAdj (p : Fin n × Fin n) (hp : p ∈ M) : H.Adj p.1 p.2 := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hp
    apply Subgraph.mem_edgeSet.mp
    rw [hEdge]
    exact hE.mp he
  have hDisj : Set.PairwiseDisjoint (↑M : Set (Fin n × Fin n))
      (fun p => ({p.1,p.2} : Finset (Fin n))) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro v hvp hvq
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hq
    have hve : v ∈ e := by
      rw [← hEdge e]
      simpa only [Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using hvp
    have hvf : v ∈ f := by
      rw [← hEdge f]
      simpa only [Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using hvq
    obtain ⟨a,ha⟩ := hve
    obtain ⟨b,hb⟩ := hvf
    have hA : H.Adj v a := Subgraph.mem_edgeSet.mp (by rw [← ha]; exact hE.mp he)
    have hB : H.Adj v b := Subgraph.mem_edgeSet.mp (by rw [← hb]; exact hE.mp hf)
    have hef : e = f := by rw [ha,hb,hMatch.eq_of_adj_left hA hB]
    exact hpq (congrArg orient hef)
  have hUsed : M.biUnion (fun p => ({p.1,p.2} : Finset (Fin n))) = H.verts.toFinset := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,hp,hvp⟩ := Finset.mem_biUnion.mp hv
      have h := hAdj p hp
      obtain rfl | rfl := (show v = p.1 ∨ v = p.2 by simpa using hvp)
      · exact Set.mem_toFinset.mpr h.fst_mem
      · exact Set.mem_toFinset.mpr h.snd_mem
    · intro hv
      obtain ⟨w,hw,_⟩ := hMatch (Set.mem_toFinset.mp hv)
      let e := s(v,w)
      have he : e ∈ E := hE.mpr (Subgraph.mem_edgeSet.mpr hw)
      refine Finset.mem_biUnion.mpr ⟨orient e,Finset.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
      have hv' : v ∈ s((orient e).1,(orient e).2) := by rw [hEdge]; simp [e]
      simpa only [Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using hv'
  refine ⟨M,?_,fun p hp => H.adj_sub (hAdj p hp),hDisj⟩
  rw [Set.ncard_eq_toFinset_card',← hUsed,Finset.card_biUnion hDisj]
  calc
    _ = ∑ _ ∈ M, (2 : ℕ) := by simp [Nat.mul_comm]
    _ = _ := Finset.sum_congr rfl (fun p hp => by simp [G.ne_of_adj (H.adj_sub (hAdj p hp))])

#print axioms matching_pairs_of_subgraph

end WeissExecutableCount
