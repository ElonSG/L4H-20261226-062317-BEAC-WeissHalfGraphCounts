import WeissExecutableCount
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

theorem quartic_edge_equiv_endpoint_slots {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ f : G.edgeFinset ≃ (Fin n × Fin 2), ∀ e : G.edgeFinset, (f e).1 ∈ (e : Sym2 (Fin n)) := by
  classical
  let endpoints (e : G.edgeFinset) : Finset (Fin n) := {e.1.out.1,e.1.out.2}
  let slots (e : G.edgeFinset) := (endpoints e).product (Finset.univ : Finset (Fin 2))
  let r (e : G.edgeFinset) (v : Fin n) : Prop := v ∈ (e : Sym2 (Fin n))
  have hEndpoint (e : G.edgeFinset) (v : Fin n) : v ∈ endpoints e ↔ r e v := by
    unfold endpoints r
    conv_rhs => rw [← Sym2.mk_fst_out_snd_out e.1]
    simp
  have hEndpointCard (e : G.edgeFinset) : (endpoints e).card = 2 := by
    have hAdj : G.Adj e.1.out.1 e.1.out.2 := by
      have hMem : s(e.1.out.1,e.1.out.2) ∈ G.edgeFinset := by
        rw [Sym2.mk_fst_out_snd_out]
        exact e.property
      exact G.mem_edgeFinset.mp hMem
    exact Finset.card_pair (G.ne_of_adj hAdj)
  have hHall (F : Finset G.edgeFinset) : F.card ≤ (F.biUnion slots).card := by
    let B := F.biUnion endpoints
    have hUnion : F.biUnion slots = B.product (Finset.univ : Finset (Fin 2)) := by
      ext w
      simp [B,slots,Finset.mem_biUnion]
    have hLow (e : G.edgeFinset) (he : e ∈ F) :
        (2 : ℕ) ≤ (B.bipartiteAbove r e).card := by
      rw [← hEndpointCard e]
      apply Finset.card_le_card
      intro v hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e,he,hv⟩,(hEndpoint e v).mp hv⟩
    have hHigh (v : Fin n) (_ : v ∈ B) : (F.bipartiteBelow r v).card ≤ (4 : ℕ) := by
      have hSub : ((F.bipartiteBelow r v).image Subtype.val) ⊆ G.incidenceFinset v := by
        intro e he
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
        rw [G.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨x.property,(Finset.mem_filter.mp hx).2⟩
      calc
        _ = ((F.bipartiteBelow r v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (G.incidenceFinset v).card := Finset.card_le_card hSub
        _ = _ := by rw [G.card_incidenceFinset_eq_degree,hReg]
    have hCount := Finset.card_nsmul_le_card_nsmul r (s := F) (t := B) hLow hHigh
    rw [Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at hCount
    rw [hUnion]
    change F.card ≤ (B ×ˢ (Finset.univ : Finset (Fin 2))).card
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨f,hf,hChoose⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective slots).mp hHall
  have hEdges : 2*G.edgeFinset.card = 4*n := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hReg,Nat.mul_comm]
  have hCard : Fintype.card G.edgeFinset = Fintype.card (Fin n × Fin 2) := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  let iso : G.edgeFinset ≃ (Fin n × Fin 2) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hCard⟩)
  refine ⟨iso,fun e => ?_⟩
  have h := (Finset.mem_product.mp (hChoose e)).1
  exact (hEndpoint e (f e).1).mp h

#print axioms quartic_edge_equiv_endpoint_slots

end WeissExecutableCount
