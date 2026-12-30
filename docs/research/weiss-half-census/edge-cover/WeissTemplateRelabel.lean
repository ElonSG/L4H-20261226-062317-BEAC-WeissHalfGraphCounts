import WeissQuarticBlockTransport

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private theorem map_powerset_eq {A B : Type*} (S : Finset A) (f : A ↪ B) :
    (S.map f).powerset = S.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  ext X
  rw [Finset.mem_powerset,Finset.subset_map_iff]
  simp only [Finset.mem_map,Finset.mem_powerset]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y,hY,rfl⟩
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y,hY,rfl⟩

private theorem eq_univ_map_of_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) :
    (Finset.univ : Finset A).map e.toEmbedding = (Finset.univ : Finset B) := by
  ext v
  simp only [Finset.mem_map,Finset.mem_univ,true_and,iff_true]
  exact e.surjective v

private theorem degree_relabel_edges {n : ℕ} (p : Equiv.Perm (Fin n))
    (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    (graph (E.map p.toEmbedding.sym2Map)).degree (p v) = (graph E).degree v := by
  let f := p.toEmbedding
  let R := graph (E.map f.sym2Map)
  have hNeighbors : R.neighborFinset (p v) = ((graph E).neighborFinset v).map f := by
    ext w
    obtain ⟨u,rfl⟩ := p.surjective w
    change f u ∈ R.neighborFinset (p v) ↔ f u ∈ ((graph E).neighborFinset v).map f
    rw [R.mem_neighborFinset,Finset.mem_map' f,(graph E).mem_neighborFinset]
    change (s(f v,f u) ∈ E.map f.sym2Map ∧ f v ≠ f u) ↔ (s(v,u) ∈ E ∧ v ≠ u)
    rw [show s(f v,f u) = f.sym2Map s(v,u) from rfl,Finset.mem_map',f.injective.ne_iff]
  change R.degree (p v) = (graph E).degree v
  rw [← R.card_neighborFinset_eq_degree,hNeighbors,Finset.card_map,
    (graph E).card_neighborFinset_eq_degree]

theorem degree_four_template_energy_relabel {n : ℕ} (p : Equiv.Perm (Fin n))
    (E : Finset (Sym2 (Fin n))) :
    degreeFourTemplateEnergy (E.map p.toEmbedding.sym2Map) = degreeFourTemplateEnergy E := by
  classical
  let f := p.toEmbedding
  let V : Finset (Fin n) := Finset.univ
  have hFull : V.map f = V := eq_univ_map_of_equiv p
  have hSets : V.powerset = V.powerset.map (Finset.mapEmbedding f).toEmbedding := by
    exact (congrArg Finset.powerset hFull).symm.trans (map_powerset_eq V f)
  unfold degreeFourTemplateEnergy
  conv_lhs =>
    rw [hSets]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro H _
  have hMark (T : Finset (Sym2 (Fin n))) :
      markedCutsCovered (H.map f) (T.map f.sym2Map) ↔ markedCutsCovered H T := by
    have h := marked_block_cuts_map_iff f H T
    rw [hFull] at h
    exact h
  have hCount :
      (((E.map f.sym2Map).powerset.filter (markedCutsCovered (H.map f))).card) =
        (E.powerset.filter (markedCutsCovered H)).card := by
    rw [map_powerset_eq,Finset.filter_map,Finset.card_map]
    congr 1
    exact Finset.filter_congr fun T _ => hMark T
  change (∏ v ∈ H.map f, (2^(4-(graph (E.map f.sym2Map)).degree v)-1)) *
      ((E.map f.sym2Map).powerset.filter (markedCutsCovered (H.map f))).card^2 = _
  rw [hCount,Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl (fun v _ => by
    have hDegree : (graph (E.map f.sym2Map)).degree (f v) = (graph E).degree v :=
      degree_relabel_edges p E v
    rw [hDegree])

#print axioms degree_four_template_energy_relabel

end WeissExecutableCount
