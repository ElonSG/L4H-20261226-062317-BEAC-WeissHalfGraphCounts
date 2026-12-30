import WeissBitCoverage

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private theorem extend_pointed {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : weissIsomorphic G H) (neighbors : Fin n → Prop) :
    ∃ neighbors' : Fin n → Prop, ∃ f : Fin (n+1) ≃ Fin (n+1),
      f (Fin.last n) = Fin.last n ∧
        ∀ u v, (WeissVertexExtension.extend G neighbors).Adj u v ↔
          (WeissVertexExtension.extend H neighbors').Adj (f u) (f v) := by
  obtain ⟨e, he⟩ := h
  let f : Fin (n+1) ≃ Fin (n+1) :=
    (finSuccEquivLast (n := n)).trans ((Equiv.optionCongr e).trans (finSuccEquivLast (n := n)).symm)
  let neighbors' := fun i => neighbors (e.symm i)
  have hLast : f (Fin.last n) = Fin.last n := by simp [f]
  have hCast (i : Fin n) : f i.castSucc = (e i).castSucc := by simp [f]
  refine ⟨neighbors', f, hLast, ?_⟩
  intro u v
  rcases Fin.eq_castSucc_or_eq_last u with (⟨u, rfl⟩ | rfl) <;>
    rcases Fin.eq_castSucc_or_eq_last v with (⟨v, rfl⟩ | rfl)
  · simp [WeissVertexExtension.extend, WeissVertexExtension.adj, hCast, Fin.castSucc_ne_last, he]
  · simp [WeissVertexExtension.extend, WeissVertexExtension.adj, hCast, hLast,
      Fin.castSucc_ne_last, neighbors']
  · simp [WeissVertexExtension.extend, WeissVertexExtension.adj, hCast, hLast,
      Fin.castSucc_ne_last, neighbors']
  · simp [hLast]

theorem cover_half_by_pivot {n k : ℕ} (old : EdgeSets n)
    (representative : Fin k → SimpleGraph (Fin (n+1)))
    (pivot : SimpleGraph (Fin (n+1)) → Fin (n+1) → Prop)
    (hOld : coverGraphs old)
    (hPivot : ∀ G, weissHalf G → ∃ p, pivot G p)
    (hInvariant : ∀ {G H} (iso : G ≃g H) (p : Fin (n+1)), pivot G p → pivot H (iso p))
    (hExtensions : ∀ E ∈ old, ∀ N : Finset (Fin n),
      pivot (graph (extendEdges E N)) (Fin.last n) →
      weissHalf (graph (extendEdges E N)) →
      ∃ i, weissIsomorphic (graph (extendEdges E N)) (representative i)) :
    ∀ G, weissHalf G → ∃ i, weissIsomorphic G (representative i) := by
  classical
  intro G hG
  obtain ⟨p,hP⟩ := hPivot G hG
  let swap : Equiv.Perm (Fin (n+1)) := Equiv.swap p (Fin.last n)
  let H := G.comap swap.symm
  let iso : G ≃g H := SimpleGraph.Iso.comap swap.symm G |>.symm
  have hSwap : weissIsomorphic G H :=
    ⟨iso.toEquiv, fun u v => (iso.map_rel_iff (a := u) (b := v)).symm⟩
  have hH : weissHalf H := (WeissIsomorphism.weiss_half_isomorphism_invariant hSwap).mp hG
  have hP' : pivot H (Fin.last n) := by
    have hp := hInvariant iso p hP
    have hIso : iso p = Fin.last n := Equiv.swap_apply_left _ _
    exact hIso ▸ hp
  obtain ⟨E, hE, hBase⟩ := hOld (H.comap Fin.castSucc)
  obtain ⟨neighbors, f, hLast, hExtension⟩ :=
    extend_pointed hBase (fun i => H.Adj i.castSucc (Fin.last n))
  rw [WeissVertexExtension.extend_restriction] at hExtension
  let N : Finset (Fin n) := Finset.univ.filter neighbors
  have hN : (· ∈ N) = neighbors := by funext i; simp [N]
  rw [← hN, ← extendEdges_eq] at hExtension
  let lifted : H ≃g graph (extendEdges E N) :=
    ⟨f, fun {u v} => (hExtension u v).symm⟩
  have hPivotLifted : pivot (graph (extendEdges E N)) (Fin.last n) :=
    hLast ▸ hInvariant lifted (Fin.last n) hP'
  have hHalfLifted := (WeissIsomorphism.weiss_half_isomorphism_invariant ⟨f,hExtension⟩).mp hH
  obtain ⟨i,hI⟩ := hExtensions E hE N hPivotLifted hHalfLifted
  exact ⟨i,weissIso_trans hSwap (weissIso_trans ⟨f,hExtension⟩ hI)⟩

noncomputable def graphDegree {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : ℕ := by
  classical
  exact G.degree p

private theorem graphDegree_iso {n : ℕ} {G H : SimpleGraph (Fin n)}
    (iso : G ≃g H) (p : Fin n) : graphDegree H (iso p) = graphDegree G p := by
  classical
  exact iso.degree_eq p

noncomputable def neighborhoodDegreeWeight {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : ℕ := by
  classical
  exact ∑ u : Fin n, if G.Adj p u then 16 ^ graphDegree G u else 0

private theorem neighborhoodDegreeWeight_iso {n : ℕ} {G H : SimpleGraph (Fin n)}
    (iso : G ≃g H) (p : Fin n) :
    neighborhoodDegreeWeight H (iso p) = neighborhoodDegreeWeight G p := by
  classical
  unfold neighborhoodDegreeWeight
  symm
  refine Fintype.sum_equiv iso.toEquiv _ _ (fun u => ?_)
  change (if G.Adj p u then 16 ^ graphDegree G u else 0) =
    (if H.Adj (iso p) (iso u) then 16 ^ graphDegree H (iso u) else 0)
  simp only [graphDegree_iso, iso.map_rel_iff]

def degreePivot {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : Prop :=
  (∀ u, graphDegree G p ≤ graphDegree G u) ∧
  ∀ u, graphDegree G u = graphDegree G p →
    neighborhoodDegreeWeight G u ≤ neighborhoodDegreeWeight G p

theorem exists_degreePivot {n : ℕ} (G : SimpleGraph (Fin (n+1))) : ∃ p, degreePivot G p := by
  classical
  obtain ⟨p,hP⟩ := G.exists_minimal_degree_vertex
  have hDegree (u : Fin (n+1)) : graphDegree G p ≤ graphDegree G u := by
    change G.degree p ≤ G.degree u
    rw [← hP]
    exact G.minDegree_le_degree u
  let vertices := Finset.univ.filter (fun u => graphDegree G u = graphDegree G p)
  have hNonempty : vertices.Nonempty := ⟨p,by simp [vertices]⟩
  obtain ⟨best,hBest,hMax⟩ := vertices.exists_max_image (neighborhoodDegreeWeight G) hNonempty
  have hBestDegree := (Finset.mem_filter.mp hBest).2
  refine ⟨best, fun u => hBestDegree.symm ▸ hDegree u, fun u hU => hMax u ?_⟩
  simp [vertices,hU,hBestDegree]

theorem degreePivot_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (iso : G ≃g H) (p : Fin n)
    (hP : degreePivot G p) : degreePivot H (iso p) := by
  constructor
  · intro u
    obtain ⟨v,rfl⟩ := iso.surjective u
    simpa only [graphDegree_iso] using hP.1 v
  · intro u
    obtain ⟨v,rfl⟩ := iso.surjective u
    simp only [graphDegree_iso, neighborhoodDegreeWeight_iso]
    exact hP.2 v

#print axioms cover_half_by_pivot
#print axioms exists_degreePivot
#print axioms degreePivot_iso

end WeissExecutableCount
