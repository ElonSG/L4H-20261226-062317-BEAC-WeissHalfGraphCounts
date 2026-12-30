import WeissQuarticTwelvePlan
import WeissTemplateAntitone
import WeissSixCycleEnergy

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private theorem bare_short_path_energy {k : ℕ} (hMin : 2 ≤ k) (hMax : k ≤ 4) :
    degreeFourTemplateEnergy (templatePathEdges k) = quarticBlockCost (k,false) := by
  have h := degree_four_path_energy_table
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
  interval_cases k <;> simp [quarticBlockCost,h]

private theorem bare_short_cycle_energy {k : ℕ} (hMin : 3 ≤ k) (hMax : k ≤ 6) :
    degreeFourTemplateEnergy (templateCycleEdges k) = quarticTwelveCycleCost k := by
  have h := degree_four_cycle_energy_table
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
  interval_cases k <;> simp [quarticTwelveCycleCost,h,degree_four_cycle_energy_six]

theorem quartic_twelve_block_energy_bound_of_chord_bounds
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (hChordBound : ∀ {k : ℕ} (a b : Fin k), a.val+1 < b.val →
      (k = 5 → degreeFourTemplateEnergy (insert s(a,b) (templatePathEdges k)) ≤ 577016) ∧
      (k = 6 → degreeFourTemplateEnergy (insert s(a,b) (templatePathEdges k)) ≤ 8216258))
    (l : List (Fin 12)) (hNd : l.Nodup) (W : ℕ) (hBlock : QuarticTwelveBlock G l W) :
    degreeFourTemplateEnergy (G.comap (listVertexEmbedding l hNd)).edgeFinset ≤ W := by
  classical
  let f := listVertexEmbedding l hNd
  let H := G.comap f
  have hGraph : graph H.edgeFinset = H := by
    rw [graph,SimpleGraph.coe_edgeFinset,SimpleGraph.fromEdgeSet_edgeSet]
  have hD (v : Fin l.length) : (graph H.edgeFinset).degree v ≤ 4 := by
    have hDegree : (graph H.edgeFinset).degree v = H.degree v := by
      simp only [← SimpleGraph.ncard_neighborSet,hGraph]
    rw [hDegree,← hReg (f v),← G.card_neighborFinset_eq_degree,← H.card_neighborFinset_eq_degree]
    have hSub : (H.neighborFinset v).map f ⊆ G.neighborFinset (f v) := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hu)
    simpa only [Finset.card_map] using Finset.card_le_card hSub
  have hEdges : H.edgeFinset ⊆ edges :=
    fun _ he => edges_iff.mpr (H.not_isDiag_of_mem_edgeFinset he)
  have hCompare (E : Finset (Sym2 (Fin l.length))) (hSub : E ⊆ H.edgeFinset) :
      degreeFourTemplateEnergy H.edgeFinset ≤ degreeFourTemplateEnergy E :=
    template_energy_antitone _ E hD hEdges hSub
  have hWithChord (hPath : followsPath G l) (hChord : hasForwardChord G l) :
      ∃ (a b : Fin l.length), a.val+1 < b.val ∧
        (insert s(a,b) (templatePathEdges l.length)) ⊆ H.edgeFinset := by
    obtain ⟨a,b,hb,hab,hAdj⟩ := hChord
    exact ⟨⟨a,by omega⟩,⟨b,hb⟩,hab,Finset.insert_subset_iff.mpr
      ⟨H.mem_edgeFinset.mpr hAdj,templatePathEdges_subset_of_list G l hNd hPath⟩⟩
  cases hBlock with
  | cycle hMin hMax hCycle =>
    exact (hCompare _ (templateCycleEdges_subset_of_list G l hNd (by omega) hCycle)).trans_eq
      (bare_short_cycle_energy hMin hMax)
  | path hMin hMax hPath =>
    exact (hCompare _ (templatePathEdges_subset_of_list G l hNd hPath)).trans_eq
      (bare_short_path_energy hMin hMax)
  | chordFive hLen hPath hChord =>
    obtain ⟨a,b,hab,hSub⟩ := hWithChord hPath hChord
    exact (hCompare _ hSub).trans ((hChordBound a b hab).1 hLen)
  | chordSix hLen hPath hChord =>
    obtain ⟨a,b,hab,hSub⟩ := hWithChord hPath hChord
    exact (hCompare _ hSub).trans ((hChordBound a b hab).2 hLen)

#print axioms quartic_twelve_block_energy_bound_of_chord_bounds

end WeissExecutableCount
