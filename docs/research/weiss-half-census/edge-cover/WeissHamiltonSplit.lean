import WeissBalancedBlockEdges
import WeissHamiltonShortChord
import WeissPathExactEdges

namespace WeissExecutableCount

open SimpleGraph

theorem take_drop_toFinset_disjoint {V : Type*} [DecidableEq V] {l : List V} (hNd : l.Nodup) (k : ℕ) :
    Disjoint (l.take k).toFinset (l.drop k).toFinset := by
  have h := List.nodup_append.mp (show ((l.take k) ++ (l.drop k)).Nodup by
    rw [List.take_append_drop]; exact hNd)
  exact Finset.disjoint_left.mpr (fun v ha hb => h.2.2 v
    (List.mem_toFinset.mp ha) v (List.mem_toFinset.mp hb) rfl)

theorem take_drop_toFinset_union {V : Type*} [DecidableEq V] (l : List V) (k : ℕ) :
    (l.take k).toFinset ∪ (l.drop k).toFinset = l.toFinset := by
  rw [← List.toFinset_append,List.take_append_drop]

theorem quartic_hamilton_split_has_two_chords (G : SimpleGraph (Fin 12))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) (l : List (Fin 12))
    (hLength : l.length = 12) (hNd : l.Nodup) (hAll : l.toFinset = Finset.univ)
    (hCycle : followsCycle G l) :
    ∃ s, hasForwardChord G ((l.rotate s).take 6) ∧ hasForwardChord G ((l.rotate s).drop 6) := by
  classical
  obtain ⟨s,hFirst⟩ := quartic_hamilton_cycle_has_short_chord G hReg l hLength hAll
  let a := (l.rotate s).take 6
  let b := (l.rotate s).drop 6
  have hA : a.length = 6 := by simp [a,hLength]
  have hB : b.length = 6 := by simp [b,hLength]
  have hNdR : (l.rotate s).Nodup := List.nodup_rotate.mpr hNd
  have hNdA : a.Nodup := hNdR.take
  have hNdB : b.Nodup := hNdR.drop
  have hCov : a.toFinset ∪ b.toFinset = Finset.univ := by
    rw [take_drop_toFinset_union]
    ext v
    simpa only [← hAll,List.mem_toFinset] using (List.rotate_perm l s).mem_iff (a := v)
  have hDisj := take_drop_toFinset_disjoint hNdR 6
  have hCard : a.toFinset.card = b.toFinset.card := by
    rw [List.toFinset_card_of_nodup hNdA,List.toFinset_card_of_nodup hNdB,hA,hB]
  have hEdge := regular_balanced_partition_internal_edge_count G 4 hReg a.toFinset b.toFinset
    hCov hDisj hCard
  rw [← list_comap_edge_count_eq_induce G a hNdA,← list_comap_edge_count_eq_induce G b hNdB] at hEdge
  have hPath := followsPath_of_followsCycle (followsCycle_rotate hCycle s)
  have hMore := path_extra_edge_of_chord G a hNdA (followsPath_take hPath 6) hFirst
  have hMoreB : b.length-1 < (G.comap (listVertexEmbedding b hNdB)).edgeFinset.card := by
    omega
  exact ⟨s,hFirst,path_has_chord_of_extra_edge G b hNdB hMoreB⟩

#print axioms quartic_hamilton_split_has_two_chords

end WeissExecutableCount
