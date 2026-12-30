import WeissEightClassification

namespace WeissExecutableCount

structure SignedBoundary where
  mask : ℕ
  side : PackedSide
  bound : match side with
    | .below => lessThanHalf (maskEdges 8 mask)
    | .above => moreThanHalf (maskEdges 8 mask)

def signBoundary (b : CountedBoundary) (s : PackedSide)
    (h : strictAt b s = true) : SignedBoundary :=
  ⟨b.mask, s, match s with
    | .below => strictBelow b h
    | .above => strictAbove b h⟩

inductive SignedClass
  | witness (images : ℕ)
  | excluded (boundary : SignedBoundary) (images : ℕ)

def checkSigned (candidate : ℕ) : SignedClass → Bool
  | .witness images => compareMasks 8 candidate source8 images none
  | .excluded b images => compareMasks 8 candidate b.mask images (some b.side)

theorem checkSigned_sound {candidate : ℕ} (row : SignedClass)
    (h : checkSigned candidate row = true) (hHalf : weissHalf (graph (maskEdges 8 candidate))) :
    weissIsomorphic (graph (maskEdges 8 candidate)) (graph (maskEdges 8 source8)) := by
  cases row with
  | witness images => exact compareMasks_iso h
  | excluded b images =>
    obtain ⟨p,hComp⟩ := compareMasks_sound h
    have hG := (WeissIsomorphism.weiss_half_isomorphism_invariant (graph_relabelEdges p _)).mp hHalf
    have hEdges := relabeled_loopless candidate p
    obtain ⟨mask,side,hb⟩ := b
    cases side with
    | below =>
      exact (lessThanHalf_not_half (lessThanHalf_anti (inclusionBelow p hComp) hb)
        (fun e he => edges_iff.mp (hEdges he)) hG).elim
    | above =>
      exact (moreThanHalf_not_half (moreThanHalf_mono (inclusionAbove p hComp) hb)
        (fun e he => edges_iff.mp (hEdges he)) hG).elim

def checkSignedPage (targets : Array ℕ) (rows : List SignedClass) : Bool :=
  targets.size == rows.length &&
    (targets.toList.zip rows).all fun (candidate,row) => checkSigned candidate row

theorem checkSignedPage_sound {targets : Array ℕ} (rows : List SignedClass)
    (h : checkSignedPage targets rows = true) {candidate : ℕ}
    (hMem : candidate ∈ targets.toList) (hHalf : weissHalf (graph (maskEdges 8 candidate))) :
    weissIsomorphic (graph (maskEdges 8 candidate)) (graph (maskEdges 8 source8)) := by
  simp only [checkSignedPage, Bool.and_eq_true, beq_iff_eq] at h
  have hz : (targets.toList.zip rows).map Prod.fst = targets.toList :=
    List.map_fst_zip (by simpa using h.1.le)
  rw [← hz] at hMem
  obtain ⟨⟨m,row⟩,hm,he⟩ := List.mem_map.mp hMem
  change m = candidate at he
  subst m
  exact checkSigned_sound row (List.all_eq_true.mp h.2 _ hm) hHalf

theorem classify_signed {targets : PackedTargets}
    (hCover : coverGraphs (packedRepresentatives 8 targets))
    (hCheck : ∀ page ∈ targets.toList, ∃ rows, checkSignedPage page rows = true)
    (hExample : weissHalf (graph (maskEdges 8 source8))) : weissClasses 8 1 := by
  refine ⟨fun _ => graph (maskEdges 8 source8),fun _ => hExample,
    fun i j _ => Subsingleton.elim i j,fun G hG => ?_⟩
  obtain ⟨E,he,hIso⟩ := hCover G
  obtain ⟨page,hP,hE⟩ := List.mem_flatMap.mp he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hE
  obtain ⟨rows,hRows⟩ := hCheck page hP
  have hG' := (WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp hG
  exact ⟨0,weissIso_trans hIso (checkSignedPage_sound rows hRows hm hG')⟩

#print axioms classify_signed

end WeissExecutableCount
