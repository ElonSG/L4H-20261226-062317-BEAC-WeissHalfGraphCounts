import WeissExtensionBatchCheck
import WeissNineWitnesses
import WeissPivotCoverage
import WeissPackedInverse

open scoped Sym2

namespace WeissExecutableCount

private def witnessMask (which : Bool) : ℕ :=
  if which then 47033325960 else 63936380040

private def witnesses (which : Fin 2) : SimpleGraph (Fin 9) :=
  graph (maskEdges 9 (witnessMask (which.val == 1)))

private theorem edgeCountWeight (mask : ℕ) (weights : PagedCounts)
    (h : checkWeights 8 mask (flatCounts 8 weights) = true) :
    pageRead weights 255 = 2 ^ (maskEdges 8 mask).card := by
  have hWeight := checkWeights_correct 8 mask _ h (s := 255) (by decide)
  have hFlat : (flatCounts 8 weights)[255]?.getD 0 = pageRead weights 255 := by
    simp [flatCounts]
  have hFull : asVertices 8 255 = Finset.univ := by decide +kernel
  rw [hFlat, hFull, internal_univ] at hWeight
  exact hWeight

private theorem extensionLoopless (mask s : ℕ) :
    ∀ e ∈ extendEdges (maskEdges 8 mask) (asVertices 8 s), ¬ e.IsDiag := by
  intro edge hEdge
  rcases Finset.mem_union.mp hEdge with hOld | hNew
  · obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hOld
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro hDiag
      have hUV : u = v := Fin.castSucc_injective _ (Sym2.mk_isDiag_iff.mp hDiag)
      exact edges_iff.mp (maskEdges_loopless mask he) (Sym2.mk_isDiag_iff.mpr hUV)
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hNew
    exact fun hDiag => Fin.castSucc_ne_last v (Sym2.mk_isDiag_iff.mp hDiag)

private def neighborCount (s : ℕ) : ℕ :=
  (List.finRange 8).countP (fun v => s.testBit v.val)

private theorem neighborCount_eq (s : ℕ) : neighborCount s = (asVertices 8 s).card := by
  rw [neighborCount, List.countP_eq_length_filter]
  have hN := (List.nodup_finRange 8).filter (fun v => s.testBit v.val)
  rw [← List.toFinset_card_of_nodup hN]
  congr 1
  ext v
  simp [asVertices]

structure NineTie where
  neighbors : ℕ
  which : Bool
  images : ℕ

private def checkNineRows (mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (ties : List NineTie) : Bool :=
  (((List.range 256).zip (extensionRows 8 weights inverse)).all fun (s,c) =>
    if 2*c == (pageRead weights 255 : ℤ)*2^(neighborCount s) then
      ties.any fun row => row.neighbors == s &&
        checkBitIso (n := 8) mask s (witnessMask row.which) row.images
    else true)

def checkNineBatch (mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (ties : List NineTie) : Bool :=
  checkWeights 8 mask (flatCounts 8 weights) &&
    checkInverse 8 weights inverse && checkNineRows mask weights inverse ties

def checkNineBatchPacked (mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (ties : List NineTie) : Bool :=
  checkWeightPages 8 mask weights && checkPackedInverse 8 64 weights inverse &&
    checkNineRows mask weights inverse ties

theorem checkNineBatchPacked_sound (mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (ties : List NineTie) (h : checkNineBatchPacked mask weights inverse ties = true) :
    checkNineBatch mask weights inverse ties = true := by
  simp only [checkNineBatchPacked, Bool.and_eq_true] at h
  simp only [checkNineBatch, Bool.and_eq_true]
  exact ⟨⟨checkWeightPages_sound _ _ _ h.1.1, checkPackedInverse_sound _ _ _ _ h.1.2⟩, h.2⟩

theorem checkNineBatch_sound (mask : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (ties : List NineTie) (h : checkNineBatch mask weights inverse ties = true)
    (N : VertexSet 8) (hHalf : weissHalf (graph (extendEdges (maskEdges 8 mask) N))) :
    ∃ j, weissIsomorphic (graph (extendEdges (maskEdges 8 mask) N)) (witnesses j) := by
  simp only [checkNineBatch, checkNineRows, Bool.and_eq_true] at h
  obtain ⟨⟨hW,hI⟩,hRows⟩ := h
  let s := packVertices N
  have hN : asVertices 8 s = N := decode_pack N
  have hs : s < 256 := pack_lt N
  have hLen : (extensionRows 8 weights inverse).length = 256 := neighborhoodRows_length _ _
  have hZ : s ∈ List.range 256 := List.mem_range.mpr hs
  have hFst : ((List.range 256).zip (extensionRows 8 weights inverse)).map Prod.fst = List.range 256 :=
    List.map_fst_zip (by simp [hLen])
  rw [← hFst] at hZ
  obtain ⟨⟨t,c⟩,hRow,hT⟩ := List.mem_map.mp hZ
  change t = s at hT
  subst t
  have hCIndex : (extensionRows 8 weights inverse)[s]?.getD 0 = c := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hRow
    have hS : i = s := by
      simpa only [List.getElem_zip, List.getElem_range] using congrArg Prod.fst he
    subst i
    simpa only [List.getElem_zip, List.getElem?_eq_getElem (h := hLen ▸ hs), Option.getD_some] using
      congrArg Prod.snd he
  have hC : c = (connectedCount (extendEdges (maskEdges 8 mask) N) : ℤ) := by
    rw [← hCIndex, extensionRows_get _ _ _ _ hW hI _ hs, hN]
  have hHalf' := (half_iff _ (extensionLoopless mask s)).mpr (hN.symm ▸ hHalf)
  rw [half, decide_eq_true_eq, extendEdges_card, pow_add, hN] at hHalf'
  have hEq : 2*c == (pageRead weights 255 : ℤ)*2 ^ neighborCount s := by
    rw [beq_iff_eq, hC, edgeCountWeight mask weights hW, neighborCount_eq, hN]
    exact_mod_cast hHalf'
  have hChecked := List.all_eq_true.mp hRows (s,c) hRow
  simp only [hEq, ite_true, List.any_eq_true] at hChecked
  obtain ⟨row,_,hWitness⟩ := hChecked
  simp only [Bool.and_eq_true, beq_iff_eq] at hWitness
  have hIso := checkBitIso_sound _ _ _ _ hWitness.2
  have hh : asVertices 8 s = N := hN
  change weissIsomorphic (graph (extendEdges (maskEdges 8 mask) (asVertices 8 s)))
    (graph (maskEdges 9 (witnessMask row.which))) at hIso
  rw [hh] at hIso
  cases hCase : row.which
  · rw [hCase] at hIso
    exact ⟨0, hIso⟩
  · rw [hCase] at hIso
    exact ⟨1, hIso⟩

theorem nine_of_checked_batches {targets : PackedTargets}
    (hCover : coverGraphs (packedRepresentatives 8 targets))
    (hBatches : ∀ page ∈ targets.toList, ∀ mask ∈ page.toList,
      ∃ weights inverse ties, checkNineBatch mask weights inverse ties = true) :
    weissClasses 9 2 := by
  refine ⟨witnesses, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact nineAHalf
    · exact nineBHalf
  · intro i j hIso
    fin_cases i <;> fin_cases j
    · rfl
    · exact (not_isomorphic_nine_witnesses hIso).elim
    · obtain ⟨f,hf⟩ := hIso
      apply (not_isomorphic_nine_witnesses ⟨f.symm, fun u v => ?_⟩).elim
      simpa [witnesses, witnessMask] using (hf (f.symm u) (f.symm v)).symm
    · rfl
  · apply cover_half_by_pivot _ witnesses (fun _ _ => True) hCover
      (fun _ _ => ⟨0,trivial⟩) (fun _ _ _ => trivial)
    intro E hE N _ hHalf
    obtain ⟨page,hPage,hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨mask,hMask,rfl⟩ := List.mem_map.mp hE
    obtain ⟨weights,inverse,ties,h⟩ := hBatches page hPage mask hMask
    exact checkNineBatch_sound mask weights inverse ties h N hHalf

theorem nine_of_packed_batches {targets : PackedTargets}
    (hCover : coverGraphs (packedRepresentatives 8 targets))
    (hBatches : ∀ page ∈ targets.toList, ∀ mask ∈ page.toList,
      ∃ weights inverse ties, checkNineBatchPacked mask weights inverse ties = true) :
    weissClasses 9 2 := by
  apply nine_of_checked_batches hCover
  intro page hPage mask hMask
  obtain ⟨weights,inverse,ties,h⟩ := hBatches page hPage mask hMask
  exact ⟨weights,inverse,ties,checkNineBatchPacked_sound mask weights inverse ties h⟩

#print axioms nine_of_packed_batches

end WeissExecutableCount
