import WeissExtensionBatchCheck
import WeissPackedInverse

open scoped Sym2

namespace WeissExecutableCount

theorem packedTenCount (mask base neighbors width : ℕ) (weights : PagedCounts) (inverse : Array (Array ℤ))
    (count : ℕ) (hNeighbors : neighbors < 512)
    (hAdj : ∀ u v : Fin 10, extensionMaskAdj (n := 9) base neighbors u v = maskAdj mask u v)
    (hWeights : checkWeightPages 9 base weights = true)
    (hInverse : checkPackedInverse 9 width weights inverse = true)
    (hCount : neighborhoodTransform 9 (fun t => (pageRead weights t : ℤ) * readInverse inverse (511 ^^^ t))
      neighbors = (count : ℤ)) :
    connectedCount (maskEdges 10 mask) = count := by
  have hConn := extensionRows_get 9 base weights inverse (checkWeightPages_sound _ _ _ hWeights)
    (checkPackedInverse_sound _ _ _ _ hInverse) neighbors hNeighbors
  have hGraph : graph (extendEdges (maskEdges 9 base) (asVertices 9 neighbors)) = graph (maskEdges 10 mask) := by
    ext u v
    exact (extensionMaskAdj_correct base neighbors u v).symm.trans
      ((iff_of_eq (congrArg (· = true) (hAdj u v))).trans (maskAdj_correct mask u v))
  have hMaskLoop : ∀ e ∈ maskEdges 10 mask, ¬ e.IsDiag :=
    fun e he => edges_iff.mp (maskEdges_loopless mask he)
  have hExtLoop : ∀ e ∈ extendEdges (maskEdges 9 base) (asVertices 9 neighbors), ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_union.mp he with hOld | hNew
    · obtain ⟨old,hOriginal,rfl⟩ := Finset.mem_map.mp hOld
      induction old using Sym2.inductionOn with
      | _ u v =>
        intro hDiag
        have hUV : u = v := Fin.castSucc_injective _ (Sym2.mk_isDiag_iff.mp hDiag)
        exact edges_iff.mp (maskEdges_loopless base hOriginal) (Sym2.mk_isDiag_iff.mpr hUV)
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hNew
      exact fun hDiag => Fin.castSucc_ne_last v (Sym2.mk_isDiag_iff.mp hDiag)
  have hE : extendEdges (maskEdges 9 base) (asVertices 9 neighbors) = maskEdges 10 mask := by
    apply Finset.coe_injective
    rw [← edgeSet_graph hExtLoop, ← edgeSet_graph hMaskLoop, hGraph]
  rw [hE, extensionRows, neighborhoodRows_get _ _ _ hNeighbors] at hConn
  change neighborhoodTransform 9 (fun t => (pageRead weights t : ℤ) * readInverse inverse (511 ^^^ t))
    neighbors = (connectedCount (maskEdges 10 mask) : ℤ) at hConn
  rw [hCount] at hConn
  exact_mod_cast hConn.symm

end WeissExecutableCount
