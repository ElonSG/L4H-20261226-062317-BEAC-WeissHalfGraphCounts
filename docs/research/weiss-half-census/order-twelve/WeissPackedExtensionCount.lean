import WeissExtensionBatchCheck
import WeissPackedInverse

open scoped Sym2

namespace WeissExecutableCount

theorem packed_extension_connected_count {n base neighbors width count : ℕ}
    (weights : PagedCounts) (inverse : Array (Array ℤ))
    (hNeighbors : neighbors < 2^n)
    (hWeights : checkWeightPages n base weights = true)
    (hInverse : checkPackedInverse n width weights inverse = true)
    (hCount : neighborhoodTransform n
      (fun t => (pageRead weights t : ℤ) * readInverse inverse ((2^n-1) ^^^ t)) neighbors = (count : ℤ)) :
    connectedCount (extendEdges (maskEdges n base) (asVertices n neighbors)) = count := by
  have hConn := extensionRows_get n base weights inverse (checkWeightPages_sound _ _ _ hWeights)
    (checkPackedInverse_sound _ _ _ _ hInverse) neighbors hNeighbors
  rw [extensionRows,neighborhoodRows_get _ _ _ hNeighbors,hCount] at hConn
  exact_mod_cast hConn.symm

#print axioms packed_extension_connected_count

end WeissExecutableCount
