import WeissDensePage5_000
import WeissDensePage5_001
import WeissDensePage5_002
import WeissDensePage5_003

namespace WeissExecutableCount

theorem dense_cover_5 (m : ℕ) (hBound : m < 1024)
    (hM : (tinyEdgeMask 5 m).card = 6)
    (hd : ∀ v, (graph (tinyEdgeMask 5 m)).degree v ≤ 4) :
    ∃ (r : ℕ) (p : Equiv.Perm (Fin 5)), r ∈ denseReps5 ∧
      tinyEdgeMask 5 r = (tinyEdgeMask 5 m).map p.toEmbedding.sym2Map := by
  by_cases h0 : m < 256
  · exact densePage5_000 m (by omega) h0 hM hd
  by_cases h1 : m < 512
  · exact densePage5_001 m (by omega) h1 hM hd
  by_cases h2 : m < 768
  · exact densePage5_002 m (by omega) h2 hM hd
  exact densePage5_003 m (by omega) hBound hM hd

#print axioms dense_cover_5

end WeissExecutableCount
