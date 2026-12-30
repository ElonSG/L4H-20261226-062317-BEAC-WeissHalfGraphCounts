import WeissQuarticOrderTwelve
import WeissQuarticTwelveNonregular
import WeissQuarticTwelveAssembly
import WeissQuarticTwelveBlockBounds
import WeissOneChordEnergy

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

theorem half_degree_at_most_four_order_le_eleven {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) : n ≤ 11 := by
  have hTwelve := half_degree_at_most_four_order_le_twelve G hHalf hMax
  by_contra! hn
  have hEq : n = 12 := by omega
  subst n
  have hReg := half_degree_four_order_twelve_is_regular G hHalf hMax
  have hChord {k : ℕ} (a b : Fin k) (h : a.val+1 < b.val) :
      (k = 5 → degreeFourTemplateEnergy (insert s(a,b) (templatePathEdges k)) ≤ 577016) ∧
      (k = 6 → degreeFourTemplateEnergy (insert s(a,b) (templatePathEdges k)) ≤ 8216258) := by
    constructor
    · intro hk
      subst k
      exact degree_four_energy_path_with_chord_five a b h
    · intro hk
      subst k
      exact degree_four_energy_path_with_chord_six a b h
  exact no_regular_half_order_twelve_of_block_bounds G hReg
    (quartic_twelve_block_energy_bound_of_chord_bounds G hReg hChord) hHalf

#print axioms half_degree_at_most_four_order_le_eleven

end WeissExecutableCount
