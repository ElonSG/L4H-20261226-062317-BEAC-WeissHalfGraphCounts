import WeissPrismSix
import WeissSmallSubcubicMatching
import WeissSubcubicFive
import WeissSubcubicFour

open SimpleGraph

namespace WeissExecutableCount

theorem half_subcubic_order_le_three
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hHalf : weissHalf G) (hSub : ∀ w, G.degree w ≤ 3) : n ≤ 3 := by
  have hUpper := half_subcubic_order_le_six G hHalf hSub
  by_contra! hLarge
  have hCases : n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hCases with rfl | rfl | rfl
  · exact no_half_order_four G hHalf
  · exact no_subcubic_half_order_five G hSub hHalf
  · exact no_subcubic_half_order_six G hSub hHalf

#print axioms half_subcubic_order_le_three

end WeissExecutableCount
