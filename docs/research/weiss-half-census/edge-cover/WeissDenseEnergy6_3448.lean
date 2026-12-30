import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_3448 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 3448) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_3448

end WeissExecutableCount
