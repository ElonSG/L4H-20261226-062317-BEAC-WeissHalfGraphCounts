import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1269 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1269) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1269

end WeissExecutableCount
