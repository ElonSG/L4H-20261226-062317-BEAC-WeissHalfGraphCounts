import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1261 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1261) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1261

end WeissExecutableCount
