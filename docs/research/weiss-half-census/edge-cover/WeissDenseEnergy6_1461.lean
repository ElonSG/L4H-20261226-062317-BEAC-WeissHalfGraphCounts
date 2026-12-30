import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1461 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1461) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1461

end WeissExecutableCount
