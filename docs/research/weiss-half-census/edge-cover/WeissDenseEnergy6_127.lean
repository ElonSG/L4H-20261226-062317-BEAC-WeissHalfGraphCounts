import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_127 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 127) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_127

end WeissExecutableCount
