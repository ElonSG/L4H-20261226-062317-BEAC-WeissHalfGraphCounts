import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1199 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1199) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1199

end WeissExecutableCount
