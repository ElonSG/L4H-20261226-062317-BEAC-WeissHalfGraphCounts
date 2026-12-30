import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_254 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 254) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_254

end WeissExecutableCount
