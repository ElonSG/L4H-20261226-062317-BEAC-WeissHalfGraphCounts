import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_3441 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 3441) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_3441

end WeissExecutableCount
