import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1214 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1214) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1214

end WeissExecutableCount
