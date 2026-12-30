import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1183 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1183) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1183

end WeissExecutableCount
