import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_1246 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 1246) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_1246

end WeissExecutableCount
