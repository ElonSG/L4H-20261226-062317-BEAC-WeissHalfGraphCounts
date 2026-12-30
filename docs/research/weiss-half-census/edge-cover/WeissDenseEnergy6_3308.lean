import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_3308 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 3308) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_3308

end WeissExecutableCount
