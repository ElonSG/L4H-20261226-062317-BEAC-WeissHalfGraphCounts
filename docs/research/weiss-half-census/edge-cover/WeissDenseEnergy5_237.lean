import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy5_237 :
    degreeFourTemplateEnergy (tinyEdgeMask 5 237) ≤ 553250 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy5_237

end WeissExecutableCount
