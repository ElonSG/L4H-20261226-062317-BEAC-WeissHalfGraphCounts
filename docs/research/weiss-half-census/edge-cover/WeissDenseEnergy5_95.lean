import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy5_95 :
    degreeFourTemplateEnergy (tinyEdgeMask 5 95) ≤ 553250 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy5_95

end WeissExecutableCount
