import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy5_63 :
    degreeFourTemplateEnergy (tinyEdgeMask 5 63) ≤ 553250 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy5_63

end WeissExecutableCount
