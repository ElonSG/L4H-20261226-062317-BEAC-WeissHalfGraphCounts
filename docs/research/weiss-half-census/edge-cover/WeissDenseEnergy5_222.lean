import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy5_222 :
    degreeFourTemplateEnergy (tinyEdgeMask 5 222) ≤ 553250 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy5_222

end WeissExecutableCount
