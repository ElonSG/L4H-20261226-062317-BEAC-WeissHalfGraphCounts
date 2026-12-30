import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy5_235 :
    degreeFourTemplateEnergy (tinyEdgeMask 5 235) ≤ 553250 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy5_235

end WeissExecutableCount
