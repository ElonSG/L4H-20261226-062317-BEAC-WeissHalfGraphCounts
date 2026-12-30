import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy5_119 :
    degreeFourTemplateEnergy (tinyEdgeMask 5 119) ≤ 553250 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy5_119

end WeissExecutableCount
