import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_223 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 223) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_223

end WeissExecutableCount
