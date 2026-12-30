import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_3306 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 3306) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_3306

end WeissExecutableCount
