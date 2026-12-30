import WeissMarkedMaskClosure
import WeissTinyBitEdges

namespace WeissExecutableCount

theorem denseEnergy6_239 :
    degreeFourTemplateEnergy (tinyEdgeMask 6 239) ≤ 7923444 := by
  rw [← factored_bit_energy_eq]
  decide +kernel

#print axioms denseEnergy6_239

end WeissExecutableCount
