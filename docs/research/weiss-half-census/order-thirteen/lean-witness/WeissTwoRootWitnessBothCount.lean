import WeissTwoRootTransform
import WeissTwoRootWitnessWeights
import WeissTwoRootWitnessInverse

namespace WeissExecutableCount

theorem witness_thirteen_both_count :
    bothTransform 11 1063 1086 w11 i11 = 1146063332 := by
  decide +kernel

end WeissExecutableCount
