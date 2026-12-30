import WeissPackedInverseTree
import WeissTwoRootWitnessWeights
import WeissTwoRootWitnessInverse

namespace WeissExecutableCount

theorem witness_thirteen_inverse_11 :
    checkInverse 11 w11 i11 = true := by
  apply checkTreePackedInverse_sound _ 40
  decide +kernel

end WeissExecutableCount
