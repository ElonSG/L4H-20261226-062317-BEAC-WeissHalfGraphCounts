import WeissTwoRootWitnessXCheck
import WeissTwoRootWitnessYCheck
import WeissTwoRootWitnessInverseCheck
import WeissTwoRootWitnessWeightCheck

namespace WeissExecutableCount

theorem witness_thirteen_separated_count :
    separatedTransform 11 1063 1086 w11 i11 = 72321508 := by
  have h := separated_transform_eq_dot 11 33794763812586085 48 1063 1086 w11 cx11 cy11 i11
    witness_thirteen_weights_11 witness_thirteen_inverse_11 witness_thirteen_check_x witness_thirteen_check_y
  rw [h]
  decide +kernel

end WeissExecutableCount
