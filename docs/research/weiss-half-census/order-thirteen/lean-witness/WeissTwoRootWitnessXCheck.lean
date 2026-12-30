import WeissTwoRootCountTables
import WeissTwoRootWitnessWeights
import WeissTwoRootWitnessXCounts

namespace WeissExecutableCount

theorem witness_thirteen_check_x :
    checkRootCountTable 11 48 1063 w11 cx11 = true := by
  decide +kernel

end WeissExecutableCount
