import WeissTwoRootCountTables
import WeissTwoRootWitnessWeights
import WeissTwoRootWitnessYCounts

namespace WeissExecutableCount

theorem witness_thirteen_check_y :
    checkRootCountTable 11 48 1086 w11 cy11 = true := by
  decide +kernel

end WeissExecutableCount
