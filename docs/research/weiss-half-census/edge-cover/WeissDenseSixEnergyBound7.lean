import WeissDenseEnergyWrap
import WeissDenseCover6Seven
import WeissDenseEnergy6_127
import WeissDenseEnergy6_223
import WeissDenseEnergy6_239
import WeissDenseEnergy6_254
import WeissDenseEnergy6_1143
import WeissDenseEnergy6_1183
import WeissDenseEnergy6_1199
import WeissDenseEnergy6_1214
import WeissDenseEnergy6_1246
import WeissDenseEnergy6_1261
import WeissDenseEnergy6_1269
import WeissDenseEnergy6_1270
import WeissDenseEnergy6_1459
import WeissDenseEnergy6_1461
import WeissDenseEnergy6_1465
import WeissDenseEnergy6_1468
import WeissDenseEnergy6_1972
import WeissDenseEnergy6_3306
import WeissDenseEnergy6_3308
import WeissDenseEnergy6_3441
import WeissDenseEnergy6_3448
import WeissDenseEnergy6_3875

namespace WeissExecutableCount

theorem dense_six_energy_bound_7 (E : Finset (Sym2 (Fin 6))) (hE : E ⊆ edges)
    (hD : ∀ v, (graph E).degree v ≤ 4) (hSub : 7 ≤ E.card) :
    degreeFourTemplateEnergy E ≤ 7923444 := by
  apply dense_energy_of_representatives denseReps6Seven (by decide) dense_cover_6Seven _ E hE hD hSub
  intro r hr
  simp [denseReps6Seven] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact denseEnergy6_127
  · exact denseEnergy6_223
  · exact denseEnergy6_239
  · exact denseEnergy6_254
  · exact denseEnergy6_1143
  · exact denseEnergy6_1183
  · exact denseEnergy6_1199
  · exact denseEnergy6_1214
  · exact denseEnergy6_1246
  · exact denseEnergy6_1261
  · exact denseEnergy6_1269
  · exact denseEnergy6_1270
  · exact denseEnergy6_1459
  · exact denseEnergy6_1461
  · exact denseEnergy6_1465
  · exact denseEnergy6_1468
  · exact denseEnergy6_1972
  · exact denseEnergy6_3306
  · exact denseEnergy6_3308
  · exact denseEnergy6_3441
  · exact denseEnergy6_3448
  · exact denseEnergy6_3875

#print axioms dense_six_energy_bound_7

end WeissExecutableCount
