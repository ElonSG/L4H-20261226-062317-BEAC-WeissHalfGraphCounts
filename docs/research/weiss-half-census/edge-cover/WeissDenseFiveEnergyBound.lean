import WeissDenseEnergyWrap
import WeissDenseCover5
import WeissDenseEnergy5_63
import WeissDenseEnergy5_95
import WeissDenseEnergy5_119
import WeissDenseEnergy5_222
import WeissDenseEnergy5_235
import WeissDenseEnergy5_237

namespace WeissExecutableCount

theorem dense_five_energy_bound (E : Finset (Sym2 (Fin 5))) (hE : E ⊆ edges)
    (hD : ∀ v, (graph E).degree v ≤ 4) (hSub : 6 ≤ E.card) :
    degreeFourTemplateEnergy E ≤ 553250 := by
  apply dense_energy_of_representatives denseReps5 (by decide) dense_cover_5 _ E hE hD hSub
  intro r hr
  simp [denseReps5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact denseEnergy5_63
  · exact denseEnergy5_95
  · exact denseEnergy5_119
  · exact denseEnergy5_222
  · exact denseEnergy5_235
  · exact denseEnergy5_237

#print axioms dense_five_energy_bound

end WeissExecutableCount
