import WeissMarkedClosure

namespace WeissExecutableCount

theorem degree_four_cycle_energy_six : degreeFourTemplateEnergy (templateCycleEdges 6) = 8106174 := by
  rw [← fast_degree_four_template_energy_eq]
  decide +kernel

#print axioms degree_four_cycle_energy_six

end WeissExecutableCount
