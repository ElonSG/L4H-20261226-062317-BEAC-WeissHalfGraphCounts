import WeissQuarticOrderTenReduced
import WeissDenseFiveEnergyBound
import WeissDenseSixEnergyBound7

namespace WeissExecutableCount

theorem half_degree_at_most_four_order_le_ten {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hMax : ∀ v, G.degree v ≤ 4) : n ≤ 10 :=
  half_degree_at_most_four_order_le_ten_of_partition_bounds
    dense_five_energy_bound dense_six_energy_bound_7 G hHalf hMax

#print axioms half_degree_at_most_four_order_le_ten

end WeissExecutableCount
