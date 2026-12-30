import WeissQuarticTutte

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem degree_four_even_perfect_matching_of_deficit_bound {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hMax : ∀ v, G.degree v ≤ 4)
    (hSmall : n + 2 * (∑ v : Fin n, (4-G.degree v)) < 20)
    (hEven : Even n) (hConn : G.Connected) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro S hViol
  let R := (⊤ : G.Subgraph).deleteVerts S
  let q := R.coe.oddComponents.ncard
  change S.ncard < q at hViol
  have hParity : Odd q ↔ Odd (n-S.ncard) := by
    rw [odd_ncard_oddComponents R.coe,deleted_vertex_card,Nat.card_fin]
  have hSBound : S.ncard ≤ n := by
    rw [Set.ncard_eq_toFinset_card']
    simpa using Finset.card_le_univ S.toFinset
  have hGap : S.ncard+2 ≤ q := by
    simp only [Nat.odd_iff,Nat.even_iff] at hParity hEven
    omega
  by_cases hS : S.Nonempty
  · have hBudget := degree_four_odd_components_budget G hMax hConn S hS
    change 9*q ≤ n+7*S.ncard+2 * (∑ v : Fin n, (4-G.degree v)) at hBudget
    have hPos : 0 < S.ncard := (Set.ncard_pos (s := S)).mpr hS
    omega
  · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hR : R.coe.Connected := by
      change ((⊤ : G.Subgraph).deleteVerts S).coe.Connected
      rw [hEmpty]
      exact connected_delete_no_vertices G hConn
    have hFew : q ≤ 1 := odd_components_ncard_le_one_of_connected R.coe hR
    omega

#print axioms degree_four_even_perfect_matching_of_deficit_bound

end WeissExecutableCount
