import WeissHalfEdgeCover
import WeissNoLeaf

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

theorem subcubic_degrees_and_edge_product {n : ℕ} (hOrder : 2 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hSub : ∀ v, G.degree v ≤ 3) :
    let low := Finset.univ.filter (fun v => G.degree v = 2)
    low.card ≤ n ∧
      (∀ v, v ∉ low → G.degree v = 3) ∧
      2 * G.edgeFinset.card = 3*n - low.card ∧
      (8:ℕ)^(n-low.card)*4^low.card ≤ 4*(7^(n-low.card)*3^low.card) := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v = 2)
  let rest := (Finset.univ : Finset (Fin n)) \ low
  let k := low.card
  have hMin (v : Fin n) : 2 ≤ G.degree v := half_degree_at_least_two (by omega) G hHalf v
  have hCubic (v : Fin n) (hv : v ∉ low) : G.degree v = 3 := by
    have hNe : G.degree v ≠ 2 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hMin v
    have := hSub v
    omega
  have hRestCard : rest.card = n - k := by
    rw [show rest = Finset.univ \ low from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [k]
  have hK : k ≤ n := by
    simpa [k] using (Finset.card_le_univ low)
  have hSplit : rest ∪ low = (Finset.univ : Finset (Fin n)) :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hDisj : Disjoint rest low :=
    Finset.disjoint_left.mpr (fun _ hr hl => (Finset.mem_sdiff.mp hr).2 hl)
  have hSum : (∑ v : Fin n, G.degree v) = 3*(n-k)+2*k := by
    rw [← hSplit, Finset.sum_union hDisj]
    congr 1
    · calc
        _ = ∑ _ ∈ rest, (3 : ℕ) := Finset.sum_congr rfl
          (fun v hv => hCubic v (Finset.mem_sdiff.mp hv).2)
        _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, hRestCard, Nat.mul_comm]
    · calc
        _ = ∑ _ ∈ low, (2 : ℕ) := Finset.sum_congr rfl
          (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, show low.card = k from rfl, Nat.mul_comm]
  have hProd : (∏ v : Fin n, (2^(G.degree v)-1 : ℕ)) = 7^(n-k)*3^k := by
    rw [← hSplit, Finset.prod_union hDisj]
    congr 1
    · calc
        _ = ∏ _ ∈ rest, 7 := Finset.prod_congr rfl
          (fun v hv => by norm_num [hCubic v (Finset.mem_sdiff.mp hv).2])
        _ = _ := by rw [Finset.prod_const, hRestCard]
    · calc
        _ = ∏ _ ∈ low, 3 := Finset.prod_congr rfl
          (fun v hv => by norm_num [(Finset.mem_filter.mp hv).2])
        _ = _ := Finset.prod_const _
  have hPower := half_edge_cover_degree_bound (show 1 < n by omega) G hHalf
  rw [hSum, hProd, pow_add] at hPower
  have hReform : (8:ℕ)^(n-k)*4^k ≤ 4*(7^(n-k)*3^k) := by
    rw [pow_mul, pow_mul] at hPower
    exact hPower
  refine ⟨hK, hCubic, ?_, hReform⟩
  have hEdges := G.sum_degrees_eq_twice_card_edges
  change 2 * G.edgeFinset.card = 3*n - k
  omega

theorem half_subcubic_order_six_profiles
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hSub : ∀ v, G.degree v ≤ 3) :
    let low := Finset.univ.filter (fun v => G.degree v = 2)
    (low.card = 0 ∨ low.card = 2) ∧ (∀ v ∉ low, G.degree v = 3) ∧
      2*G.edgeFinset.card = 18-low.card := by
  classical
  let low := Finset.univ.filter (fun v => G.degree v = 2)
  obtain ⟨hUpper, hCubic, hEdges, hProduct⟩ :=
    subcubic_degrees_and_edge_product (by decide : 2 < 6) G hHalf hSub
  change low.card ≤ 6 at hUpper
  change 2*G.edgeFinset.card = 18-low.card at hEdges
  change (8:ℕ)^(6-low.card)*4^low.card ≤ 4*(7^(6-low.card)*3^low.card) at hProduct
  refine ⟨?_, hCubic, hEdges⟩
  generalize h : low.card = k at hUpper hEdges hProduct ⊢
  interval_cases k <;> norm_num at hProduct <;> omega

#print axioms subcubic_degrees_and_edge_product
#print axioms half_subcubic_order_six_profiles

end WeissExecutableCount
