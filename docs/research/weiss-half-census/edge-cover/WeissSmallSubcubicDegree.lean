import WeissHalfEdgeCover
import WeissNoLeaf

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

theorem small_subcubic_half_degree_profile {n : ℕ} (hLower : 7 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hHalf : weissHalf G)
    (hSub : ∀ v, G.degree v ≤ 3) :
    let low := Finset.univ.filter (fun v => G.degree v = 2)
    low.card ≤ 2 ∧
      (∀ v, v ∉ low → G.degree v = 3) ∧
      2 * G.edgeFinset.card = 3*n - low.card := by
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
  have hRatio : (1/4 : ℚ) ≤ (7/8)^(n-k) * (3/4)^k := by
    rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [one_mul, mul_comm _ (4 : ℚ)]
    exact_mod_cast hReform
  have hRatio' : (7/8 : ℚ)^n * (6/7)^k ≥ 1/4 := by
    calc
      (1/4 : ℚ) ≤ (7/8)^(n-k) * (3/4)^k := hRatio
      _ = (7/8)^n * (6/7)^k := by
        rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc, ← mul_pow]
        norm_num
  have hk : k ≤ 2 := by
    by_contra! hLarge
    have hnBound : (7/8 : ℚ)^n ≤ (7/8)^7 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hLower
    have hkBound : (6/7 : ℚ)^k ≤ (6/7)^3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hContr := hRatio'.trans (mul_le_mul hnBound hkBound (by positivity) (by positivity))
    norm_num at hContr
  refine ⟨hk, hCubic, ?_⟩
  have hEdges := G.sum_degrees_eq_twice_card_edges
  change 2 * G.edgeFinset.card = 3*n - k
  omega

#print axioms small_subcubic_half_degree_profile

end WeissExecutableCount
