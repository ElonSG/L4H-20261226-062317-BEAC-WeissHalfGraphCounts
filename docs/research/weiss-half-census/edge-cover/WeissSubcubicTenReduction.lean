import WeissHalfEdgeCover

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem half_subcubic_order_ten_is_cubic (G : SimpleGraph (Fin 10))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hDegree : ∀ v, G.degree v ≤ 3) :
    ∀ v, G.degree v = 3 := by
  classical
  intro v
  by_contra hNe
  have hv : G.degree v ≤ 2 := by have := hDegree v; omega
  let S := (Finset.univ : Finset (Fin 10)).erase v
  let x := fun w => (2 : ℕ)^(G.degree w)
  have hTotal : (∏ w : Fin 10, x w) ≤ 4 * ∏ w : Fin 10, (x w - 1) := by
    simpa only [x,Finset.prod_pow_eq_pow_sum] using
      half_edge_cover_degree_bound (by decide : 1 < 10) G hHalf
  have hV : (x v - 1)*4 ≤ 3*x v := by
    have hx : x v ≤ 4 := Nat.pow_le_pow_right (by decide) hv
    omega
  have hPoint (w : Fin 10) (_ : w ∈ S) : (x w-1)*8 ≤ 7*x w := by
    have hx : x w ≤ 8 := Nat.pow_le_pow_right (by decide) (hDegree w)
    omega
  have hCard : S.card = 9 := by simp [S,Finset.card_erase_of_mem]
  have hProduct := Finset.prod_le_prod hPoint
  simp only [Finset.prod_mul_distrib,Finset.prod_const,hCard] at hProduct
  rw [← Finset.prod_erase_mul _ x (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ (fun w => x w-1) (Finset.mem_univ v)] at hTotal
  change (∏ w ∈ S, x w) * x v ≤ 4 * ((∏ w ∈ S, (x w-1)) * (x v-1)) at hTotal
  have hMul :
      ((∏ w ∈ S, x w) * x v)*8^9 ≤ (3*7^9) * ((∏ w ∈ S, x w) * x v) := by
    calc
      _ ≤ (4 * ((∏ w ∈ S, (x w-1)) * (x v-1)))*8^9 :=
        Nat.mul_le_mul_right _ hTotal
      _ = ((x v-1)*4) * ((∏ w ∈ S, (x w-1))*8^9) := by ring
      _ ≤ (3*x v) * (7^9 * ∏ w ∈ S, x w) := Nat.mul_le_mul hV hProduct
      _ = _ := by ring
  have hPos : 0 < (∏ w ∈ S, x w) * x v := by
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun w _ => Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _
  rw [Nat.mul_comm (3*7^9)] at hMul
  have hFalse := Nat.le_of_mul_le_mul_left hMul hPos
  norm_num at hFalse

#print axioms half_subcubic_order_ten_is_cubic

end WeissExecutableCount
