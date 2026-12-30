import WeissHalfEdgeCover

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem half_subcubic_order_nine_degrees (G : SimpleGraph (Fin 9))
    [DecidableRel G.Adj] (hHalf : weissHalf G) (hDegree : ∀ v, G.degree v ≤ 3) :
    ∃ u, G.degree u = 2 ∧ ∀ v, v ≠ u → G.degree v = 3 := by
  classical
  let x := fun w : Fin 9 => (2 : ℕ)^(G.degree w)
  have hTotal : (∏ w : Fin 9, x w) ≤ 4 * ∏ w : Fin 9, (x w - 1) := by
    simpa only [x, Finset.prod_pow_eq_pow_sum] using
      half_edge_cover_degree_bound (by decide : 1 < 9) G hHalf
  have hPositive (w : Fin 9) : 0 < x w := Nat.two_pow_pos _
  have hLow (w : Fin 9) (hw : G.degree w ≤ 2) : (x w - 1) * 4 ≤ 3 * x w := by
    have hx : x w ≤ 4 := Nat.pow_le_pow_right (by decide) hw
    omega
  have hProduct (S : Finset (Fin 9)) :
      (∏ w ∈ S, (x w - 1)) * 8^S.card ≤ 7^S.card * ∏ w ∈ S, x w := by
    have hPoint (w : Fin 9) (_ : w ∈ S) : (x w - 1) * 8 ≤ 7 * x w := by
      have hx : x w ≤ 8 := Nat.pow_le_pow_right (by decide) (hDegree w)
      omega
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using Finset.prod_le_prod hPoint
  have hSum := G.sum_degrees_eq_twice_card_edges
  have hSome : ∃ u, G.degree u ≠ 3 := by
    by_contra! hNone
    simp [hNone] at hSum
    omega
  obtain ⟨u, hu⟩ := hSome
  have huLow : G.degree u ≤ 2 := by have := hDegree u; omega
  have hOther (v : Fin 9) (hvu : v ≠ u) : G.degree v = 3 := by
    by_contra hv
    have hvLow : G.degree v ≤ 2 := by have := hDegree v; omega
    let R := (Finset.univ : Finset (Fin 9)).erase u
    let S := R.erase v
    have hV : v ∈ R := by simp [R, hvu]
    have hCard : S.card = 7 := by
      unfold S R
      rw [Finset.card_erase_of_mem hV, Finset.card_erase_of_mem (Finset.mem_univ u)]
      decide
    rw [← Finset.prod_erase_mul _ x (Finset.mem_univ u),
      ← Finset.prod_erase_mul _ (fun w => x w - 1) (Finset.mem_univ u)] at hTotal
    change (∏ w ∈ R, x w) * x u ≤ 4 * ((∏ w ∈ R, (x w - 1)) * (x u - 1)) at hTotal
    rw [← Finset.prod_erase_mul _ x hV, ← Finset.prod_erase_mul _ (fun w => x w - 1) hV] at hTotal
    change ((∏ w ∈ S, x w) * x v) * x u ≤
      4 * (((∏ w ∈ S, (x w - 1)) * (x v - 1)) * (x u - 1)) at hTotal
    have hS := hProduct S
    rw [hCard] at hS
    let y := ((∏ w ∈ S, x w) * x v) * x u
    have hMul : y * (4 * 8^7) ≤ (9 * 7^7) * y := by
      calc
        _ ≤ (4 * (((∏ w ∈ S, (x w - 1)) * (x v - 1)) * (x u - 1))) * (4 * 8^7) :=
          Nat.mul_le_mul_right _ hTotal
        _ = ((∏ w ∈ S, (x w - 1)) * 8^7) * (((x v - 1) * 4) * ((x u - 1) * 4)) := by ring
        _ ≤ (7^7 * ∏ w ∈ S, x w) * ((3 * x v) * (3 * x u)) :=
          Nat.mul_le_mul hS (Nat.mul_le_mul (hLow v hvLow) (hLow u huLow))
        _ = _ := by dsimp [y]; ring
    have hY : 0 < y := Nat.mul_pos (Nat.mul_pos (Finset.prod_pos (fun w _ => hPositive w))
      (hPositive v)) (hPositive u)
    rw [Nat.mul_comm (9 * 7^7)] at hMul
    have hFalse := Nat.le_of_mul_le_mul_left hMul hY
    norm_num at hFalse
  let R := (Finset.univ : Finset (Fin 9)).erase u
  have hRestSum : (∑ v ∈ R, G.degree v) = 24 := by
    calc
      _ = ∑ v ∈ R, 3 := Finset.sum_congr rfl (fun v hv => hOther v (Finset.mem_erase.mp hv).1)
      _ = 24 := by simp [R, Finset.card_erase_of_mem]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), hRestSum] at hSum
  have huPos : 0 < G.degree u := by
    by_contra! hZero
    have hx : x u - 1 = 0 := by simp [x, show G.degree u = 0 by omega]
    have hZeroProduct : (∏ w : Fin 9, (x w - 1)) = 0 :=
      Finset.prod_eq_zero (f := fun w => x w - 1) (Finset.mem_univ u) hx
    rw [hZeroProduct, mul_zero] at hTotal
    have hP : 0 < ∏ w : Fin 9, x w := Finset.prod_pos (fun w _ => hPositive w)
    omega
  exact ⟨u, by omega, hOther⟩

#print axioms half_subcubic_order_nine_degrees

end WeissExecutableCount
