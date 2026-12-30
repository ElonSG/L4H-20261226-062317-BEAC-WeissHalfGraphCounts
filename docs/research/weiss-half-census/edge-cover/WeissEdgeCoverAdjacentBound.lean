import WeissEdgeCoverMerge
import WeissExecutableCount

open SimpleGraph
open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

theorem spanning_count_le_cover_sum {n : ℕ} (hn : 1 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (connectedCount G.edgeFinset : ℝ≥0) ≤
      ∑ T ∈ G.edgeFinset.powerset, ∏ w : Fin n, nonisolationIndicator (T ∩ G.incidenceFinset w) := by
  classical
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let meets := fun T => ∀ w ∈ (Finset.univ : Finset (Fin n)), (T ∩ G.incidenceFinset w).Nonempty
  have hInclude : connectedSubsets G.edgeFinset ⊆ G.edgeFinset.powerset.filter meets := by
    intro T hT
    obtain ⟨hPow, hConnected⟩ := Finset.mem_filter.mp hT
    apply Finset.mem_filter.mpr
    refine ⟨hPow, ?_⟩
    intro w _
    obtain ⟨z, hz⟩ := exists_adj_iff_not_isIsolated.mpr (hConnected.1.not_isIsolated w)
    exact ⟨s(w,z), Finset.mem_inter.mpr ⟨hz.1, by
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hPow hz.1, Sym2.mem_iff.mpr (.inl rfl)⟩⟩⟩
  calc
    _ ≤ ((G.edgeFinset.powerset.filter meets).card : ℝ≥0) := by exact_mod_cast Finset.card_le_card hInclude
    _ = ∑ T ∈ G.edgeFinset.powerset, if meets T then 1 else 0 := Finset.natCast_card_filter meets _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases hMeets : meets T <;> simp [meets, nonisolationIndicator, Finset.prod_boole] at hMeets ⊢

theorem connected_count_sq_le_adjacent_degree_product {n : ℕ} (hn : 1 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n} (hAdj : G.Adj u v) :
    (connectedCount G.edgeFinset)^2 ≤
      mergeCoverSquaredBound (G.degree u - 1) (G.degree v - 1) *
        ∏ w ∈ ((Finset.univ : Finset (Fin n)).erase u).erase v, (2^(G.degree w) - 1) := by
  classical
  let A := G.edgeFinset
  let blocks : Fin n → Finset (Sym2 (Fin n)) := fun w => G.incidenceFinset w
  let e := s(u,v)
  have hNe := G.ne_of_adj hAdj
  have he : e ∈ A := G.mem_edgeFinset.mpr hAdj
  have hFilter (w : Fin n) : blocks w = A.filter (fun edge => w ∈ edge) :=
    G.incidenceFinset_eq_filter w
  have hSub (w : Fin n) (_ : w ∈ Finset.univ) : blocks w ⊆ A := G.incidenceFinset_subset w
  have hEndpoints (a : Sym2 (Fin n)) (ha : a ∈ A) :
      ∃ x ∈ (Finset.univ : Finset (Fin n)), ∃ y ∈ (Finset.univ : Finset (Fin n)), x ≠ y ∧
        ∀ w ∈ (Finset.univ : Finset (Fin n)), a ∈ blocks w ↔ w = x ∨ w = y := by
    induction a using Sym2.inductionOn with
    | _ x y =>
      refine ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, ?_, fun w _ => ?_⟩
      · exact G.ne_of_adj (G.mem_edgeFinset.mp ha)
      · simp [hFilter, ha, Sym2.mem_iff]
  have hHere (w : Fin n) (_ : w ∈ Finset.univ) : e ∈ blocks w ↔ w = u ∨ w = v := by
    simp [hFilter, e, he, Sym2.mem_iff]
  have hCommon : blocks u ∩ blocks v = {e} := by
    ext a
    induction a using Sym2.inductionOn with
    | _ x y =>
      simp only [e, hFilter, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton,
        Sym2.mem_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨_, hU⟩, ⟨_, hV⟩⟩
        rcases hU with huX | huY <;> rcases hV with hvX | hvY
        · exact (hNe (huX.trans hvX.symm)).elim
        · exact .inl ⟨huX.symm, hvY.symm⟩
        · exact .inr ⟨hvX.symm, huY.symm⟩
        · exact (hNe (huY.trans hvY.symm)).elim
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]
          exact ⟨⟨he, .inl rfl⟩, ⟨he, .inr rfl⟩⟩
        · have he' : s(v,u) ∈ A := by rw [Sym2.eq_swap]; exact he
          rw [hx, hy]
          exact ⟨⟨he', .inr rfl⟩, ⟨he', .inl rfl⟩⟩
  have hMerge := merged_cover_product_bound Finset.univ A blocks u v e
    (Finset.mem_univ _) (Finset.mem_univ _) hNe he hSub hEndpoints hCommon hHere
  let q : Fin n → ℝ≥0 := fun w =>
    ∑ T ∈ (mergedBlocks u v e blocks w).powerset, mergedFactors u v e blocks w T ^ 2
  have hSq := pow_le_pow_left₀ (by positivity) ((spanning_count_le_cover_sum hn G).trans hMerge) 2
  have hProduct : (connectedCount A : ℝ≥0)^2 ≤ ∏ w : Fin n, q w := by
    simpa only [q, ← Finset.prod_pow, NNReal.sq_sqrt] using hSq
  have hue := (hHere u (Finset.mem_univ _)).mpr (.inl rfl)
  have hve := (hHere v (Finset.mem_univ _)).mpr (.inr rfl)
  have hDisj : Disjoint ((blocks u).erase e) ((blocks v).erase e) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hMem := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2⟩
    rw [hCommon, Finset.mem_singleton] at hMem
    exact (Finset.mem_erase.mp ha).1 hMem
  have hCard (w : Fin n) : (blocks w).card = G.degree w := G.card_incidenceFinset_eq_degree w
  let bound := mergeCoverSquaredBound (G.degree u - 1) (G.degree v - 1)
  have hU : q u ≤ (bound : ℝ≥0) := by
    simpa [q, mergedBlocks, mergedFactors, Finset.erase_union_distrib, bound,
      Finset.card_erase_of_mem hue, Finset.card_erase_of_mem hve, hCard] using
      merge_cover_factor_sq_sum_le_sizes ((blocks u).erase e) ((blocks v).erase e) hDisj
  have hV : q v = 1 := by simp [q, mergedBlocks, mergedFactors, hNe.symm]
  have hRest (w : Fin n) (hwu : w ≠ u) (hwv : w ≠ v) :
      q w = (((2^(G.degree w) - 1 : ℕ)) : ℝ≥0) := by
    have hChoices : (blocks w).powerset.filter Finset.Nonempty = (blocks w).powerset.erase ∅ := by
      ext T
      simp [Finset.nonempty_iff_ne_empty, and_comm]
    simp only [q, mergedBlocks, mergedFactors, hwu, hwv, ite_false, nonisolationIndicator,
      apply_ite (fun q : ℝ≥0 => q^2), one_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_boole, hChoices, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, hCard]
  let rest := ((Finset.univ : Finset (Fin n)).erase u).erase v
  have hv' : v ∈ (Finset.univ : Finset (Fin n)).erase u := by simp [hNe.symm]
  let product := ∏ w ∈ rest, (2^(G.degree w) - 1 : ℕ)
  have hRestProd : (∏ w ∈ rest, q w) = (product : ℝ≥0) := by
    simp only [product, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro w hw
    obtain ⟨hwv, hw'⟩ := Finset.mem_erase.mp hw
    exact hRest w (Finset.mem_erase.mp hw').1 hwv
  have hCastBound : (connectedCount A : ℝ≥0)^2 ≤ (bound * product : ℕ) := by
    apply hProduct.trans
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ u), ← Finset.prod_erase_mul _ _ hv']
    change ((∏ w ∈ rest, q w) * q v) * q u ≤ _
    rw [hRestProd, hV, mul_one, Nat.cast_mul, mul_comm (product : ℝ≥0)]
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  exact_mod_cast hCastBound

#print axioms connected_count_sq_le_adjacent_degree_product

end WeissExecutableCount
