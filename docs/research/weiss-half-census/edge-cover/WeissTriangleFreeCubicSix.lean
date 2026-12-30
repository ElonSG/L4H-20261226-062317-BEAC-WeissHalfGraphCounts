import WeissExecutableCount
import WeissIsomorphism
import WeissMaskDP
import Mathlib.Logic.Equiv.Fin.Basic

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private def completeBipartiteSixEdges : Finset (Sym2 (Fin 6)) :=
  {s(0,3), s(0,4), s(0,5), s(1,3), s(1,4), s(1,5), s(2,3), s(2,4), s(2,5)}

private theorem complete_bipartite_six_adj :
    ∀ u v, (graph completeBipartiteSixEdges).Adj u v ↔
      (u.val < 3 ∧ ¬ v.val < 3) ∨ (¬ u.val < 3 ∧ v.val < 3) := by
  decide +kernel

private theorem complete_bipartite_six_not_half : ¬ weissHalf (graph completeBipartiteSixEdges) := by
  have hLoop : ∀ e ∈ completeBipartiteSixEdges, ¬ e.IsDiag := by decide +kernel
  have hCard : completeBipartiteSixEdges.card = 9 := by decide +kernel
  have hCount : cachedRootCount completeBipartiteSixEdges = 205 := by decide +kernel
  rw [cachedRootCount_eq] at hCount
  intro h
  have hTrue := (half_iff completeBipartiteSixEdges hLoop).mpr h
  rw [half, decide_eq_true_eq, hCount, hCard] at hTrue
  norm_num at hTrue

theorem triangle_free_cubic_six_not_half
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hCube : ∀ v, G.degree v = 3)
    (hNoTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ¬ weissHalf G := by
  classical
  let A := G.neighborFinset (0 : Fin 6)
  let B := (Finset.univ : Finset (Fin 6)) \ A
  have hA : A.card = 3 := (G.card_neighborFinset_eq_degree 0).trans (hCube 0)
  have hB : B.card = 3 := by
    change (Finset.univ \ A).card = 3
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hA]
    decide
  have hNeiA (x : Fin 6) (hx : x ∈ A) : G.neighborFinset x = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have hXY := (G.mem_neighborFinset x y).mp hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hyA
      exact hNoTriangle 0 x y ((G.mem_neighborFinset 0 x).mp hx) hXY
        ((G.mem_neighborFinset 0 y).mp hyA).symm
    · rw [G.card_neighborFinset_eq_degree, hCube, hB]
  have hNeiB (y : Fin 6) (hy : y ∉ A) : G.neighborFinset y = A := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      apply (G.mem_neighborFinset y x).mpr
      apply Adj.symm
      apply (G.mem_neighborFinset x y).mp
      rw [hNeiA x hx]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
    · rw [G.card_neighborFinset_eq_degree, hCube, hA]
  have hC_A : Fintype.card {x : Fin 6 // x ∈ A} = 3 := (Fintype.card_coe A).trans hA
  have hC_B : Fintype.card {x : Fin 6 // x ∉ A} = 3 := by
    rw [Fintype.card_subtype_compl, hC_A, Fintype.card_fin]
  let fA : {x : Fin 6 // x ∈ A} ≃ Fin 3 := Fintype.equivFinOfCardEq hC_A
  let fB : {x : Fin 6 // x ∉ A} ≃ Fin 3 := Fintype.equivFinOfCardEq hC_B
  let f : Fin 6 ≃ Fin 6 :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr fA fB).trans finSumFinEquiv)
  have hGroup (x : Fin 6) : (f x).val < 3 ↔ x ∈ A := by
    by_cases hx : x ∈ A
    · simp only [f, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCongr_apply, Sum.map_inl, hx, iff_true]
      exact (fA ⟨x,hx⟩).isLt
    · simp only [f, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr, hx, iff_false]
      change ¬ (3 + (fB ⟨x,hx⟩).val < 3)
      omega
  have hIso : weissIsomorphic G (graph completeBipartiteSixEdges) := by
    refine ⟨f, fun u v => ?_⟩
    rw [complete_bipartite_six_adj, hGroup u, hGroup v, ← G.mem_neighborFinset]
    by_cases hu : u ∈ A
    · rw [hNeiA u hu]
      simp [B, hu]
    · rw [hNeiB u hu]
      simp [hu]
  intro h
  exact complete_bipartite_six_not_half ((WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp h)

#print axioms triangle_free_cubic_six_not_half

end WeissExecutableCount
