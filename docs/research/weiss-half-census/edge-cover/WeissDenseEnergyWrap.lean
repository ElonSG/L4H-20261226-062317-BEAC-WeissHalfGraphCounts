import WeissTinyBitEdges
import WeissTemplateAntitone
import WeissDenseMaskCheck

open SimpleGraph

namespace WeissExecutableCount

theorem dense_energy_of_representatives {k edgeCount cap : ℕ} (R : List ℕ)
    (hk : k = 5 ∨ k = 6)
    (hCoverage : ∀ m, m < 2^(k*(k-1)/2) → (tinyEdgeMask k m).card = edgeCount →
      (∀ v, (graph (tinyEdgeMask k m)).degree v ≤ 4) →
      ∃ (r : ℕ) (p : Equiv.Perm (Fin k)), r ∈ R ∧
        tinyEdgeMask k r = (tinyEdgeMask k m).map p.toEmbedding.sym2Map)
    (hValues : ∀ r ∈ R, degreeFourTemplateEnergy (tinyEdgeMask k r) ≤ cap)
    (E : Finset (Sym2 (Fin k))) (hE : E ⊆ edges) (hDegree : ∀ v, (graph E).degree v ≤ 4)
    (hCount : edgeCount ≤ E.card) : degreeFourTemplateEnergy E ≤ cap := by
  classical
  obtain ⟨F,hF,hExact⟩ := Finset.exists_subset_card_eq hCount
  have hPlain : F ⊆ edges := hF.trans hE
  have hMax (v : Fin k) : (graph F).degree v ≤ 4 :=
    ((graph F).degree_le_of_le (SimpleGraph.fromEdgeSet_mono hF)).trans (hDegree v)
  let m := tinyPackEdgeBits F
  have hM : F = tinyEdgeMask k m := tiny_edge_masks_cover F hPlain hk
  have hSmall : m < 2^(k*(k-1)/2) := tiny_edge_mask_indices_bounded F hk
  obtain ⟨r,p,hr,hp⟩ := hCoverage m hSmall (hM ▸ hExact) (by
    intro v
    have h := congrArg (fun F : Finset (Sym2 (Fin k)) => (graph F).neighborSet v) hM
    simp only [← SimpleGraph.ncard_neighborSet,← h]
    simpa only [← SimpleGraph.ncard_neighborSet] using hMax v)
  have hRelabel := degree_four_template_energy_relabel p (tinyEdgeMask k m)
  rw [← hp,← hM] at hRelabel
  exact (template_energy_antitone _ F hDegree hE hF).trans
    (hRelabel ▸ hValues r hr)

#print axioms dense_energy_of_representatives

end WeissExecutableCount
