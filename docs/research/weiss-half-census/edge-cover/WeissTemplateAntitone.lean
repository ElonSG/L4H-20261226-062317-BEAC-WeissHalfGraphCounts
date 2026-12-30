import WeissTemplateSlotEnergy

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

theorem template_energy_antitone {n : ℕ} (E S : Finset (Sym2 (Fin n)))
    (hMax : ∀ v, (graph E).degree v ≤ 4) (hE : E ⊆ edges) (hS : S ⊆ E) :
    degreeFourTemplateEnergy E ≤ degreeFourTemplateEnergy S := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hEq : S = E
    · rw [hEq]
    have hlt : S ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hS,hEq⟩
    obtain ⟨e,he,heS⟩ := Finset.exists_of_ssubset hlt
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hNE : a ≠ b := by
        simpa only [Sym2.mk_isDiag_iff] using edges_iff.mp (hE he)
      let R := E.erase s(a,b)
      have hR : R ⊆ E := Finset.erase_subset _ _
      have hSmall : R ⊂ E := Finset.erase_ssubset he
      have hSR : S ⊆ R := fun x hx => Finset.mem_erase.mpr ⟨fun h => heS (h ▸ hx),hS hx⟩
      have hGreat : insert s(a,b) R = E := Finset.insert_erase he
      have hMaxR (v : Fin n) : (graph R).degree v ≤ 4 := by
        have hGraph : graph R ≤ graph E := SimpleGraph.fromEdgeSet_mono hR
        exact ((graph R).degree_le_of_le hGraph).trans (hMax v)
      have hMaxInserted (v : Fin n) : (graph (insert s(a,b) R)).degree v ≤ 4 := by
        rw [hGreat]
        exact hMax v
      rw [← hGreat]
      exact (template_energy_insert_chord_le R a b hNE (Finset.notMem_erase _ _)
        hMaxInserted).trans (ih R hSmall hMaxR (hR.trans hE) hSR)

#print axioms template_energy_antitone

end WeissExecutableCount
