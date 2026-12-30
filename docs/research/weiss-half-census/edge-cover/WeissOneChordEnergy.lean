import WeissMarkedMaskClosure

open scoped Sym2

namespace WeissExecutableCount

def templatePathChordEdges {n : ℕ} (a b : Fin n) : Finset (Sym2 (Fin n)) :=
  insert s(a,b) (templatePathEdges n)

def templatePathChordCandidates (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1.val+1 < p.2.val)

private theorem bit_path_with_chord_five :
    ∀ p ∈ templatePathChordCandidates 5,
      bitDegreeFourTemplateEnergy (templatePathChordEdges p.1 p.2) ≤ 577016 := by
  decide +kernel

private theorem bit_path_with_chord_six :
    ∀ p ∈ templatePathChordCandidates 6,
      bitDegreeFourTemplateEnergy (templatePathChordEdges p.1 p.2) ≤ 8216258 := by
  decide +kernel

theorem degree_four_energy_path_with_chord_five (a b : Fin 5) (h : a.val+1 < b.val) :
    degreeFourTemplateEnergy (templatePathChordEdges a b) ≤ 577016 := by
  rw [← bit_degree_four_template_energy_eq]
  exact bit_path_with_chord_five (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem degree_four_energy_path_with_chord_six (a b : Fin 6) (h : a.val+1 < b.val) :
    degreeFourTemplateEnergy (templatePathChordEdges a b) ≤ 8216258 := by
  rw [← bit_degree_four_template_energy_eq]
  exact bit_path_with_chord_six (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

#print axioms degree_four_energy_path_with_chord_five
#print axioms degree_four_energy_path_with_chord_six

end WeissExecutableCount
