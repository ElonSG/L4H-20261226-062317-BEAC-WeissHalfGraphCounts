import WeissTenPackedWitness0
import WeissTenPackedWitness1
import WeissTenPackedWitness2
import WeissTenPackedWitness3
import WeissTenPackedWitness4
import WeissTenPackedWitness5
import WeissTenPackedWitness6
import WeissTenPackedWitness7
import WeissTenPackedWitness8
import WeissTenPackedWitness9
import WeissTenPackedWitness10
import WeissTenPackedWitness11
import WeissTenDistinct

namespace WeissExecutableCount

theorem order_ten_twelve_distinct :
    ∃ R : Fin 12 → SimpleGraph (Fin 10),
      (∀ i, weissHalf (R i)) ∧ (∀ i j, weissIsomorphic (R i) (R j) → i = j) := by
  refine ⟨tenWitnessGraph, ?_, ten_witnesses_distinct⟩
  intro i
  fin_cases i
  · exact tenHalf0
  · exact tenHalf1
  · exact tenHalf2
  · exact tenHalf3
  · exact tenHalf4
  · exact tenHalf5
  · exact tenHalf6
  · exact tenHalf7
  · exact tenHalf8
  · exact tenHalf9
  · exact tenHalf10
  · exact tenHalf11

#print axioms order_ten_twelve_distinct

end WeissExecutableCount
