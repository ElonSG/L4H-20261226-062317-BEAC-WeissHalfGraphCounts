import WeissFastCountTables
import WeissTwoRootWitnessInverseCheck
import WeissTwoRootWitnessWeightCheck
import WeissTwoRootWitnessBothCount
import WeissTwoRootWitnessSeparatedCount

namespace WeissExecutableCount

private def witnessMask : ℕ := 80170988662189263503973

theorem order_thirteen_connected_count : connectedCount (maskEdges 13 witnessMask) = 1073741824 := by
  have hEdges :
      extendTwoNonadjacent (maskEdges 11 33794763812586085) (asVertices 11 1063)
        (asVertices 11 1086) = maskEdges 13 witnessMask := by
    decide +kernel
  have hCount := two_root_bit_formula 11 33794763812586085 1063 1086 w11 i11
    witness_thirteen_weights_11 witness_thirteen_inverse_11
  rw [hEdges,witness_thirteen_both_count,witness_thirteen_separated_count] at hCount
  exact Int.ofNat_inj.mp (hCount.trans
    (by decide : (1146063332 : ℤ) - 72321508 = Int.ofNat 1073741824))

theorem order_thirteen_half : weissHalf (graph (maskEdges 13 witnessMask)) := by
  have hEdges : (maskEdges 13 witnessMask).card = 31 := by decide +kernel
  apply (half_iff _ (fun _ he => edges_iff.mp (maskEdges_loopless _ he))).mp
  rw [half,decide_eq_true_eq,order_thirteen_connected_count,hEdges]
  decide

theorem order_thirteen_half_exists : ∃ G : SimpleGraph (Fin 13), weissHalf G :=
  ⟨_,order_thirteen_half⟩

#print axioms order_thirteen_half

end WeissExecutableCount
