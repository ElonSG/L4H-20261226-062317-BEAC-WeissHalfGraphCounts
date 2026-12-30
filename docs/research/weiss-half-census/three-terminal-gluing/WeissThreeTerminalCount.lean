import WeissThreeTerminalRestriction
import WeissDisjointPowersets

open SimpleGraph
open scoped Sym2 BigOperators

namespace WeissExecutableCount

private def reachesTerminals {n : ℕ} (A B : Set (Fin n)) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ v ∈ A, ∃ w : (A ∩ B : Set (Fin n)), (graph E).Reachable v w

private noncomputable def terminalState {n : ℕ} (A B : Set (Fin n))
    (f : Fin 3 ≃ (A ∩ B : Set (Fin n))) (E : Finset (Sym2 (Fin n))) : Fin 5 :=
  (three_terminal_interface_state (graph E) (A ∩ B) f).choose

private theorem terminalState_spec {n : ℕ} (A B : Set (Fin n))
    (f : Fin 3 ≃ (A ∩ B : Set (Fin n))) (E : Finset (Sym2 (Fin n))) :
    (interfaceGraph (graph E) (A ∩ B)).comap f = threeTerminalGraph (terminalState A B f E) :=
  (three_terminal_interface_state (graph E) (A ∩ B) f).choose_spec

noncomputable def terminalStateCounts {n : ℕ} (A B : Set (Fin n))
    (f : Fin 3 ≃ (A ∩ B : Set (Fin n))) (E : Finset (Sym2 (Fin n))) (leftSide : Bool)
    (state : Fin 5) : ℕ := by
  classical
  let side := if leftSide then A else B
  exact (E.powerset.filter fun S =>
    (∀ v ∈ side, ∃ w : (A ∩ B : Set (Fin n)), (graph S).Reachable v w) ∧
      terminalState A B f S = state).card

private theorem graph_union {n : ℕ} (E F : Finset (Sym2 (Fin n))) :
    graph (E ∪ F) = graph E ⊔ graph F := by
  ext u v
  change s(u,v) ∈ E ∪ F ∧ u ≠ v ↔
    (s(u,v) ∈ E ∧ u ≠ v) ∨ (s(u,v) ∈ F ∧ u ≠ v)
  rw [Finset.mem_union]
  tauto

private def graphSupportedOn {n : ℕ} (A : Set (Fin n)) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ u v, (graph E).Adj u v → u ∈ A ∧ v ∈ A

private theorem graphSupportedOn_mono {n : ℕ} {A : Set (Fin n)}
    {E F : Finset (Sym2 (Fin n))} (hSub : E ⊆ F) (h : graphSupportedOn A F) :
    graphSupportedOn A E := fun u v hv => h u v (fromEdgeSet_mono hSub hv)

private theorem connected_iff_terminal_states {n : ℕ} (A B : Set (Fin n))
    (f : Fin 3 ≃ (A ∩ B : Set (Fin n))) (hCover : ∀ v, v ∈ A ∨ v ∈ B)
    (E F : Finset (Sym2 (Fin n))) (hE : graphSupportedOn A E) (hF : graphSupportedOn B F) :
    (graph (E ∪ F)).Connected ↔
      reachesTerminals A B E ∧
      (∀ v ∈ B, ∃ w : (A ∩ B : Set (Fin n)), (graph F).Reachable v w) ∧
      connectedFast (threeTerminalEdges (terminalState A B f E) ∪
        threeTerminalEdges (terminalState A B f F)) = true := by
  have hMeet : (A ∩ B).Nonempty := ⟨(f 0).val,(f 0).property⟩
  have hJoin := three_terminal_join_connected (terminalState A B f E) (terminalState A B f F)
  rw [graph_union]
  constructor
  · intro hConn
    obtain ⟨hLeft,hRight,_⟩ :=
      (connected_sup_iff_interface (graph E) (graph F) A B hCover hE hF hMeet).mp hConn
    have hRule := connected_three_terminal_pieces (graph E) (graph F) A B f hCover hE hF
      hLeft hRight _ _ (terminalState_spec A B f E) (terminalState_spec A B f F)
    refine ⟨hLeft,hRight,(connectedFast_iff _).mpr ?_⟩
    rw [graph_union]
    exact hJoin.mpr (hRule.mp hConn)
  · rintro ⟨hLeft,hRight,hChecked⟩
    have hRule := connected_three_terminal_pieces (graph E) (graph F) A B f hCover hE hF
      hLeft hRight _ _ (terminalState_spec A B f E) (terminalState_spec A B f F)
    apply hRule.mpr
    apply hJoin.mp
    simpa only [threeTerminalGraph,graph_union] using (connectedFast_iff _).mp hChecked

/-- The two sides have disjoint edges and meet in exactly three vertices.
Each count vector records eligible subsets by the resulting terminal partition. -/
theorem connected_count_three_terminal_glue {n : ℕ} (A B : Set (Fin n))
    (f : Fin 3 ≃ (A ∩ B : Set (Fin n))) (hCover : ∀ v, v ∈ A ∨ v ∈ B)
    (E F : Finset (Sym2 (Fin n))) (hDisj : Disjoint E F)
    (hE : ∀ u v, (graph E).Adj u v → u ∈ A ∧ v ∈ A)
    (hF : ∀ u v, (graph F).Adj u v → u ∈ B ∧ v ∈ B) :
    let L := terminalStateCounts A B f E true
    let R := terminalStateCounts A B f F false
    connectedCount (E ∪ F) =
      L 0*(R 0+R 1+R 2+R 3+R 4) + R 0*(L 1+L 2+L 3+L 4) +
        L 1*(R 2+R 3) + L 2*(R 1+R 3) + L 3*(R 1+R 2) := by
  classical
  dsimp only
  rw [← three_terminal_join_count]
  let P (S : Finset (Sym2 (Fin n))) := reachesTerminals A B S
  let Q (T : Finset (Sym2 (Fin n))) :=
    ∀ v ∈ B, ∃ w : (A ∩ B : Set (Fin n)), (graph T).Reachable v w
  let st := terminalState A B f
  let J (a b : Fin 5) :=
    connectedFast (threeTerminalEdges a ∪ threeTerminalEdges b) = true
  have hSum : connectedCount (E ∪ F) =
      ∑ S ∈ E.powerset, ∑ T ∈ F.powerset,
        (if P S ∧ Q T ∧ J (st S) (st T) then 1 else 0 : ℕ) := by
    calc
      _ = ∑ U ∈ (E ∪ F).powerset, (if (graph U).Connected then 1 else 0 : ℕ) := by
        simp [connectedCount,connectedSubsets]
      _ = ∑ S ∈ E.powerset, ∑ T ∈ F.powerset,
          (if (graph (S ∪ T)).Connected then 1 else 0 : ℕ) :=
        sum_powerset_union_disjoint E F hDisj _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_congr rfl
        intro T hT
        have hEq := connected_iff_terminal_states A B f hCover S T
          (graphSupportedOn_mono (Finset.mem_powerset.mp hS) hE)
          (graphSupportedOn_mono (Finset.mem_powerset.mp hT) hF)
        exact if_congr hEq rfl rfl
  have hExpand (a b : Fin 5) :
      (if J a b then terminalStateCounts A B f E true a * terminalStateCounts A B f F false b else 0) =
        ∑ S ∈ E.powerset, ∑ T ∈ F.powerset,
          (if P S ∧ Q T ∧ st S = a ∧ st T = b ∧ J a b then 1 else 0 : ℕ) := by
    by_cases hJ : J a b
    · rw [ite_eq_left hJ]
      have hLeftClass : terminalStateCounts A B f E true a =
          (E.powerset.filter fun S => P S ∧ st S = a).card := by
        unfold terminalStateCounts
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro S _
        rfl
      have hRightClass : terminalStateCounts A B f F false b =
          (F.powerset.filter fun T => Q T ∧ st T = b).card := by
        unfold terminalStateCounts
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro T _
        rfl
      have hLeft : (E.powerset.filter fun S => P S ∧ st S = a).card =
          ∑ S ∈ E.powerset, (if P S ∧ st S = a then 1 else 0 : ℕ) :=
        (Finset.sum_boole (fun S => P S ∧ st S = a) E.powerset).symm
      have hRight : (F.powerset.filter fun T => Q T ∧ st T = b).card =
          ∑ T ∈ F.powerset, (if Q T ∧ st T = b then 1 else 0 : ℕ) :=
        (Finset.sum_boole (fun T => Q T ∧ st T = b) F.powerset).symm
      rw [hLeftClass,hRightClass,hLeft,hRight,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      by_cases hS : P S ∧ st S = a
      · by_cases hT : Q T ∧ st T = b
        · have hBoth : P S ∧ Q T ∧ st S = a ∧ st T = b ∧ J a b :=
            ⟨hS.1,hT.1,hS.2,hT.2,hJ⟩
          simp only [ite_eq_left hS,ite_eq_left hT,ite_eq_left hBoth,Nat.one_mul]
        · have hMiss : ¬(P S ∧ Q T ∧ st S = a ∧ st T = b ∧ J a b) :=
            fun h => hT ⟨h.2.1,h.2.2.2.1⟩
          simp only [ite_eq_right hT,ite_eq_right hMiss,Nat.mul_zero]
      · have hMiss : ¬(P S ∧ Q T ∧ st S = a ∧ st T = b ∧ J a b) :=
          fun h => hS ⟨h.1,h.2.2.1⟩
        simp only [ite_eq_right hS,ite_eq_right hMiss,Nat.zero_mul]
    · simp [hJ]
  rw [hSum]
  change _ = ∑ a : Fin 5, ∑ b : Fin 5,
    if J a b then terminalStateCounts A B f E true a * terminalStateCounts A B f F false b else 0
  simp_rw [hExpand]
  let W (a b : Fin 5) (p : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n))) :=
    if P p.1 ∧ Q p.2 ∧ st p.1 = a ∧ st p.2 = b ∧ J a b then 1 else 0
  calc
    _ = ∑ p ∈ E.powerset ×ˢ F.powerset,
        (if P p.1 ∧ Q p.2 ∧ J (st p.1) (st p.2) then 1 else 0 : ℕ) :=
      (Finset.sum_product' E.powerset F.powerset _).symm
    _ = ∑ p ∈ E.powerset ×ˢ F.powerset, ∑ a : Fin 5, ∑ b : Fin 5, W a b p := by
      apply Finset.sum_congr rfl
      intro p _
      symm
      rw [Finset.sum_eq_single (st p.1)]
      · rw [Finset.sum_eq_single (st p.2)]
        · simp [W]
        · intro b _ hb
          simp [W,Ne.symm hb]
        · simp
      · intro a _ ha
        simp [W,Ne.symm ha]
      · simp
    _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ p ∈ E.powerset ×ˢ F.powerset, W a b p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_product' E.powerset F.powerset (fun S T => W a b (S,T))

#print axioms connected_count_three_terminal_glue

end WeissExecutableCount
