import WeissExecutableCount

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

def markedCutsCovered {k : ℕ} (hit : Finset (Fin k)) (E : Finset (Sym2 (Fin k))) : Prop :=
  ∀ A ∈ (Finset.univ : Finset (Fin k)).powerset, A.Nonempty →
    (A ∩ hit).Nonempty ∨ ∃ e ∈ E, (∃ v ∈ e, v ∈ A) ∧ (∃ v ∈ e, v ∉ A)

instance {k : ℕ} (hit : Finset (Fin k)) (E : Finset (Sym2 (Fin k))) :
    Decidable (markedCutsCovered hit E) := by
  unfold markedCutsCovered
  infer_instance

def degreeFourTemplateEnergy {k : ℕ} (E : Finset (Sym2 (Fin k))) : ℕ :=
  ∑ hit ∈ (Finset.univ : Finset (Fin k)).powerset,
    (∏ v ∈ hit, (2^(4-(graph E).degree v)-1)) *
      ((E.powerset.filter (markedCutsCovered hit)).card)^2

def templatePathEdges (k : ℕ) : Finset (Sym2 (Fin k)) :=
  (Finset.univ : Finset (Fin k)).biUnion fun i =>
    if h : i.val+1 < k then {s(i,⟨i.val+1,h⟩)} else ∅

def templateCycleEdges (k : ℕ) : Finset (Sym2 (Fin k)) :=
  templatePathEdges k ∪
    (if h : 1 < k then {s(⟨k-1,by omega⟩,⟨0,by omega⟩)} else ∅)

theorem degree_four_path_energy_table :
    ([1,2,3,4,5] : List ℕ).map (fun k => degreeFourTemplateEnergy (templatePathEdges k)) =
      [15,210,2978,42210,598254] := by
  decide +kernel

theorem degree_four_cycle_energy_table :
    ([3,4,5] : List ℕ).map (fun k => degreeFourTemplateEnergy (templateCycleEdges k)) =
      [2844,40350,571932] := by
  decide +kernel

#print axioms degree_four_path_energy_table
#print axioms degree_four_cycle_energy_table

end WeissExecutableCount
