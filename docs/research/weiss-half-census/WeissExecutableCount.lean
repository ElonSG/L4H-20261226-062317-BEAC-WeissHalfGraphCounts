import WeissCensusBasics
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def graph {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  fromEdgeSet (E : Set (Sym2 (Fin n)))

instance graphAdj {n : ℕ} (E : Finset (Sym2 (Fin n))) : DecidableRel (graph E).Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ E ∧ u ≠ v))

def connectedSubsets {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Finset (Sym2 (Fin n))) :=
  E.powerset.filter fun F => (graph F).Connected

def connectedCount {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (connectedSubsets E).card

theorem edgeSet_graph {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (graph E).edgeSet = (E : Set (Sym2 (Fin n))) := by
  rw [graph, edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1, fun h => ⟨h, hE e h⟩⟩

theorem connectedCount_eq {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    connectedCount E = (weissConnectedSpanning (graph E)).ncard := by
  classical
  rw [connectedCount, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun F _ => graph F)
  · intro F hF
    change F ∈ connectedSubsets E at hF
    rw [connectedSubsets, Finset.mem_filter, Finset.mem_powerset] at hF
    exact ⟨fromEdgeSet_mono hF.1, hF.2⟩
  · intro F K hF hK hEq
    change F ∈ connectedSubsets E at hF
    change K ∈ connectedSubsets E at hK
    rw [connectedSubsets, Finset.mem_filter, Finset.mem_powerset] at hF hK
    apply Finset.coe_injective
    rw [← edgeSet_graph (fun e he => hE e (hF.1 he)),
        ← edgeSet_graph (fun e he => hE e (hK.1 he)), hEq]
  · intro H hH
    let F := H.edgeSet.toFinset
    have hF : (F : Set (Sym2 (Fin n))) = H.edgeSet := Set.coe_toFinset _
    have hGraph : graph F = H := by
      rw [graph, hF, fromEdgeSet_edgeSet]
    refine ⟨F, ?_, hGraph⟩
    change F ∈ connectedSubsets E
    rw [connectedSubsets, Finset.mem_filter, Finset.mem_powerset, hGraph]
    exact ⟨fun e he => (edgeSet_graph hE).le (edgeSet_mono hH.1 (hF.le he)), hH.2⟩

def half {n : ℕ} (E : Finset (Sym2 (Fin n))) : Bool :=
  decide (2 * connectedCount E = 2 ^ E.card)

theorem half_iff {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : half E = true ↔ weissHalf (graph E) := by
  rw [half, decide_eq_true_eq, weissHalf, weiss_spanning_count, edgeSet_graph hE,
    Set.ncard_coe_finset, connectedCount_eq E hE]

def edges {n : ℕ} : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag

theorem edges_iff {n : ℕ} {e : Sym2 (Fin n)} : e ∈ edges ↔ ¬ e.IsDiag := by
  simp [edges]

theorem all_graphs {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ E ∈ (edges : Finset (Sym2 (Fin n))).powerset, graph E = G := by
  classical
  refine ⟨G.edgeSet.toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro e he
    exact edges_iff.mpr (G.not_isDiag_of_mem_edgeSet (Set.mem_toFinset.mp he))
  · rw [graph, Set.coe_toFinset, fromEdgeSet_edgeSet]

#print axioms connectedCount_eq
#print axioms half_iff
#print axioms all_graphs

end WeissExecutableCount
