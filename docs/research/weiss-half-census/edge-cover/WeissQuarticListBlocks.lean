import WeissQuarticCycleLists
import WeissQuarticCycleArithmetic
import Mathlib.Data.List.SplitLengths

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def followsPath {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i+1 < l.length), G.Adj (l[i]'(by omega)) (l[i+1]'hi)

theorem followsPath_of_followsCycle {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (h : followsCycle G l) : followsPath G l := by
  intro i hi
  simpa only [Nat.mod_eq_of_lt hi] using h i (by omega)

theorem followsPath_take {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (h : followsPath G l) (k : ℕ) : followsPath G (l.take k) := by
  intro i hi
  have hOrg : i+1 < l.length := by rw [List.length_take] at hi; omega
  simpa only [List.getElem_take] using h i hOrg

theorem followsPath_drop {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (h : followsPath G l) (k : ℕ) : followsPath G (l.drop k) := by
  intro i hi
  have hOrg : k+i+1 < l.length := by rw [List.length_drop] at hi; omega
  simpa only [List.getElem_drop,Nat.add_assoc] using h (k+i) hOrg

theorem followsPath_of_mem_splitLengths {n : ℕ} {G : SimpleGraph (Fin n)}
    {l : List (Fin n)} (h : followsPath G l) (sz : List ℕ) (p : List (Fin n))
    (hp : p ∈ sz.splitLengths l) : followsPath G p := by
  induction sz generalizing l with
  | nil => simp at hp
  | cons k sz ih =>
    rw [List.splitLengths_cons,List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact followsPath_take h k
    · exact ih (followsPath_drop h k) hp

def listVertexEmbedding {n : ℕ} (l : List (Fin n)) (h : l.Nodup) : Fin l.length ↪ Fin n :=
  ⟨l.get,h.injective_get⟩

theorem list_toFinset_eq_vertex_embedding {n : ℕ} (l : List (Fin n)) (h : l.Nodup) :
    l.toFinset = Finset.univ.map (listVertexEmbedding l h) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp hv)
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩
  · intro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)

theorem templatePathEdges_subset_of_list {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : List (Fin n)) (h : l.Nodup) (hPath : followsPath G l) :
    templatePathEdges l.length ⊆ (G.comap (listVertexEmbedding l h)).edgeFinset := by
  intro e he
  obtain ⟨i,hi,hE⟩ := Finset.mem_biUnion.mp he
  by_cases hNext : i.val+1 < l.length
  · rw [dite_eq_left hNext,Finset.mem_singleton] at hE
    rw [hE]
    exact (G.comap (listVertexEmbedding l h)).mem_edgeFinset.mpr (hPath i hNext)
  · rw [dite_eq_right hNext] at hE
    exact (Finset.notMem_empty _ hE).elim

theorem templateCycleEdges_subset_of_list {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : List (Fin n)) (h : l.Nodup) (hLength : 1 < l.length)
    (hCycle : followsCycle G l) :
    templateCycleEdges l.length ⊆ (G.comap (listVertexEmbedding l h)).edgeFinset := by
  unfold templateCycleEdges
  rw [dite_eq_left hLength]
  apply Finset.union_subset (templatePathEdges_subset_of_list G l h (followsPath_of_followsCycle hCycle))
  intro e he
  rw [Finset.mem_singleton.mp he]
  apply (G.comap (listVertexEmbedding l h)).mem_edgeFinset.mpr
  have hLast : l.length-1 < l.length := by omega
  have hAdj := hCycle (l.length-1) hLast
  have hWrap : (l.length-1+1) % l.length = 0 := by rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
  change G.Adj (l[l.length-1]'hLast) (l[0]'(by omega))
  simpa only [hWrap] using hAdj

#print axioms followsPath_of_mem_splitLengths
#print axioms templateCycleEdges_subset_of_list

end WeissExecutableCount
