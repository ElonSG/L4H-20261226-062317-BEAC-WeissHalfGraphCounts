import WeissQuarticCycleArithmetic
import WeissQuarticListBlocks

namespace WeissExecutableCount

def allowedQuarticShapes : List (ℕ × Bool) :=
  [(2,false),(3,false),(4,false),(5,false),(3,true),(4,true),(5,true)]

private theorem quartic_cycle_block_plan_valid :
    ∀ k : Fin 14, 3 ≤ k.val → k.val ≠ 11 → k.val ≠ 12 →
      ((quarticCycleBlockPlan k.val).map Prod.fst).sum = k.val ∧
      ∀ shape ∈ quarticCycleBlockPlan k.val,
        shape ∈ allowedQuarticShapes ∧ (shape.2 = true → (quarticCycleBlockPlan k.val).length = 1) := by
  decide +kernel

abbrev QuarticChunkIndex {n : ℕ} (l : List (Fin n)) :=
  Fin (quarticCycleBlockPlan l.length).length

def quarticChunks {n : ℕ} (l : List (Fin n)) : List (List (Fin n)) :=
  ((quarticCycleBlockPlan l.length).map Prod.fst).splitLengths l

theorem quarticChunks_length {n : ℕ} (l : List (Fin n)) :
    (quarticChunks l).length = (quarticCycleBlockPlan l.length).length := by
  simp [quarticChunks]

def quarticChunk {n : ℕ} (l : List (Fin n)) (i : QuarticChunkIndex l) : List (Fin n) :=
  (quarticChunks l)[i.val]'(by simpa only [quarticChunks_length] using i.isLt)

def quarticChunkShape {n : ℕ} (l : List (Fin n)) (i : QuarticChunkIndex l) : ℕ × Bool :=
  (quarticCycleBlockPlan l.length)[i.val]

theorem quarticChunk_mem {n : ℕ} (l : List (Fin n)) (i : QuarticChunkIndex l) :
    quarticChunk l i ∈ quarticChunks l := List.getElem_mem _

theorem quarticChunks_flatten {n : ℕ} (l : List (Fin n))
    (hMin : 3 ≤ l.length) (hMax : l.length < 14) (hEleven : l.length ≠ 11)
    (hTwelve : l.length ≠ 12) : (quarticChunks l).flatten = l := by
  exact List.flatten_splitLengths _ _
    (le_of_eq ((quartic_cycle_block_plan_valid ⟨l.length,hMax⟩ hMin hEleven hTwelve).1).symm)

theorem quarticChunk_properties {n : ℕ} {G : SimpleGraph (Fin n)} (l : List (Fin n))
    (hMin : 3 ≤ l.length) (hMax : l.length < 14) (hEleven : l.length ≠ 11)
    (hTwelve : l.length ≠ 12) (hNodup : l.Nodup) (hCycle : followsCycle G l)
    (i : QuarticChunkIndex l) :
    let a := quarticChunk l i
    let b := quarticChunkShape l i
    a.Nodup ∧ a.length = b.1 ∧ b ∈ allowedQuarticShapes ∧
      followsPath G a ∧ (b.2 = true → followsCycle G a) := by
  let a := quarticChunk l i
  let b := quarticChunkShape l i
  have hValid := quartic_cycle_block_plan_valid ⟨l.length,hMax⟩ hMin hEleven hTwelve
  have hMemB : b ∈ quarticCycleBlockPlan l.length := List.getElem_mem _
  have hMemA : a ∈ quarticChunks l := quarticChunk_mem l i
  have hFlat := quarticChunks_flatten l hMin hMax hEleven hTwelve
  have hUnique : (quarticChunks l).flatten.Nodup := hFlat.symm ▸ hNodup
  have hLen : a.length = b.1 := by
    change ((quarticChunks l)[i.val]'(by simpa only [quarticChunks_length] using i.isLt)).length =
      (quarticCycleBlockPlan l.length)[i.val].1
    have hEq := List.splitLengths_length_getElem l ((quarticCycleBlockPlan l.length).map Prod.fst)
      (le_of_eq hValid.1) i.val (by simpa only [List.length_splitLengths,List.length_map] using i.isLt)
    simpa only [quarticChunks,List.getElem_map] using hEq
  refine ⟨(List.nodup_flatten.mp hUnique).1 a hMemA,hLen,(hValid.2 b hMemB).1,
    followsPath_of_mem_splitLengths (followsPath_of_followsCycle hCycle) _ a hMemA,?_⟩
  intro hTrue
  have hSingle := (hValid.2 b hMemB).2 hTrue
  have hChunks : (quarticChunks l).length = 1 := (quarticChunks_length l).trans hSingle
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hChunks
  have hap : a = p := by simpa [hp] using hMemA
  have hpl : p = l := by simpa [hp] using hFlat
  exact (congrArg (followsCycle G) (hap.trans hpl).symm).mp hCycle

#print axioms quarticChunk_properties

end WeissExecutableCount
