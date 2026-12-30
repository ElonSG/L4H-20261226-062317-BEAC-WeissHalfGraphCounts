import WeissLabelConnectivity

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

def actualCount {n : ℕ} (C T : Finset (Sym2 (Fin n))) : ℕ :=
  (C.powerset.filter fun F => (graph (F ∪ T)).Connected).card

def branchCount {n : ℕ} (L : Labels n) : List (Fin n × Fin n) → ℕ
  | [] => if labelsConnected L then 1 else 0
  | (u,v) :: rest =>
    let a := branchCount L rest
    if label L u = label L v then 2 * a else a + branchCount (merges L u v) rest

def asEdges {n : ℕ} (pairs : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (pairs.map fun (u,v) => s(u,v)).toFinset

private theorem actualCount_singleton {n : ℕ} (T : Finset (Sym2 (Fin n))) :
    actualCount ∅ T = if (graph T).Connected then 1 else 0 := by
  rw [actualCount, Finset.powerset_empty]
  by_cases h : (graph T).Connected <;> simp [Finset.filter_singleton, h]

private theorem branchCount_insert {n : ℕ} (C T : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n))
    (he : e ∉ C) :
    actualCount (insert e C) T = actualCount C T + actualCount C (insert e T) := by
  rw [actualCount, Finset.powerset_insert, Finset.filter_union]
  let P := C.powerset
  let R := P.filter fun F => (graph (F ∪ T)).Connected
  let S := P.filter fun F => (graph (F ∪ insert e T)).Connected
  have hmissing (F : Finset (Sym2 (Fin n))) (hF : F ∈ P) : e ∉ F :=
    fun h => he (Finset.mem_powerset.mp hF h)
  have hImage : ((P.image (insert e)).filter fun F => (graph (F ∪ T)).Connected) =
      S.image (insert e) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_image, S]
    constructor
    · rintro ⟨⟨K,hK,rfl⟩,h⟩
      exact ⟨K, ⟨hK, by simpa [Finset.insert_union, Finset.union_insert] using h⟩, rfl⟩
    · rintro ⟨K, ⟨hK,h⟩,rfl⟩
      exact ⟨⟨K,hK,rfl⟩,by simpa [Finset.insert_union, Finset.union_insert] using h⟩
  have hDisj : Disjoint R (S.image (insert e)) := by
    apply Finset.disjoint_left.mpr
    intro F hF hG
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hG
    exact hmissing _ (Finset.mem_filter.mp hF).1 (Finset.mem_insert_self _ _)
  have hCard : (S.image (insert e)).card = S.card := by
    apply Finset.card_image_of_injOn
    intro A hA B hB hEq
    have hh := congrArg (fun K : Finset (Sym2 (Fin n)) => K.erase e) hEq
    simpa [Finset.erase_insert, hmissing A (Finset.mem_filter.mp hA).1,
      hmissing B (Finset.mem_filter.mp hB).1] using hh
  change (R ∪ (Finset.filter _ (P.image (insert e)))).card = R.card + S.card
  rw [hImage, Finset.card_union_of_disjoint hDisj, hCard]

theorem branchCount_correct {n : ℕ} (L : Labels n) (T : Finset (Sym2 (Fin n)))
    (hL : labelsAgree L T) (pairs : List (Fin n × Fin n))
    (hNodup : (pairs.map fun (u,v) => s(u,v)).Nodup) :
    branchCount L pairs = actualCount (asEdges pairs) T := by
  induction pairs generalizing L T with
  | nil =>
    simp only [branchCount, asEdges, List.map_nil, List.toFinset_nil, actualCount_singleton,
      labelsConnected_iff L T hL]
  | cons p pairs ih =>
    obtain ⟨u,v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hNodup
    have he : s(u,v) ∉ asEdges pairs := by simpa [asEdges] using hNodup.1
    simp only [branchCount, asEdges, List.map_cons, List.toFinset_cons]
    change _ = actualCount (insert s(u,v) (asEdges pairs)) T
    rw [branchCount_insert _ T _ he]
    have hMerge := merges_agree L T u v hL
    have hA := ih L T hL hNodup.2
    have hB := ih (merges L u v) (insert s(u,v) T) hMerge hNodup.2
    split_ifs with h
    · rw [merges_eq_of_label_eq L u v h] at hB
      omega
    · rw [hA, hB]

def exactCount {n : ℕ} (pairs : List (Fin n × Fin n)) : ℕ :=
  branchCount (Vector.ofFn id) pairs

theorem exactCount_eq {n : ℕ} (pairs : List (Fin n × Fin n))
    (hNodup : (pairs.map fun (u,v) => s(u,v)).Nodup) :
    exactCount pairs = connectedCount (asEdges pairs) := by
  rw [exactCount, branchCount_correct _ ∅ initial_agrees _ hNodup]
  simp only [actualCount, Finset.union_empty, connectedCount, connectedSubsets]

#print axioms exactCount_eq

end WeissExecutableCount
