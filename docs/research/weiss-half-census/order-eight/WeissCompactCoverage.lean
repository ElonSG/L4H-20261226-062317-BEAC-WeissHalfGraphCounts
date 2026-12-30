import WeissExtensionCertificate
import WeissBranchCount

open scoped Sym2

namespace WeissExecutableCount

def maskEdges (n : ℕ) (mask : ℕ) : Finset (Sym2 (Fin n)) :=
  asEdges ((List.finRange n).flatMap fun v =>
    (List.finRange n).filterMap fun u =>
      let b := v.val * (v.val - 1) / 2 + u.val
      if u.val < v.val ∧ mask.testBit b = true then some (u,v) else none)

abbrev PackedTargets := Array (Array ℕ)

structure PackedRow where
  page : ℕ
  offset : ℕ
  images : ℕ

private def decodeImages (n value : ℕ) : List (Fin n) :=
  (List.finRange n).map fun u => ⟨(value / n ^ u.val) % n,
    Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩

def packedRepresentatives (n : ℕ) (targets : PackedTargets) :
    List (Finset (Sym2 (Fin n))) :=
  targets.toList.flatMap fun page => page.toList.map (maskEdges n)

def checkPackedRow {n : ℕ} (E : Finset (Sym2 (Fin n))) (targets : PackedTargets)
    (N : Finset (Fin n)) (row : PackedRow) : Bool :=
  match targets[row.page]?.bind (fun page => page[row.offset]?) with
  | none => false
  | some mask => checkIso (extendEdges E N) (maskEdges (n+1) mask)
      (decodeImages (n+1) row.images)

theorem checkPackedRow_sound {n : ℕ} (E : Finset (Sym2 (Fin n))) (targets : PackedTargets)
    (N : Finset (Fin n)) (row : PackedRow) (h : checkPackedRow E targets N row = true) :
    ∃ F ∈ packedRepresentatives (n+1) targets,
      weissIsomorphic (graph (extendEdges E N)) (graph F) := by
  unfold checkPackedRow at h
  split at h
  · simp at h
  · rename_i mask hMask
    have hHas : ∃ page, targets[row.page]? = some page ∧ page[row.offset]? = some mask := by
      simpa [Option.bind_eq_some_iff] using hMask
    obtain ⟨page, hPage, hOffset⟩ := hHas
    have hp : page ∈ targets.toList := by
      simpa using (Array.mem_of_getElem? hPage)
    have hm : mask ∈ page.toList := by
      simpa using (Array.mem_of_getElem? hOffset)
    exact ⟨maskEdges _ mask, List.mem_flatMap.mpr
      ⟨page,hp,List.mem_map.mpr ⟨mask,hm,rfl⟩⟩, checkIso_sound _ _ _ h⟩

private def subsetsList {α : Type} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a :: rest =>
    let smaller := subsetsList rest
    smaller ++ smaller.map (insert a)

private theorem mem_subsetsList {α : Type} [DecidableEq α] (L : List α) (S : Finset α) :
    S ∈ subsetsList L ↔ S ⊆ L.toFinset := by
  induction L generalizing S with
  | nil => simp [subsetsList]
  | cons a rest ih =>
    simp only [subsetsList, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨T,h,rfl⟩)
      · exact h.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert _ h
    · intro h
      by_cases ha : a ∈ S
      · refine Or.inr ⟨S.erase a, ?_, Finset.insert_erase ha⟩
        intro x hx
        exact (Finset.mem_insert.mp (h (Finset.mem_erase.mp hx).2)).resolve_left
          (Finset.mem_erase.mp hx).1
      · exact Or.inl fun x hx =>
          (Finset.mem_insert.mp (h hx)).resolve_left (fun he => ha (he ▸ hx))

private def orderedNeighborhoods (n : ℕ) : List (Finset (Fin n)) :=
  subsetsList (List.finRange n).reverse

def checkPackedExtensions {n : ℕ} (E : Finset (Sym2 (Fin n))) (targets : PackedTargets)
    (rows : List PackedRow) : Bool :=
  (orderedNeighborhoods n).length == rows.length &&
    ((orderedNeighborhoods n).zip rows).all fun (N,row) => checkPackedRow E targets N row

theorem checkPackedExtensions_sound {n : ℕ} (E : Finset (Sym2 (Fin n))) (targets : PackedTargets)
    (rows : List PackedRow) (h : checkPackedExtensions E targets rows = true)
    (N : Finset (Fin n)) :
    ∃ F ∈ packedRepresentatives (n+1) targets,
      weissIsomorphic (graph (extendEdges E N)) (graph F) := by
  simp only [checkPackedExtensions, Bool.and_eq_true, beq_iff_eq] at h
  have hMem : N ∈ orderedNeighborhoods n := (mem_subsetsList _ _).mpr (by simp)
  have hz : ((orderedNeighborhoods n).zip rows).map Prod.fst = orderedNeighborhoods n :=
    List.map_fst_zip h.1.le
  rw [← hz] at hMem
  obtain ⟨⟨N',row⟩, hRow, hEq⟩ := List.mem_map.mp hMem
  change N' = N at hEq
  subst N'
  exact checkPackedRow_sound E targets N row (List.all_eq_true.mp h.2 _ hRow)

#print axioms checkPackedExtensions_sound

end WeissExecutableCount
