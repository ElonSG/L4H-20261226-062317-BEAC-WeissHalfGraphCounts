import WeissFastSubmaskTables
import WeissPackedRootDP
import WeissHalfBounds

open scoped Sym2

namespace WeissExecutableCount

def source8 : ℕ := 66428248

/-- A half test split into two strict bounds and an isomorphism to the witness. -/
inductive PackedSide where
  | below
  | above
  deriving DecidableEq

structure CountedBoundary where
  mask : ℕ
  weights : Array ℕ
  counts : Array ℕ
  valid : checkSubmaskTable 8 mask weights counts = true

def strictAt (boundary : CountedBoundary) (side : PackedSide) : Bool :=
  let C := boundary.counts[255]?.getD 0
  let A := 2 ^ (maskEdges 8 boundary.mask).card
  match side with
  | .below => decide (2*C < A)
  | .above => decide (A < 2*C)

theorem strictBelow (b : CountedBoundary) (h : strictAt b .below = true) :
    lessThanHalf (maskEdges 8 b.mask) := by
  have hc := checkSubmaskTable_correct 8 b.mask b.weights b.counts b.valid
  have ht : 2 * b.counts[255]?.getD 0 < 2 ^ (maskEdges 8 b.mask).card := of_decide_eq_true h
  change b.counts[255]?.getD 0 = _ at hc
  unfold lessThanHalf
  rwa [← hc]

theorem strictAbove (b : CountedBoundary) (h : strictAt b .above = true) :
    moreThanHalf (maskEdges 8 b.mask) := by
  have hc := checkSubmaskTable_correct 8 b.mask b.weights b.counts b.valid
  have ht : 2 ^ (maskEdges 8 b.mask).card < 2 * b.counts[255]?.getD 0 := of_decide_eq_true h
  change b.counts[255]?.getD 0 = _ at hc
  unfold moreThanHalf
  rwa [← hc]

end WeissExecutableCount

namespace WeissExecutableCount

private def decodeImage (n images : ℕ) (u : Fin n) : Fin n :=
  ⟨(images / n ^ u.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩

private def compareAdj (source target : Bool) : Option PackedSide → Prop
  | none => source = target
  | some .below => source = true → target = true
  | some .above => target = true → source = true

private instance (source target : Bool) (side : Option PackedSide) :
    Decidable (compareAdj source target side) := by
  cases side with
  | none => exact inferInstanceAs (Decidable (source = target))
  | some side =>
    cases side with
    | below => exact inferInstanceAs (Decidable (source = true → target = true))
    | above => exact inferInstanceAs (Decidable (target = true → source = true))

def compareMasks (n source target images : ℕ) (side : Option PackedSide) : Bool :=
  decide (∀ u v : Fin n, decodeImage n images u = decodeImage n images v → u = v) &&
  decide (∀ u v : Fin n, u.val < v.val →
    compareAdj (maskAdj source u v) (maskAdj target (decodeImage n images u) (decodeImage n images v)) side)

private theorem maskAdj_symmetric {n : ℕ} (mask : ℕ) (u v : Fin n) :
    maskAdj mask u v = maskAdj mask v u :=
  Bool.eq_iff_iff.mpr
    ((maskAdj_correct mask u v).trans (((graph (maskEdges n mask)).adj_comm u v).trans
      (maskAdj_correct mask v u).symm))

theorem compareMasks_sound {n source target images : ℕ} {side : Option PackedSide}
    (h : compareMasks n source target images side = true) :
    ∃ p : Equiv.Perm (Fin n), ∀ u v : Fin n,
      compareAdj (maskAdj source u v) (maskAdj target (p u) (p v)) side := by
  simp only [compareMasks, Bool.and_eq_true, decide_eq_true_eq] at h
  have hInj : Function.Injective (decodeImage n images) := fun u v he => h.1 u v he
  refine ⟨Equiv.ofBijective _ ⟨hInj,Finite.surjective_of_injective hInj⟩, ?_⟩
  intro u v
  change compareAdj (maskAdj source u v) (maskAdj target (decodeImage n images u) (decodeImage n images v)) side
  rcases lt_trichotomy u.val v.val with hLt | hEq | hGt
  · exact h.2 u v hLt
  · have he : u = v := Fin.ext hEq
    subst v
    cases side with
    | none => simp [compareAdj, maskAdj]
    | some side => cases side <;> simp [compareAdj, maskAdj]
  · rw [maskAdj_symmetric source u v, maskAdj_symmetric target (decodeImage n images u) (decodeImage n images v)]
    exact h.2 v u hGt

theorem compareMasks_iso {n source target images : ℕ}
    (h : compareMasks n source target images none = true) :
    weissIsomorphic (graph (maskEdges n source)) (graph (maskEdges n target)) := by
  obtain ⟨p,hp⟩ := compareMasks_sound h
  refine ⟨p,fun u v => ?_⟩
  rw [← maskAdj_correct, ← maskAdj_correct]
  exact iff_of_eq (congrArg (· = true) (hp u v))

theorem relabeled_loopless {n : ℕ} (mask : ℕ) (p : Equiv.Perm (Fin n)) :
    relabelEdges p (maskEdges n mask) ⊆ edges := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
  induction f using Sym2.inductionOn with
  | _ u v =>
    apply edges_iff.mpr
    change ¬ s(p u,p v).IsDiag
    have h := edges_iff.mp (maskEdges_loopless mask hf)
    simpa [p.injective.eq_iff] using h

theorem inclusionBelow {n source target : ℕ} (p : Equiv.Perm (Fin n))
    (h : ∀ u v, compareAdj (maskAdj source u v) (maskAdj target (p u) (p v)) (some .below)) :
    relabelEdges p (maskEdges n source) ⊆ maskEdges n target := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
  induction f using Sym2.inductionOn with
  | _ u v =>
    have hUV : u ≠ v := fun hEq => (edges_iff.mp (maskEdges_loopless source hf))
      (Sym2.mk_isDiag_iff.mpr hEq)
    exact ((maskAdj_correct target (p u) (p v)).mp
      (h u v ((maskAdj_correct source u v).mpr ⟨hf,hUV⟩))).1

theorem inclusionAbove {n source target : ℕ} (p : Equiv.Perm (Fin n))
    (h : ∀ u v, compareAdj (maskAdj source u v) (maskAdj target (p u) (p v)) (some .above)) :
    maskEdges n target ⊆ relabelEdges p (maskEdges n source) := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hUV : u ≠ v := fun hEq => (edges_iff.mp (maskEdges_loopless target he))
      (Sym2.mk_isDiag_iff.mpr hEq)
    have hAdj := (maskAdj_correct target u v).mpr (show (graph (maskEdges n target)).Adj u v from ⟨he,hUV⟩)
    have hh : maskAdj target (p (p.symm u)) (p (p.symm v)) = true := by simpa using hAdj
    have hs := (maskAdj_correct source (p.symm u) (p.symm v)).mp (h _ _ hh)
    refine Finset.mem_map.mpr ⟨s(p.symm u,p.symm v),hs.1,?_⟩
    change s(p (p.symm u),p (p.symm v)) = s(u,v)
    simp

theorem compareMasks_exclude {source images : ℕ} {b : CountedBoundary} {side : PackedSide}
    (hs : strictAt b side = true)
    (h : compareMasks 8 source b.mask images (some side) = true) :
    ¬ weissHalf (graph (maskEdges 8 source)) := by
  obtain ⟨p,hComp⟩ := compareMasks_sound h
  intro hg
  have hHalf := (WeissIsomorphism.weiss_half_isomorphism_invariant (graph_relabelEdges p _)).mp hg
  have hEdges := relabeled_loopless source p
  cases side with
  | below =>
    exact lessThanHalf_not_half (lessThanHalf_anti (inclusionBelow p hComp) (strictBelow b hs))
      (fun e he => edges_iff.mp (hEdges he)) hHalf
  | above =>
    exact moreThanHalf_not_half (moreThanHalf_mono (inclusionAbove p hComp) (strictAbove b hs))
      (fun e he => edges_iff.mp (hEdges he)) hHalf

#print axioms compareMasks_exclude

end WeissExecutableCount

namespace WeissExecutableCount

inductive PackedClass
  | witness (images : ℕ)
  | excluded (boundary : CountedBoundary) (side : PackedSide) (images : ℕ)

def checkPackedClass (candidate : ℕ) : PackedClass → Bool
  | .witness images => compareMasks 8 candidate source8 images none
  | .excluded b side images => strictAt b side && compareMasks 8 candidate b.mask images (some side)

theorem checkPackedClass_sound {candidate : ℕ} (row : PackedClass)
    (h : checkPackedClass candidate row = true) (hHalf : weissHalf (graph (maskEdges 8 candidate))) :
    weissIsomorphic (graph (maskEdges 8 candidate)) (graph (maskEdges 8 source8)) := by
  cases row with
  | witness images => exact compareMasks_iso h
  | excluded b side images =>
    simp only [checkPackedClass, Bool.and_eq_true] at h
    exact (compareMasks_exclude h.1 h.2 hHalf).elim

def checkClassPage (targets : Array ℕ) (rows : List PackedClass) : Bool :=
  targets.size == rows.length &&
    (targets.toList.zip rows).all fun (candidate,row) => checkPackedClass candidate row

theorem checkClassPage_sound {targets : Array ℕ} (rows : List PackedClass)
    (h : checkClassPage targets rows = true) {candidate : ℕ}
    (hMem : candidate ∈ targets.toList) (hHalf : weissHalf (graph (maskEdges 8 candidate))) :
    weissIsomorphic (graph (maskEdges 8 candidate)) (graph (maskEdges 8 source8)) := by
  simp only [checkClassPage, Bool.and_eq_true, beq_iff_eq] at h
  have hz : (targets.toList.zip rows).map Prod.fst = targets.toList :=
    List.map_fst_zip (by simpa using h.1.le)
  rw [← hz] at hMem
  obtain ⟨⟨m,row⟩,hm,he⟩ := List.mem_map.mp hMem
  change m = candidate at he
  subst m
  exact checkPackedClass_sound row (List.all_eq_true.mp h.2 _ hm) hHalf

theorem classify_packed {targets : PackedTargets}
    (hCover : coverGraphs (packedRepresentatives 8 targets))
    (hCheck : ∀ page ∈ targets.toList, ∃ rows, checkClassPage page rows = true)
    (hExample : weissHalf (graph (maskEdges 8 source8))) : weissClasses 8 1 := by
  refine ⟨fun _ => graph (maskEdges 8 source8),fun _ => hExample,
    fun i j _ => Subsingleton.elim i j,fun G hG => ?_⟩
  obtain ⟨E,he,hIso⟩ := hCover G
  obtain ⟨page,hP,hE⟩ := List.mem_flatMap.mp he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hE
  obtain ⟨rows,hRows⟩ := hCheck page hP
  have hG' := (WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp hG
  exact ⟨0,weissIso_trans hIso (checkClassPage_sound rows hRows hm hG')⟩

#print axioms classify_packed

end WeissExecutableCount
