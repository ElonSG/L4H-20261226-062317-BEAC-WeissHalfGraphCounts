import WeissCompactCoverage
import WeissMaskSubsets

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

private def edgeIndex (u v : ℕ) : ℕ := v * (v - 1) / 2 + u

def maskAdj {n : ℕ} (mask : ℕ) (u v : Fin n) : Bool :=
  if u.val < v.val then mask.testBit (edgeIndex u.val v.val)
  else if v.val < u.val then mask.testBit (edgeIndex v.val u.val)
  else false

private theorem maskEdges_pair {n : ℕ} (mask : ℕ) {u v : Fin n} (h : u.val < v.val) :
    s(u,v) ∈ maskEdges n mask ↔ mask.testBit (edgeIndex u.val v.val) = true := by
  unfold maskEdges asEdges edgeIndex
  simp only [List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨⟨a,b⟩,⟨z,w,hw⟩,he⟩
    split at hw
    · rename_i hTest
      have hab : w = a ∧ z = b := Prod.mk.injEq .. |>.mp (Option.some.inj hw)
      obtain ⟨rfl,rfl⟩ := hab
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hTest.2
      · exact (Nat.lt_asymm h hTest.1).elim
    · contradiction
  · intro hBit
    exact ⟨(u,v),⟨v,u,by simp [h,hBit]⟩,rfl⟩

theorem maskAdj_correct {n : ℕ} (mask : ℕ) (u v : Fin n) :
    maskAdj mask u v = true ↔ (graph (maskEdges n mask)).Adj u v := by
  unfold maskAdj
  by_cases h : u.val < v.val
  · rw [ite_eq_left h]
    exact (maskEdges_pair mask h).symm.trans
      ⟨fun he => ⟨he, fun hEq => (Nat.lt_irrefl u.val) (hEq ▸ h)⟩, And.left⟩
  · rw [ite_eq_right h]
    by_cases h' : v.val < u.val
    · rw [ite_eq_left h', (graph (maskEdges n mask)).adj_comm]
      exact (maskEdges_pair mask h').symm.trans
        ⟨fun he => ⟨he, fun hEq => (Nat.lt_irrefl v.val) (hEq ▸ h')⟩, And.left⟩
    · rw [ite_eq_right h']
      have hEq : u = v := Fin.ext (by omega)
      subst v
      simp

private def packedImage (n images : ℕ) (u : Fin n) : Fin n :=
  ⟨(images / n ^ u.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩

def extensionMaskAdj {n : ℕ} (base neighbors : ℕ) (u v : Fin (n+1)) : Bool :=
  if hu : u = Fin.last n then
    if hv : v = Fin.last n then false else neighbors.testBit (v.castPred hv).val
  else
    if hv : v = Fin.last n then neighbors.testBit (u.castPred hu).val
    else maskAdj base (u.castPred hu) (v.castPred hv)

private def neighborhood {n : ℕ} (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => m.testBit v.val

theorem extensionMaskAdj_correct {n : ℕ} (base neighbors : ℕ) (u v : Fin (n+1)) :
    extensionMaskAdj base neighbors u v = true ↔
      (graph (extendEdges (maskEdges n base) (neighborhood neighbors))).Adj u v := by
  rw [extendEdges_eq]
  by_cases hu : u = Fin.last n <;> by_cases hv : v = Fin.last n
  all_goals simp [extensionMaskAdj, WeissVertexExtension.extend, WeissVertexExtension.adj,
    hu,hv,neighborhood,maskAdj_correct]

def checkBitIso {n : ℕ} (base neighbors target images : ℕ) : Bool :=
  decide (∀ u v : Fin (n+1), packedImage (n+1) images u = packedImage (n+1) images v → u = v) &&
  decide (∀ u v : Fin (n+1), u.val < v.val →
    extensionMaskAdj base neighbors u v =
      maskAdj target (packedImage (n+1) images u) (packedImage (n+1) images v))

theorem checkBitIso_sound {n : ℕ} (base neighbors target images : ℕ)
    (h : checkBitIso (n := n) base neighbors target images = true) :
    weissIsomorphic (graph (extendEdges (maskEdges n base) (neighborhood neighbors)))
       (graph (maskEdges (n+1) target)) := by
  simp only [checkBitIso, Bool.and_eq_true, decide_eq_true_eq] at h
  have hInj : Function.Injective (packedImage (n+1) images) := fun u v hEq => h.1 u v hEq
  let p : Equiv.Perm (Fin (n+1)) :=
    Equiv.ofBijective _ ⟨hInj, Finite.surjective_of_injective hInj⟩
  have hLt (u v : Fin (n+1)) (hUV : u.val < v.val) :
      (graph (extendEdges (maskEdges n base) (neighborhood neighbors))).Adj u v ↔
        (graph (maskEdges (n+1) target)).Adj (p u) (p v) := by
    have hh := h.2 u v hUV
    rw [← extensionMaskAdj_correct, ← maskAdj_correct]
    exact iff_of_eq (congrArg (· = true) hh)
  refine ⟨p, fun u v => ?_⟩
  rcases lt_trichotomy u.val v.val with hUV|hEq|hVU
  · exact hLt u v hUV
  · have hEq' : u = v := Fin.ext hEq
    subst v
    simp
  · exact ((graph _).adj_comm _ _).trans ((hLt v u hVU).trans ((graph _).adj_comm _ _))

def checkBitPackedRow (n base neighbors : ℕ) (targets : PackedTargets) (row : PackedRow) : Bool :=
  match targets[row.page]?.bind (fun page => page[row.offset]?) with
  | none => false
  | some mask => checkBitIso (n := n) base neighbors mask row.images

def checkBitPackedExtensions (n base : ℕ) (targets : PackedTargets) (rows : List PackedRow) : Bool :=
  rows.length == 2^n &&
  ((List.range (2^n)).zip rows).all fun (neighbors,row) =>
    checkBitPackedRow n base neighbors targets row

theorem checkBitPackedExtensions_sound {n base : ℕ} (targets : PackedTargets) (rows : List PackedRow)
    (h : checkBitPackedExtensions n base targets rows = true) (N : Finset (Fin n)) :
    ∃ F ∈ packedRepresentatives (n+1) targets,
      weissIsomorphic (graph (extendEdges (maskEdges n base) N)) (graph F) := by
  simp only [checkBitPackedExtensions, Bool.and_eq_true, beq_iff_eq] at h
  let m := packVertices N
  have hN : neighborhood m = N := decode_pack N
  have hm : m ∈ List.range (2^n) := List.mem_range.mpr (pack_lt N)
  have hz : ((List.range (2^n)).zip rows).map Prod.fst = List.range (2^n) :=
    List.map_fst_zip (by simp [h.1])
  rw [← hz] at hm
  obtain ⟨⟨x,row⟩,hIn,he⟩ := List.mem_map.mp hm
  change x = m at he
  subst x
  have hr := List.all_eq_true.mp h.2 (m,row) hIn
  simp only [checkBitPackedRow] at hr
  split at hr
  · simp at hr
  · rename_i mask hMask
    obtain ⟨page,hPage,hOffset⟩ : ∃ page, targets[row.page]? = some page ∧
        page[row.offset]? = some mask := by simpa [Option.bind_eq_some_iff] using hMask
    have hp : page ∈ targets.toList := by simpa using Array.mem_of_getElem? hPage
    have hf : mask ∈ page.toList := by simpa using Array.mem_of_getElem? hOffset
    rw [← hN]
    exact ⟨maskEdges _ mask, List.mem_flatMap.mpr
      ⟨page,hp,List.mem_map.mpr ⟨mask,hf,rfl⟩⟩, checkBitIso_sound _ _ _ _ hr⟩

#print axioms checkBitIso_sound
#print axioms checkBitPackedExtensions_sound

end WeissExecutableCount
