import WeissHalfBounds
import WeissBranchCount
import WeissOrderSevenWitness
import WeissExtensionCertificate

open scoped Sym2

namespace WeissExecutableCount

inductive Side where
  | below
  | above
  deriving DecidableEq

def boundaryTest {n : ℕ} (pairs : List (Fin n × Fin n)) (side : Side) : Bool :=
  decide ((pairs.map fun (u,v) => s(u,v)).Nodup) &&
    match side with
    | .below => decide (2 * exactCount pairs < 2 ^ (asEdges pairs).card)
    | .above => decide (2 ^ (asEdges pairs).card < 2 * exactCount pairs)

theorem below_sound {n : ℕ} (pairs : List (Fin n × Fin n))
    (h : boundaryTest pairs .below = true) : lessThanHalf (asEdges pairs) := by
  simp only [boundaryTest, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa only [lessThanHalf, exactCount_eq pairs h.1] using h.2

theorem above_sound {n : ℕ} (pairs : List (Fin n × Fin n))
    (h : boundaryTest pairs .above = true) : moreThanHalf (asEdges pairs) := by
  simp only [boundaryTest, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa only [moreThanHalf, exactCount_eq pairs h.1] using h.2

structure BoundaryCertificate (n : ℕ) where
  pairs : List (Fin n × Fin n)
  side : Side
  valid : boundaryTest pairs side = true

structure BoundsCertificate (n : ℕ) where
  boundary : BoundaryCertificate n
  images : List (Fin n)

private def imageVertex {n : ℕ} (images : List (Fin n)) (u : Fin n) : Fin n :=
  images[u.val]?.getD u

def checkBound {n : ℕ} (E : Finset (Sym2 (Fin n))) (row : BoundsCertificate n) : Bool :=
  let F := asEdges row.boundary.pairs
  let mapEdge := Sym2.map (imageVertex row.images)
  let E' := E.image mapEdge
  decide (∀ u v, imageVertex row.images u = imageVertex row.images v → u = v) &&
  (match row.boundary.side with
   | .below => decide (E' ⊆ F)
   | .above => decide (F ⊆ E'))

theorem checkBound_sound {n : ℕ} (E : Finset (Sym2 (Fin n))) (row : BoundsCertificate n)
    (h : checkBound E row = true) (hE : E ⊆ edges) : ¬ weissHalf (graph E) := by
  simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at h
  have hInj : Function.Injective (imageVertex row.images) := fun u v he => h.1 u v he
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective _ ⟨hInj, Finite.surjective_of_injective hInj⟩
  have hRel : relabelEdges p E = E.image (Sym2.map (imageVertex row.images)) := by
    ext e
    simp [relabelEdges, p]
    rfl
  have hd : ∀ e ∈ relabelEdges p E, ¬ e.IsDiag := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    induction f using Sym2.inductionOn with
    | _ u v =>
      change ¬ s(p u,p v).IsDiag
      have h' := edges_iff.mp (hE hf)
      simpa [p.injective.eq_iff] using h'
  intro hg
  have hall := (WeissIsomorphism.weiss_half_isomorphism_invariant (graph_relabelEdges p E)).mp hg
  obtain ⟨⟨P,side,hValid⟩,images⟩ := row
  cases side
  · have hSub : relabelEdges p E ⊆ asEdges P := by
      rw [hRel]
      exact of_decide_eq_true h.2
    exact lessThanHalf_not_half (lessThanHalf_anti hSub (below_sound P hValid)) hd hall
  · have hSub : asEdges P ⊆ relabelEdges p E := by
      rw [hRel]
      exact of_decide_eq_true h.2
    exact moreThanHalf_not_half (moreThanHalf_mono hSub (above_sound P hValid)) hd hall

inductive ClassificationRow where
  | eqExample (images : List (Fin 7))
  | excluded (row : BoundsCertificate 7)

def checkClassification (E : Finset (Sym2 (Fin 7))) : ClassificationRow → Bool
  | .eqExample images => checkIso E example7 images
  | .excluded row => checkBound E row

theorem checkClassification_sound (E : Finset (Sym2 (Fin 7))) (e : ClassificationRow)
    (he : checkClassification E e = true) (hE : E ⊆ edges)
    (h : weissHalf (graph E)) : weissIsomorphic (graph E) (graph example7) := by
  cases e with
  | eqExample images => exact checkIso_sound _ _ _ he
  | excluded row => exact (checkBound_sound E row he hE h).elim

def checked (row : Finset (Sym2 (Fin 7)) × ClassificationRow) : Bool :=
  decide (row.1 ⊆ edges) && checkClassification row.1 row.2

theorem seven_classes_of_certificates
    (rows : List (Finset (Sym2 (Fin 7)) × ClassificationRow))
    (hCover : coverGraphs (rows.map Prod.fst))
    (hExample : weissHalf (graph example7))
    (hCheck : rows.all checked = true) : weissClasses 7 1 := by
  refine ⟨fun _ => graph example7, fun _ => hExample, fun i j _ => Subsingleton.elim i j, ?_⟩
  intro G hG
  obtain ⟨E, hE, hIso⟩ := hCover G
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hE
  have h := List.all_eq_true.mp hCheck row hRow
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  have hHalf := (WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp hG
  exact ⟨0, weissIso_trans hIso (checkClassification_sound _ _ h.2 h.1 hHalf)⟩

#print axioms checkClassification_sound

end WeissExecutableCount
