import WeissFastConnectivity
import WeissIsoCompute
import WeissIsomorphism
import WeissVertexExtension

open SimpleGraph
open scoped Sym2

namespace WeissExecutableCount

abbrev EdgeSets (n : ℕ) := List (Finset (Sym2 (Fin n)))

def coverGraphs {n : ℕ} (R : EdgeSets n) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ E ∈ R, weissIsomorphic G (graph E)

private def oldEdges (n : ℕ) : Sym2 (Fin n) ↪ Sym2 (Fin (n+1)) :=
  ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective n)⟩

def extendEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) (N : Finset (Fin n)) :
    Finset (Sym2 (Fin (n+1))) :=
  E.map (oldEdges n) ∪ N.image (fun u => s(u.castSucc, Fin.last n))

private theorem extend_old_mem {n : ℕ} (E : Finset (Sym2 (Fin n))) (N : Finset (Fin n))
    (u v : Fin n) : s(u.castSucc, v.castSucc) ∈ extendEdges E N ↔ s(u,v) ∈ E := by
  have hOld : s(u.castSucc, v.castSucc) ∈ E.map (oldEdges n) ↔ s(u,v) ∈ E :=
    Finset.mem_map' (f := oldEdges n) (s := E) (a := s(u,v))
  rw [extendEdges, Finset.mem_union, hOld, or_iff_left]
  rintro h
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
  simp [Fin.castSucc_ne_last, eq_comm (a := Fin.last n)] at hw

private theorem extend_new_mem {n : ℕ} (E : Finset (Sym2 (Fin n))) (N : Finset (Fin n))
    (u : Fin n) : s(u.castSucc, Fin.last n) ∈ extendEdges E N ↔ u ∈ N := by
  rw [extendEdges, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hOld | ⟨w, hw, he⟩)
    · obtain ⟨e, _, he⟩ := Finset.mem_map.mp hOld
      induction e using Sym2.inductionOn with
      | _ a b =>
        change s(a.castSucc,b.castSucc) = s(u.castSucc,Fin.last n) at he
        simp [Fin.castSucc_ne_last] at he
    · have he' : w.castSucc = u.castSucc := by
        simpa [Sym2.eq_iff, Fin.castSucc_ne_last] using he
      exact (Fin.castSucc_injective n he') ▸ hw
  · intro hu
    exact Or.inr ⟨u, hu, rfl⟩

theorem extendEdges_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) (N : Finset (Fin n)) :
    graph (extendEdges E N) = WeissVertexExtension.extend (graph E) (· ∈ N) := by
  ext i j
  rcases Fin.eq_castSucc_or_eq_last i with (⟨u, rfl⟩ | rfl) <;>
    rcases Fin.eq_castSucc_or_eq_last j with (⟨v, rfl⟩ | rfl)
  · simp [graph, fromEdgeSet_adj, WeissVertexExtension.extend, WeissVertexExtension.adj,
      Fin.castSucc_ne_last, extend_old_mem, (Fin.castSucc_injective n).ne_iff]
  · simp [graph, fromEdgeSet_adj, WeissVertexExtension.extend, WeissVertexExtension.adj,
      Fin.castSucc_ne_last, extend_new_mem]
  · rw [(graph (extendEdges E N)).adj_comm]
    simp [graph, fromEdgeSet_adj, WeissVertexExtension.extend, WeissVertexExtension.adj,
      Fin.castSucc_ne_last, extend_new_mem]
  · simp

private def imageVertex {n : ℕ} (images : List (Fin n)) (u : Fin n) : Fin n :=
  images[u.val]?.getD u

def checkIso {n : ℕ} (E F : Finset (Sym2 (Fin n))) (images : List (Fin n)) : Bool :=
  decide (∀ u v, imageVertex images u = imageVertex images v → u = v) &&
  decide (∀ u v, (graph E).Adj u v ↔ (graph F).Adj (imageVertex images u) (imageVertex images v))

theorem checkIso_sound {n : ℕ} (E F : Finset (Sym2 (Fin n))) (images : List (Fin n))
    (h : checkIso E F images = true) : weissIsomorphic (graph E) (graph F) := by
  rw [checkIso, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have hInj : Function.Injective (imageVertex images) := fun u v he => h.1 u v he
  exact ⟨Equiv.ofBijective _ ⟨hInj, Finite.surjective_of_injective hInj⟩, h.2⟩

structure ExtensionRow (n : ℕ) where
  neighbors : List (Fin n)
  index : ℕ
  images : List (Fin (n+1))

def checkRow {n : ℕ} (E : Finset (Sym2 (Fin n))) (R : EdgeSets (n+1)) (N : Finset (Fin n))
    (row : ExtensionRow n) : Bool :=
  decide (row.neighbors.toFinset = N) &&
    match R[row.index]? with
    | none => false
    | some F => checkIso (extendEdges E N) F row.images

def checkExtensions {n : ℕ} (E : Finset (Sym2 (Fin n))) (R : EdgeSets (n+1))
    (rows : List (ExtensionRow n)) : Bool :=
  decide (∀ N : (Finset.univ : Finset (Fin n)).powerset, rows.any (checkRow E R N.val) = true)

theorem checkExtensions_sound {n : ℕ} (E : Finset (Sym2 (Fin n))) (R : EdgeSets (n+1))
    (rows : List (ExtensionRow n)) (h : checkExtensions E R rows = true) (N : Finset (Fin n)) :
    ∃ F ∈ R, weissIsomorphic (graph (extendEdges E N)) (graph F) := by
  have ha := (of_decide_eq_true h) ⟨N, by simp⟩
  obtain ⟨row, _, hr⟩ := List.any_eq_true.mp ha
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hr
  revert hr
  cases hRow : R[row.index]? with
  | none => simp
  | some F =>
    intro hCheck
    exact ⟨F, List.mem_of_getElem? hRow, checkIso_sound _ _ _ hCheck.2⟩

theorem cover_next {n : ℕ} (old : EdgeSets n) (new : EdgeSets (n+1))
    (hOld : coverGraphs old)
    (hNew : ∀ E ∈ old, ∀ N : Finset (Fin n), ∃ F ∈ new,
      weissIsomorphic (graph (extendEdges E N)) (graph F)) : coverGraphs new := by
  classical
  intro G
  obtain ⟨E, he, hIso⟩ := hOld (G.comap Fin.castSucc)
  let neighbors := fun i : Fin n => G.Adj i.castSucc (Fin.last n)
  obtain ⟨neighbors', hLift⟩ := WeissVertexExtension.extend_isomorphic hIso neighbors
  rw [WeissVertexExtension.extend_restriction] at hLift
  let N : Finset (Fin n) := Finset.univ.filter neighbors'
  have hP : (· ∈ N) = neighbors' := by funext i; simp [N]
  obtain ⟨F, hf, hF⟩ := hNew E he N
  rw [extendEdges_eq, hP] at hF
  exact ⟨F, hf, weissIso_trans hLift hF⟩

theorem no_halves_of_list_cover {n : ℕ} (R : EdgeSets n)
    (hCover : coverGraphs R)
    (hEdges : R.all (fun E => decide (E ⊆ edges)) = true)
    (hHalf : R.all (fun E => !halfFast E) = true) : weissClasses n 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro G hG
  obtain ⟨E, he, hIso⟩ := hCover G
  have hE := of_decide_eq_true (List.all_eq_true.mp hEdges E he)
  have hF := (WeissIsomorphism.weiss_half_isomorphism_invariant hIso).mp hG
  have hTrue := (half_iff E (fun e h => edges_iff.mp (hE h))).mpr hF
  have hFalse := List.all_eq_true.mp hHalf E he
  rw [← halfFast_eq] at hTrue
  simp [hTrue] at hFalse

#print axioms cover_next
#print axioms no_halves_of_list_cover

end WeissExecutableCount
