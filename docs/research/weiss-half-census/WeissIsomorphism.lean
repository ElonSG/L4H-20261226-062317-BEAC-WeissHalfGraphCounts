import Target
import Mathlib

open SimpleGraph

namespace WeissIsomorphism

private theorem relabel_cancel {n : ℕ} (e : Fin n ≃ Fin n) (G : SimpleGraph (Fin n)) :
    (G.comap e.symm).comap e = G := by
  ext u v
  simp

private def relabelEquiv {n : ℕ} (e : Fin n ≃ Fin n) :
    SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) where
  toFun G := G.comap e.symm
  invFun G := G.comap e
  left_inv := relabel_cancel e
  right_inv := relabel_cancel e.symm

private theorem relabel_le {n : ℕ} (e : Fin n ≃ Fin n) (G H : SimpleGraph (Fin n)) :
    G.comap e.symm ≤ H.comap e.symm ↔ G ≤ H := by
  constructor
  · intro h u v huv
    have h' := @h (e u) (e v)
    simpa using h' (by simpa using huv)
  · exact fun h _ _ hz => h hz

private theorem relabel_count {n : ℕ} (e : Fin n ≃ Fin n) (G : SimpleGraph (Fin n))
    (predicate : SimpleGraph (Fin n) → Prop)
    (hInv : ∀ H : SimpleGraph (Fin n), predicate (H.comap e.symm) ↔ predicate H) :
    ({H | H ≤ G ∧ predicate H} : Set (SimpleGraph (Fin n))).ncard =
      ({H | H ≤ G.comap e.symm ∧ predicate H} : Set (SimpleGraph (Fin n))).ncard := by
  apply Set.BijOn.ncard_eq (f := relabelEquiv e)
  refine ⟨?_, (relabelEquiv e).injective.injOn, ?_⟩
  · intro H hH
    exact ⟨(relabel_le e H G).mpr hH.1, (hInv H).mpr hH.2⟩
  · intro H hH
    let K := (relabelEquiv e).symm H
    have he : K.comap e.symm = H := (relabelEquiv e).apply_symm_apply H
    refine ⟨K, ⟨(relabel_le e K G).mp ?_, (hInv K).mp ?_⟩, he⟩
    · rw [he]
      exact hH.1
    · rw [he]
      exact hH.2

theorem weiss_half_isomorphism_invariant {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hIso : weissIsomorphic G H) :
    weissHalf G ↔ weissHalf H := by
  obtain ⟨e, he⟩ := hIso
  have hTransport : G.comap e.symm = H := by
    ext u v
    simpa using he (e.symm u) (e.symm v)
  have hAll := relabel_count e G (fun _ => True) (fun _ => Iff.rfl)
  have hConnected := relabel_count e G SimpleGraph.Connected
    (fun K => (SimpleGraph.Iso.comap e.symm K).connected_iff)
  have hAll' : (weissSpanning G).ncard = (weissSpanning H).ncard := by
    simpa [weissSpanning, hTransport] using hAll
  have hConnected' : (weissConnectedSpanning G).ncard = (weissConnectedSpanning H).ncard := by
    simpa only [weissConnectedSpanning, hTransport] using hConnected
  unfold weissHalf
  rw [hConnected', hAll']

end WeissIsomorphism

#print axioms WeissIsomorphism.weiss_half_isomorphism_invariant
