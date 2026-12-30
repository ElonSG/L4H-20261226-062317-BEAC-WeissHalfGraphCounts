import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open SimpleGraph

namespace WeissExecutableCount

def interfaceGraph {V : Type*} (G : SimpleGraph V) (T : Set V) : SimpleGraph T :=
  SimpleGraph.fromRel fun u v : T => G.Reachable u v

theorem interfaceGraph_adj_iff {V : Type*} {G : SimpleGraph V} {T : Set V} (u v : T) :
    (interfaceGraph G T).Adj u v ↔ u ≠ v ∧ G.Reachable u v := by
  simp only [interfaceGraph,SimpleGraph.fromRel_adj]
  exact and_congr_right (fun _ => or_iff_left_of_imp SimpleGraph.Reachable.symm)

private theorem reach_interface_along_walk {V : Type*} (G H : SimpleGraph V) (A B : Set V)
    (hG : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ u v, H.Adj u v → u ∈ B ∧ v ∈ B)
    {x t : V} (hx : x ∈ A) (ht : t ∈ A ∩ B) (hWalk : (G ⊔ H).Walk x t) :
    ∃ y : (A ∩ B : Set V), G.Reachable x y := by
  induction hWalk with
  | nil => exact ⟨⟨_,ht⟩,SimpleGraph.Reachable.rfl⟩
  | @cons u v _ edge tail ih =>
    rcases (show G.Adj u v ∨ H.Adj u v from edge) with hInG | hInH
    · obtain ⟨y,hy⟩ := ih (hG u v hInG).2 ht
      exact ⟨y,hInG.reachable.trans hy⟩
    · exact ⟨⟨u,hx,(hH u v hInH).1⟩,SimpleGraph.Reachable.rfl⟩

/-- The union is connected exactly when both pieces reach the shared vertices
and their two reachability relations generate one class on the interface. -/
theorem connected_sup_iff_interface {V : Type*} (G H : SimpleGraph V) (A B : Set V)
    (hCover : ∀ v, v ∈ A ∨ v ∈ B)
    (hG : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ u v, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hMeet : (A ∩ B).Nonempty) :
    (G ⊔ H).Connected ↔
      (∀ u ∈ A, ∃ a : (A ∩ B : Set V), G.Reachable u a) ∧
      (∀ v ∈ B, ∃ b : (A ∩ B : Set V), H.Reachable v b) ∧
      (∀ x y : (A ∩ B : Set V),
        Relation.ReflTransGen (fun u v : (A ∩ B : Set V) =>
          G.Reachable u v ∨ H.Reachable u v) x y) := by
  classical
  let T := (A ∩ B : Set V)
  let relation (a b : T) := G.Reachable a b ∨ H.Reachable a b
  obtain ⟨t,ht⟩ := hMeet
  constructor
  · intro hConnected
    have hTouchG (x : V) (hx : x ∈ A) : ∃ y : T, G.Reachable x y := by
      obtain ⟨p⟩ := hConnected x t
      exact reach_interface_along_walk G H A B hG hH hx ht p
    have hTouchH (x : V) (hx : x ∈ B) : ∃ y : T, H.Reachable x y := by
      have h' : (H ⊔ G).Reachable x t := by simpa only [sup_comm] using hConnected x t
      obtain ⟨p⟩ := h'
      obtain ⟨y,hy⟩ := reach_interface_along_walk H G B A hH hG hx ⟨ht.2,ht.1⟩ p
      exact ⟨⟨y.val,y.property.2,y.property.1⟩,hy⟩
    choose liftG hLiftG using hTouchG
    choose liftH hLiftH using hTouchH
    let representative (x : V) : T :=
      if h : x ∈ T then ⟨x,h⟩
      else if ha : x ∈ A then liftG x ha
      else liftH x ((hCover x).resolve_left ha)
    have hRep (v : T) : representative v.val = v := by
      unfold representative
      rw [dite_eq_left v.property]
    have hRepG (x : V) (hx : x ∈ A) : G.Reachable x (representative x) := by
      by_cases ht' : x ∈ T
      · simp [representative,ht']
      · simpa [representative,ht',hx] using hLiftG x hx
    have hRepH (x : V) (hx : x ∈ B) : H.Reachable x (representative x) := by
      by_cases ht' : x ∈ T
      · simp [representative,ht']
      · have ha : x ∉ A := fun ha => ht' ⟨ha,hx⟩
        simpa [representative,ht',ha] using hLiftH x hx
    refine ⟨fun v hv => ⟨liftG v hv,hLiftG v hv⟩,fun v hv => ⟨liftH v hv,hLiftH v hv⟩,?_⟩
    intro x y
    have hLocal (u v : V) (hAdj : (G ⊔ H).Adj u v) :
        Relation.ReflTransGen relation (representative u) (representative v) := by
      apply Relation.ReflTransGen.single
      rcases (show G.Adj u v ∨ H.Adj u v from hAdj) with hu | hu
      · obtain ⟨ha,hb⟩ := hG u v hu
        exact Or.inl ((hRepG u ha).symm.trans (hu.reachable.trans (hRepG v hb)))
      · obtain ⟨ha,hb⟩ := hH u v hu
        exact Or.inr ((hRepH u ha).symm.trans (hu.reachable.trans (hRepH v hb)))
    have hPath := ((G ⊔ H).reachable_iff_reflTransGen x y).mp (hConnected x y)
    have hLinked := Relation.ReflTransGen.lift' representative hLocal x.val y.val hPath
    change Relation.ReflTransGen relation (representative x.val) (representative y.val) at hLinked
    rw [hRep x,hRep y] at hLinked
    exact hLinked
  · rintro ⟨hTouchG,hTouchH,hLinked⟩
    have hTouch (v : V) : ∃ a : T, (G ⊔ H).Reachable v a := by
      rcases hCover v with hv | hv
      · obtain ⟨a,ha⟩ := hTouchG v hv
        exact ⟨a,ha.mono le_sup_left⟩
      · obtain ⟨a,ha⟩ := hTouchH v hv
        exact ⟨a,ha.mono le_sup_right⟩
    have hTerminals (a b : T) : (G ⊔ H).Reachable a b := by
      have hLocal (x y : T) (hRel : relation x y) :
          Relation.ReflTransGen (G ⊔ H).Adj x.val y.val := by
        apply ((G ⊔ H).reachable_iff_reflTransGen x y).mp
        exact hRel.elim (fun h => h.mono le_sup_left) (fun h => h.mono le_sup_right)
      exact ((G ⊔ H).reachable_iff_reflTransGen a b).mpr
        (Relation.ReflTransGen.lift' Subtype.val hLocal a b (hLinked a b))
    refine @SimpleGraph.Connected.mk V (G ⊔ H) ?_ ⟨t⟩
    intro u v
    obtain ⟨a,ha⟩ := hTouch u
    obtain ⟨b,hb⟩ := hTouch v
    exact ha.trans ((hTerminals a b).trans hb.symm)

theorem connected_sup_iff_interface_connected {V : Type*} (G H : SimpleGraph V) (A B : Set V)
    (hCover : ∀ v, v ∈ A ∨ v ∈ B)
    (hG : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ u v, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hMeet : (A ∩ B).Nonempty) :
    (G ⊔ H).Connected ↔
      (∀ u ∈ A, ∃ a : (A ∩ B : Set V), G.Reachable u a) ∧
      (∀ v ∈ B, ∃ b : (A ∩ B : Set V), H.Reachable v b) ∧
      (interfaceGraph G (A ∩ B) ⊔ interfaceGraph H (A ∩ B)).Connected := by
  rw [connected_sup_iff_interface G H A B hCover hG hH hMeet]
  let T := (A ∩ B : Set V)
  let K := interfaceGraph G T ⊔ interfaceGraph H T
  let r (u v : T) := G.Reachable u v ∨ H.Reachable u v
  have hStep (u v : T) : K.Adj u v ↔ u ≠ v ∧ r u v := by
    simp only [K,sup_adj,interfaceGraph_adj_iff,r]
    tauto
  have hForward (u v : T) (h : r u v) : K.Reachable u v := by
    rcases eq_or_ne u v with hEq | hNe
    · subst v
      rfl
    · exact ((hStep u v).mpr ⟨hNe,h⟩).reachable
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_,?_⟩))
  · intro hConn
    obtain ⟨a,ha⟩ := hMeet
    refine @SimpleGraph.Connected.mk T K ?_ ⟨⟨a,ha⟩⟩
    intro u v
    have hPath := hConn u v
    change Relation.ReflTransGen r u v at hPath
    induction hPath with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (hForward _ _ edge)
  · intro hConn u v
    have hPath := (K.reachable_iff_reflTransGen u v).mp (hConn u v)
    have hMono (x y : T) (h : K.Adj x y) : r x y := ((hStep x y).mp h).2
    exact Relation.ReflTransGen.mono hMono u v hPath

#print axioms connected_sup_iff_interface
#print axioms connected_sup_iff_interface_connected

end WeissExecutableCount
