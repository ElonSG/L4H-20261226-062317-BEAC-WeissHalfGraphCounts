import WeissQuarticListBlocks
import Mathlib.Data.List.Rotate

namespace WeissExecutableCount

theorem followsCycle_rotate {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hCycle : followsCycle G l) (s : ℕ) : followsCycle G (l.rotate s) := by
  intro i hi
  have hp : 0 < l.length := by
    rw [List.length_rotate] at hi
    omega
  have h := hCycle ((i+s) % l.length) (Nat.mod_lt _ hp)
  simp only [List.getElem_rotate,List.length_rotate,Nat.mod_add_mod] at h ⊢
  simpa only [Nat.add_right_comm i s 1,Nat.mod_add_mod] using h

def hasForwardChord {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  ∃ (i j : ℕ) (h : j < l.length), ∃ hij : i+1 < j,
    G.Adj (l[i]'(by omega)) (l[j]'h)

theorem take_rotate_hasForwardChord {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n))
    (a d k : ℕ) (ha : a < l.length) (hd : 1 < d) (hdk : d < k) (hk : k ≤ l.length)
    (hAdj : G.Adj (l[a]'ha) (l[(a+d)%l.length]'(Nat.mod_lt _ (by omega)))) :
    hasForwardChord G ((l.rotate a).take k) := by
  have hLen : ((l.rotate a).take k).length = k := by simp [List.length_take,List.length_rotate,hk]
  refine ⟨0,d,by omega,hd,?_⟩
  rw [List.getElem_take,List.getElem_take,List.getElem_rotate,List.getElem_rotate]
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt ha,Nat.add_comm d a] using hAdj

theorem chord_in_short_cyclic_window {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n))
    (a b k : ℕ) (ha : a < l.length) (hb : b < l.length) (hab : a+1 < b)
    (hWrap : b+1 < a+l.length) (hk : k ≤ l.length)
    (hDist : b-a < k ∨ l.length-(b-a) < k) (hAdj : G.Adj (l[a]'ha) (l[b]'hb)) :
    ∃ s, hasForwardChord G ((l.rotate s).take k) := by
  rcases hDist with hForward | hBackward
  · have hTarget : (a+(b-a))%l.length = b := by rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt hb]
    exact ⟨a,take_rotate_hasForwardChord G l a (b-a) k ha (by omega) hForward hk
      (by simpa only [hTarget] using hAdj)⟩
  · have hTarget : (b+(l.length-(b-a)))%l.length = a := by
      rw [show b+(l.length-(b-a)) = a+l.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
    exact ⟨b,take_rotate_hasForwardChord G l b (l.length-(b-a)) k hb (by omega) hBackward hk
      (by simpa only [hTarget] using hAdj.symm)⟩

#print axioms followsCycle_rotate
#print axioms chord_in_short_cyclic_window

end WeissExecutableCount
