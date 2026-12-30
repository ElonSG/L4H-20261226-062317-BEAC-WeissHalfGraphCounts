import WeissQuarticCycleChord

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem quartic_eleven_has_two_common_neighbors (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ a b : Fin 11, a ≠ b ∧ 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := by
  classical
  by_contra! hNo
  let U : Finset (Fin 11) := Finset.univ
  let P (v : Fin 11) := (G.neighborFinset v).powersetCard 2
  have hDisj : Set.PairwiseDisjoint (↑U : Set (Fin 11)) P := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro A ha hb
    obtain ⟨hA,hCard⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hB,_⟩ := Finset.mem_powersetCard.mp hb
    have hSub : A ⊆ G.neighborFinset a ∩ G.neighborFinset b :=
      fun v hv => Finset.mem_inter.mpr ⟨hA hv,hB hv⟩
    have hLe := Finset.card_le_card hSub
    have hLt := hNo a b hab
    omega
  have hCard : (U.biUnion P).card = 66 := by
    rw [Finset.card_biUnion hDisj]
    simp [P,U,Finset.card_powersetCard,G.card_neighborFinset_eq_degree,hReg,Nat.choose]
  have hSub : U.biUnion P ⊆ U.powersetCard 2 := by
    intro A ha
    obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp h).2⟩
  have hMax := Finset.card_le_card hSub
  rw [hCard,Finset.card_powersetCard] at hMax
  simp [U,Nat.choose] at hMax

theorem square_vertices_of_common_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (a b : Fin n) (hab : a ≠ b)
    (hCommon : 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card) :
    ∃ A : Finset (Fin n), A.card = 4 ∧
      ∀ v ∈ A, 2 ≤ (G.neighborFinset v ∩ A).card := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset a ∩ G.neighborFinset b).card by omega)
  have hErase : 0 < ((G.neighborFinset a ∩ G.neighborFinset b).erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hErase
  obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨hax,hbx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hay,hby⟩ := Finset.mem_inter.mp hy
  have hAx := (G.mem_neighborFinset a x).mp hax
  have hBx := (G.mem_neighborFinset b x).mp hbx
  have hAy := (G.mem_neighborFinset a y).mp hay
  have hBy := (G.mem_neighborFinset b y).mp hby
  let A : Finset (Fin n) := {a,b,x,y}
  have hCard : A.card = 4 := by
    have hx' := Finset.card_pair hyx.symm
    have ha' : a ∉ ({b,x,y} : Finset (Fin n)) := by simp [hab,hAx.ne,hAy.ne]
    have hb' : b ∉ ({x,y} : Finset (Fin n)) := by simp [hBx.ne,hBy.ne]
    change (insert a (insert b ({x,y} : Finset (Fin n)))).card = 4
    rw [Finset.card_insert_of_notMem ha',Finset.card_insert_of_notMem hb',hx']
  refine ⟨A,hCard,fun v hv => ?_⟩
  have hTwo (u p q : Fin n) (hNe : p ≠ q) (hp : p ∈ A) (hq : q ∈ A)
      (hUP : G.Adj u p) (hUQ : G.Adj u q) : 2 ≤ (G.neighborFinset u ∩ A).card := by
    have hSub : ({p,q} : Finset (Fin n)) ⊆ G.neighborFinset u ∩ A := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hUP,hp⟩
      · obtain rfl := Finset.mem_singleton.mp hw
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hUQ,hq⟩
    simpa only [Finset.card_pair hNe] using Finset.card_le_card hSub
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with h | h | h | h
  · rw [h]
    exact hTwo a x y hyx.symm (by simp [A]) (by simp [A]) hAx hAy
  · rw [h]
    exact hTwo b x y hyx.symm (by simp [A]) (by simp [A]) hBx hBy
  · rw [h]
    exact hTwo x a b hab (by simp [A]) (by simp [A]) hAx.symm hBx.symm
  · rw [h]
    exact hTwo y a b hab (by simp [A]) (by simp [A]) hAy.symm hBy.symm

theorem quartic_eleven_square_vertices (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4) :
    ∃ A : Finset (Fin 11), A.card = 4 ∧
      ∀ v ∈ A, 2 ≤ (G.neighborFinset v ∩ A).card := by
  obtain ⟨a,b,hab,hCommon⟩ := quartic_eleven_has_two_common_neighbors G hReg
  exact square_vertices_of_common_neighbors G a b hab hCommon

#print axioms quartic_eleven_square_vertices

end WeissExecutableCount
