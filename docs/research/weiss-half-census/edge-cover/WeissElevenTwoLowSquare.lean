import WeissNeighborPairParity
import WeissQuarticFourCycle
import WeissCutDegreeIdentities

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem square_with_degree_four_vertices_of_two_degree_three (G : SimpleGraph (Fin 11))
    [DecidableRel G.Adj] (hDegree : ∀ v, G.degree v = 3 ∨ G.degree v = 4)
    (hLow : (Finset.univ.filter fun v => G.degree v = 3).card = 2) :
    ∃ A : Finset (Fin 11), A.card = 4 ∧
      (∀ v ∈ A, 2 ≤ (G.neighborFinset v ∩ A).card) ∧ ∀ v ∈ A, G.degree v = 4 := by
  classical
  let P : Finset (Fin 11) := Finset.univ.filter (fun v => G.degree v = 4)
  let Q : Finset (Fin 11) := Finset.univ.filter (fun v => G.degree v = 3)
  have hAll : P ∪ Q = Finset.univ := by
    ext v
    simp only [P,Q,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (hDegree v).symm
  have hApart : Disjoint P Q := Finset.disjoint_left.mpr (fun _ hp hq => by
    have e₁ := (Finset.mem_filter.mp hp).2
    have e₂ := (Finset.mem_filter.mp hq).2
    omega)
  have hSizeQ : Q.card = 2 := hLow
  have hSizeP : P.card = 9 := by
    have h := congrArg Finset.card hAll
    rw [Finset.card_union_of_disjoint hApart,hSizeQ,Finset.card_univ,Fintype.card_fin] at h
    omega
  let instP : Fintype (P : Set (Fin 11)) := FinsetCoe.fintype P
  let H := G.induce (P : Set (Fin 11))
  have hSize : Fintype.card P = 9 := (Fintype.card_coe P).trans hSizeP
  have degMap (v : P) : (H.neighborFinset v).map (.subtype (· ∈ (P : Set (Fin 11)))) =
      G.neighborFinset v ∩ P := by
    ext w
    constructor
    · intro hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hu),
        u.property⟩
    · intro hw
      obtain ⟨hN,hIn⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_map.mpr ⟨⟨w,hIn⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hN),rfl⟩
  have hMax (v : P) : H.degree v ≤ 4 := by
    have h : G.degree v = 4 := (Finset.mem_filter.mp v.property).2
    rw [← H.card_neighborFinset_eq_degree,← Finset.card_map (.subtype (· ∈ (P : Set (Fin 11)))),
      degMap,← h,← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hTotal : 30 ≤ ∑ v : P, H.degree v := by
    have hG := degree_sum_split G P Q hAll hApart
    rw [cross_degree_sum_comm] at hG
    have hUp : crossDegreeSum G Q P ≤ 6 := by
      calc
        _ ≤ ∑ v ∈ Q, G.degree v := by
          exact Finset.sum_le_sum (fun v _ => by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_le_card Finset.inter_subset_left)
        _ = 6 := by
          rw [show (∑ v ∈ Q, G.degree v) = ∑ _ ∈ Q, (3 : ℕ) from
            Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
          simp [hSizeQ]
    have hDegreeP : (∑ v ∈ P, G.degree v) = 36 := by
      rw [show (∑ v ∈ P, G.degree v) = ∑ _ ∈ P, (4 : ℕ) from
        Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
      simp [hSizeP]
    rw [hDegreeP] at hG
    change 30 ≤ ∑ v : (P : Set (Fin 11)), H.degree v
    rw [H.sum_degrees_eq_twice_card_edges]
    change 30 ≤ 2*(G.induce (P : Set (Fin 11))).edgeFinset.card
    omega
  obtain ⟨a,b,hab,hPair⟩ := repeated_neighbor_pair_of_nine_degrees H hSize hMax hTotal
  have hAB : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset a ∩ H.neighborFinset b).card by omega)
  have hE : 0 < ((H.neighborFinset a ∩ H.neighborFinset b).erase x).card := by
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hE
  obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨hax,hbx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hay,hby⟩ := Finset.mem_inter.mp hy
  have hAx : G.Adj a.val x.val := (H.mem_neighborFinset a x).mp hax
  have hAy : G.Adj a.val y.val := (H.mem_neighborFinset a y).mp hay
  have hBx : G.Adj b.val x.val := (H.mem_neighborFinset b x).mp hbx
  have hBy : G.Adj b.val y.val := (H.mem_neighborFinset b y).mp hby
  have hXY : x.val ≠ y.val := fun h => hyx (Subtype.ext h.symm)
  let W : Finset (Fin 11) := {a.val,b.val,x.val,y.val}
  have hW : W ⊆ P := by
    intro v hv
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h | h | h | h <;> subst v
    · exact a.property
    · exact b.property
    · exact x.property
    · exact y.property
  have hSizeW : W.card = 4 := by
    have hA' : a.val ∉ ({b.val,x.val,y.val} : Finset (Fin 11)) := by simp [hAB,hAx.ne,hAy.ne]
    have hB' : b.val ∉ ({x.val,y.val} : Finset (Fin 11)) := by simp [hBx.ne,hBy.ne]
    change (insert a.val (insert b.val ({x.val,y.val} : Finset (Fin 11)))).card = 4
    rw [Finset.card_insert_of_notMem hA',Finset.card_insert_of_notMem hB',Finset.card_pair hXY]
  refine ⟨W,hSizeW,?_,fun v hv => (Finset.mem_filter.mp (hW hv)).2⟩
  have hTwo (u p q : Fin 11) (hNe : p ≠ q) (hp : p ∈ W) (hq : q ∈ W)
      (hUP : G.Adj u p) (hUQ : G.Adj u q) : 2 ≤ (G.neighborFinset u ∩ W).card := by
    have hSub : ({p,q} : Finset (Fin 11)) ⊆ G.neighborFinset u ∩ W := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hUP,hp⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hUQ,hq⟩
    simpa only [Finset.card_pair hNe] using Finset.card_le_card hSub
  intro v hv
  simp only [W,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact hTwo _ _ _ hXY (by simp [W]) (by simp [W]) hAx hAy
  · exact hTwo _ _ _ hXY (by simp [W]) (by simp [W]) hBx hBy
  · exact hTwo _ _ _ hAB (by simp [W]) (by simp [W]) hAx.symm hBx.symm
  · exact hTwo _ _ _ hAB (by simp [W]) (by simp [W]) hAy.symm hBy.symm

#print axioms square_with_degree_four_vertices_of_two_degree_three

end WeissExecutableCount
