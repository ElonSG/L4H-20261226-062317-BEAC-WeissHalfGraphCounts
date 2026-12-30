import Mathlib.Combinatorics.SimpleGraph.Matching
import WeissQuarticFourCycle

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

theorem repeated_neighbor_pair_of_sum_and_parity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hSum : (Fintype.card V).choose 2 ≤ ∑ v : V, (G.degree v).choose 2)
    (hStrict : (Fintype.card V).choose 2 < (∑ v : V, (G.degree v).choose 2) ∨
      ∃ v, Odd (G.degree v)) :
    ∃ a b : V, a ≠ b ∧ 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := by
  classical
  by_contra! hNo
  let U : Finset V := Finset.univ
  let P (v : V) := (G.neighborFinset v).powersetCard 2
  have hDisj : Set.PairwiseDisjoint (↑U : Set V) P := by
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
  have hSub : U.biUnion P ⊆ U.powersetCard 2 := by
    intro A ha
    obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp h).2⟩
  have hLeft : (U.biUnion P).card = ∑ v : V, (G.degree v).choose 2 := by
    rw [Finset.card_biUnion hDisj]
    simp only [U,P,Finset.card_powersetCard,G.card_neighborFinset_eq_degree]
  have hRight : (U.powersetCard 2).card = (Fintype.card V).choose 2 := by
    rw [Finset.card_powersetCard,show U.card = Fintype.card V from Finset.card_univ]
  have hCover : U.biUnion P = U.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hRight,hLeft]; exact hSum)
  rcases hStrict with hLarge | ⟨w,hOdd⟩
  · have hC := Finset.card_le_card hSub
    rw [hRight,hLeft] at hC
    omega
  let W := G.neighborFinset w
  let H := G.induce (W : Set V)
  have hMatch : (⊤ : H.Subgraph).IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro v
    have hv : G.Adj w v := (G.mem_neighborFinset w v).mp v.property
    have hPair : ({w,v.val} : Finset V) ∈ U.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hv.ne⟩
    obtain ⟨u,hu,hNeighbors⟩ := Finset.mem_biUnion.mp (hCover.symm ▸ hPair)
    have hwU := (Finset.mem_powersetCard.mp hNeighbors).1 (Finset.mem_insert_self _ _)
    have hVU := (Finset.mem_powersetCard.mp hNeighbors).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hWU : G.Adj w u := ((G.mem_neighborFinset u w).mp hwU).symm
    have hVu : G.Adj v u := ((G.mem_neighborFinset u v).mp hVU).symm
    refine ⟨⟨u,(G.mem_neighborFinset w u).mpr hWU⟩,hVu,?_⟩
    intro b hB
    apply Subtype.ext
    by_contra hNe
    have hBw : G.Adj w b := (G.mem_neighborFinset w b).mp b.property
    have hBv : G.Adj v b := hB
    have hMem : ({w,v.val} : Finset V) ∈ P b := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset b w).mpr hBw.symm,?_⟩,
        Finset.card_pair hv.ne⟩
      exact Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset b v).mpr hBv.symm)
    exact Finset.disjoint_left.mp (hDisj (Finset.mem_univ b.val) hu hNe) hMem hNeighbors
  have hEven := hMatch.even_card
  have hCard : Fintype.card (W : Set V) = G.degree w := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset,G.card_neighborFinset_eq_degree]
  rw [hCard] at hEven
  exact (Nat.not_even_iff_odd.mpr hOdd) hEven

theorem repeated_neighbor_pair_of_nine_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCard : Fintype.card V = 9)
    (hMax : ∀ v, G.degree v ≤ 4) (hTotal : 30 ≤ ∑ v : V, G.degree v) :
    ∃ a b : V, a ≠ b ∧ 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := by
  have hLocal (d : ℕ) (hd : d ≤ 4) : 3*d ≤ d.choose 2+6 := by
    interval_cases d <;> decide
  have hSum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hLocal _ (hMax v))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hCard] at hSum
  have hMin : (Fintype.card V).choose 2 ≤ ∑ v : V, (G.degree v).choose 2 := by
    rw [hCard,show (9 : ℕ).choose 2 = 36 by decide]
    change 3*(∑ v : V, G.degree v) ≤ (∑ v : V, (G.degree v).choose 2)+54 at hSum
    omega
  apply repeated_neighbor_pair_of_sum_and_parity G hMin
  by_cases hOdd : ∃ v, Odd (G.degree v)
  · exact .inr hOdd
  · left
    rw [hCard,show (9 : ℕ).choose 2 = 36 by decide]
    push Not at hOdd
    have hEven (d : ℕ) (hd : d ≤ 4) (he : ¬ Odd d) : 5*d ≤ 2*d.choose 2+8 := by
      interval_cases d <;> first | decide | exact (he (by decide)).elim
    have hStrong := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) =>
      hEven _ (hMax v) (hOdd v))
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,hCard] at hStrong
    change 5*(∑ v : V, G.degree v) ≤ 2*(∑ v : V, (G.degree v).choose 2)+72 at hStrong
    omega

#print axioms repeated_neighbor_pair_of_nine_degrees

end WeissExecutableCount
