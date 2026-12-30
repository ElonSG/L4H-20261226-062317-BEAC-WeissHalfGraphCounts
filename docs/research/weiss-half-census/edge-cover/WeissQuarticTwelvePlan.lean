import WeissQuarticTwelveCosts
import WeissQuarticCycleChord
import WeissHamiltonSplit

open SimpleGraph

namespace WeissExecutableCount

inductive QuarticTwelveBlock (G : SimpleGraph (Fin 12)) (p : List (Fin 12)) : ℕ → Prop
  | cycle (hMin : 3 ≤ p.length) (hMax : p.length ≤ 6) (h : followsCycle G p) :
      QuarticTwelveBlock G p (quarticTwelveCycleCost p.length)
  | path (hMin : 2 ≤ p.length) (hMax : p.length ≤ 4) (h : followsPath G p) :
      QuarticTwelveBlock G p (quarticBlockCost (p.length,false))
  | chordFive (hLen : p.length = 5) (hPath : followsPath G p) (hChord : hasForwardChord G p) :
      QuarticTwelveBlock G p 577016
  | chordSix (hLen : p.length = 6) (hPath : followsPath G p) (hChord : hasForwardChord G p) :
      QuarticTwelveBlock G p 8216258

theorem quartic_twelve_block_length {G : SimpleGraph (Fin 12)} {l : List (Fin 12)} {b : ℕ}
    (h : QuarticTwelveBlock G l b) : 2 ≤ l.length ∧ l.length ≤ 6 := by
  cases h <;> omega

private theorem long_partial_cycle_cost (k : ℕ) (hMin : 7 ≤ k) (hMax : k ≤ 9) :
    577016 * quarticBlockCost (k-5,false) = quarticTwelveCycleCost k := by
  interval_cases k <;> rfl

theorem quartic_twelve_choose_blocks_for_cycle (G : SimpleGraph (Fin 12))
    [DecidableRel G.Adj] (hReg : ∀ v, G.degree v = 4)
    (L : Finset (List (Fin 12))) (hCover : L.biUnion List.toFinset = Finset.univ)
    (hDisj : Set.PairwiseDisjoint (↑L : Set (List (Fin 12))) List.toFinset)
    (hCycles : ∀ l ∈ L, l.Nodup ∧ 3 ≤ l.length ∧ followsCycle G l)
    (l : L) (hLength : (3 ≤ l.1.length ∧ l.1.length ≤ 9) ∨ l.1.length = 12) :
    ∃ (p : List (List (Fin 12) × ℕ)),
      List.Perm (p.map Prod.fst).flatten l.1 ∧
      ((p.map Prod.snd).prod = quarticTwelveCycleCost l.1.length) ∧
      ∀ q ∈ p, QuarticTwelveBlock G q.1 q.2 := by
  have hData := hCycles l.1 l.property
  obtain ⟨hNd,hMin,hCycle⟩ := hData
  rcases hLength with ⟨_,hMax⟩ | hTwelve
  · by_cases hShort : l.1.length ≤ 6
    · refine ⟨[(l.1,quarticTwelveCycleCost l.1.length)],by simp,by simp,?_⟩
      intro p hp
      have : p = (l.1,quarticTwelveCycleCost l.1.length) := by simpa using hp
      subst p
      exact .cycle hMin hShort hCycle
    · have hLarge : 12 < 2*l.1.length := by omega
      obtain ⟨a,b,hb,hab,hOpp,hAdj⟩ := longest_cycle_has_chord G hReg L hCover hDisj hCycles l.1
        l.property hLarge
      have ha : a < l.1.length := by omega
      have hDist : b-a < 5 ∨ l.1.length-(b-a) < 5 := by omega
      obtain ⟨s,hChord⟩ := chord_in_short_cyclic_window G l.1 a b 5 ha hb hab hOpp
        (by omega) hDist hAdj
      let p := (l.1.rotate s).take 5
      let q := (l.1.rotate s).drop 5
      have hP : p.length = 5 := by
        simp only [p,List.length_take,List.length_rotate,min_eq_left (show 5 ≤ l.1.length by omega)]
      have hQ : q.length = l.1.length-5 := by simp [q]
      have hFlat : p ++ q = l.1.rotate s := List.take_append_drop 5 _
      have hPath := followsPath_of_followsCycle (followsCycle_rotate hCycle s)
      refine ⟨[(p,577016),(q,quarticBlockCost (q.length,false))],?_,?_,?_⟩
      · simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,hFlat]
          using List.rotate_perm l.1 s
      · simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hQ]
          using long_partial_cycle_cost l.1.length (by omega) hMax
      · intro entry hEntry
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hEntry
        rcases hEntry with rfl | rfl
        · exact .chordFive hP (followsPath_take hPath 5) hChord
        · exact .path (by change 2 ≤ q.length; omega) (by change q.length ≤ 4; omega)
            (followsPath_drop hPath 5)
  · have hAll : l.1.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.toFinset_card_of_nodup hNd,hTwelve,Finset.card_univ,Fintype.card_fin]
    obtain ⟨s,hFirst,hSecond⟩ := quartic_hamilton_split_has_two_chords G hReg l.1 hTwelve
      hNd hAll hCycle
    let a := (l.1.rotate s).take 6
    let b := (l.1.rotate s).drop 6
    have hA : a.length = 6 := by simp [a,hTwelve]
    have hB : b.length = 6 := by simp [b,hTwelve]
    have hFlat : a ++ b = l.1.rotate s := List.take_append_drop 6 _
    have hPath := followsPath_of_followsCycle (followsCycle_rotate hCycle s)
    refine ⟨[(a,8216258),(b,8216258)],?_,?_,?_⟩
    · simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,hFlat]
        using List.rotate_perm l.1 s
    · norm_num [quarticTwelveCycleCost,hTwelve,pow_two]
    · intro entry hEntry
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hEntry
      rcases hEntry with rfl | rfl
      · exact .chordSix hA (followsPath_take hPath 6) hFirst
      · exact .chordSix hB (followsPath_drop hPath 6) hSecond

#print axioms quartic_twelve_choose_blocks_for_cycle

end WeissExecutableCount
