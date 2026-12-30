import WeissPartitionCuts
import WeissCutCoarsening
import WeissNonemptyChoiceBlocks

open scoped BigOperators NNReal Sym2

namespace WeissExecutableCount

def markedBlockCutsCovered {n : ℕ} (V hit : Finset (Fin n))
    (T : Finset (Sym2 (Fin n))) : Prop :=
  ∀ A ∈ V.powerset, A.Nonempty →
    (A ∩ hit).Nonempty ∨ ∃ e ∈ T, (∃ v ∈ e, v ∈ A) ∧ (∃ v ∈ e, v ∉ A)

instance {n : ℕ} (V hit : Finset (Fin n)) (T : Finset (Sym2 (Fin n))) :
    Decidable (markedBlockCutsCovered V hit T) := by
  unfold markedBlockCutsCovered
  infer_instance

def boundaryEdgesAt {n : ℕ} (B : Finset (Sym2 (Fin n))) (v : Fin n) : Finset (Sym2 (Fin n)) :=
  B.filter (fun e => v ∈ e)

theorem block_cuts_covered_iff_marked {n : ℕ} (V : Finset (Fin n))
    (B S T : Finset (Sym2 (Fin n))) (hS : S ⊆ B)
    (hBoundary : ∀ e ∈ B, ∃ u ∈ V, ∃ v ∉ V, e = s(u,v)) :
    blockCutsCovered V (S ∪ T) ↔
      markedBlockCutsCovered V (nonempty_choice_blocks V (boundaryEdgesAt B) S) T := by
  classical
  constructor
  · intro hCuts A hA hNonempty
    obtain ⟨e,he,⟨x,hxe,hx⟩,hOut⟩ := hCuts A hA hNonempty
    rcases Finset.mem_union.mp he with heS | heT
    · have hxV := Finset.mem_powerset.mp hA hx
      have hxHit : x ∈ nonempty_choice_blocks V (boundaryEdgesAt B) S :=
        Finset.mem_filter.mpr ⟨hxV,⟨e,Finset.mem_inter.mpr
          ⟨heS,Finset.mem_filter.mpr ⟨hS heS,hxe⟩⟩⟩⟩
      exact .inl ⟨x,Finset.mem_inter.mpr ⟨hx,hxHit⟩⟩
    · exact .inr ⟨e,heT,⟨x,hxe,hx⟩,hOut⟩
  · intro hMarked A hA hNonempty
    rcases hMarked A hA hNonempty with hHit | ⟨e,heT,hIn,hOut⟩
    · obtain ⟨x,hx⟩ := hHit
      obtain ⟨hxA,hxHit⟩ := Finset.mem_inter.mp hx
      obtain ⟨e,he⟩ := (Finset.mem_filter.mp hxHit).2
      obtain ⟨heS,heAt⟩ := Finset.mem_inter.mp he
      obtain ⟨u,hu,v,hv,heEq⟩ := hBoundary e (hS heS)
      exact ⟨e,Finset.mem_union.mpr (.inl heS),
        ⟨x,(Finset.mem_filter.mp heAt).2,hxA⟩,
        ⟨v,heEq.symm ▸ Sym2.mem_mk_right u v,fun h => hv (Finset.mem_powerset.mp hA h)⟩⟩
    · exact ⟨e,Finset.mem_union.mpr (.inr heT),hIn,hOut⟩

theorem block_cut_energy_eq_marked_choice_sum {n : ℕ} (V : Finset (Fin n))
    (B I : Finset (Sym2 (Fin n)))
    (hBoundary : ∀ e ∈ B, ∃ u ∈ V, ∃ v ∉ V, e = s(u,v)) :
    blockCutEnergy V B I =
      ((∑ H ∈ V.powerset, (∏ i ∈ H, (2^(boundaryEdgesAt B i).card-1)) *
        ((I.powerset.filter (markedBlockCutsCovered V H)).card)^2 : ℕ) : ℝ≥0) := by
  classical
  let outside := boundaryEdgesAt B
  let count (H : Finset (Fin n)) := (I.powerset.filter (markedBlockCutsCovered V H)).card
  let f (H : Finset (Fin n)) := (count H)^2
  have hCover : V.biUnion outside = B := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,hAt⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hAt).1
    · intro he
      obtain ⟨u,hu,v,hv,heEq⟩ := hBoundary e he
      exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr
        ⟨he,heEq.symm ▸ Sym2.mem_mk_left u v⟩⟩
  have hDisj (i) (hi : i ∈ V) (j) (hj : j ∈ V) (hne : i ≠ j) :
      Disjoint (outside i) (outside j) := by
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨he,hiE⟩ := Finset.mem_filter.mp hei
    obtain ⟨u,hu,v,hv,rfl⟩ := hBoundary e he
    have hiEq := (Sym2.mem_iff.mp hiE).resolve_right (fun h => hv (h ▸ hi))
    have hjEq := (Sym2.mem_iff.mp (Finset.mem_filter.mp hej).2).resolve_right (fun h => hv (h ▸ hj))
    exact hne (hiEq.trans hjEq.symm)
  have hCount (S : Finset (Sym2 (Fin n))) (hS : S ⊆ B) :
      (∑ T ∈ I.powerset, blockCutFactor V S T) =
        (count (nonempty_choice_blocks V outside S) : ℝ≥0) := by
    calc
      _ = ∑ T ∈ I.powerset.filter
          (markedBlockCutsCovered V (nonempty_choice_blocks V outside S)), (1 : ℝ≥0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T hT
        have h := block_cuts_covered_iff_marked V B S T hS hBoundary
        by_cases hCut : blockCutsCovered V (S ∪ T)
        · have hMark := h.mp hCut
          simp [blockCutFactor,hCut,outside,hMark]
        · have hMark : ¬ markedBlockCutsCovered V
              (nonempty_choice_blocks V (boundaryEdgesAt B) S) T :=
            fun h' => hCut (h.mpr h')
          simp [blockCutFactor,hCut,outside,hMark]
      _ = _ := by simp [count]
  calc
    _ = ((∑ S ∈ B.powerset, f (nonempty_choice_blocks V outside S) : ℕ) : ℝ≥0) := by
      unfold blockCutEnergy
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [hCount S (Finset.mem_powerset.mp hS)]
      simp [f]
    _ = _ := by
      have hSum := sum_over_nonempty_choice_blocks V outside f hDisj
      rw [hCover] at hSum
      exact_mod_cast hSum

#print axioms block_cuts_covered_iff_marked
#print axioms block_cut_energy_eq_marked_choice_sum

end WeissExecutableCount
