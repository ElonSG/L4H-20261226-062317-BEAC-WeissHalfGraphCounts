import WeissMarkedClosure
import WeissMaskSubsets

open SimpleGraph
open scoped BigOperators Sym2

namespace WeissExecutableCount

private def bitClosureStep {n : ℕ} (E : Finset (Sym2 (Fin n))) (hit : ℕ) : ℕ :=
  let active := (Finset.univ : Finset (Fin n)).filter (fun v => hit.testBit v.val)
  hit ||| active.fold (fun a b : ℕ => a ||| b) 0 (fun v => packVertices ((graph E).neighborFinset v))

private theorem bit_of_fold_or {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (v : ℕ) :
    (S.fold (fun a b : ℕ => a ||| b) 0 f).testBit v = true ↔ ∃ u ∈ S, (f u).testBit v = true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.fold_insert ha,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [Finset.mem_insert]
    grind

private theorem decode_bit_closure_step {n : ℕ} (E : Finset (Sym2 (Fin n))) (hit : ℕ) :
    asVertices n (bitClosureStep E hit) = markedStep E (asVertices n hit) := by
  ext v
  unfold bitClosureStep markedStep
  simp only [asVertices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
    Nat.testBit_or,Bool.or_eq_true,bit_of_fold_or,pack_bit,(graph E).mem_neighborFinset]

private def bitClosure {n : ℕ} (E : Finset (Sym2 (Fin n))) (hit : ℕ) : ℕ → ℕ
  | 0 => hit
  | t+1 =>
    if hit = 2^n-1 then hit
    else
      let next := bitClosureStep E hit
      if next = hit then hit else bitClosure E next t

private theorem marked_closure_first_step {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (H : Finset (Fin n)) (k : ℕ) :
    markedClosure E H (k+1) = markedClosure E (markedStep E H) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (markedStep E) ih

private theorem marked_closure_fixed {n : ℕ} (E : Finset (Sym2 (Fin n))) (H : Finset (Fin n))
    (h : markedStep E H = H) (t : ℕ) : markedClosure E H t = H := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [markedClosure,ih,h]

private theorem full_mask_asVertices (n : ℕ) : asVertices n (2^n-1) = Finset.univ := by
  ext v
  simp [asVertices]

private theorem decode_bit_closure {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hit t : ℕ) : asVertices n (bitClosure E hit t) = markedClosure E (asVertices n hit) t := by
  induction t generalizing hit with
  | zero => rfl
  | succ t ih =>
    unfold bitClosure
    dsimp only
    split_ifs with hFull hFixed
    · have hEq : asVertices n hit = Finset.univ := by rw [hFull,full_mask_asVertices]
      rw [hEq,marked_closure_fixed]
      simp [markedStep]
    · have hEq : markedStep E (asVertices n hit) = asVertices n hit := by
        rw [← decode_bit_closure_step,hFixed]
      rw [marked_closure_fixed E _ hEq]
    · rw [ih,decode_bit_closure_step,marked_closure_first_step]

private theorem bit_closure_step_lt {n : ℕ} (E : Finset (Sym2 (Fin n)))
    {hit : ℕ} (h : hit < 2^n) : bitClosureStep E hit < 2^n := by
  unfold bitClosureStep
  apply Nat.or_lt_two_pow h
  let S : Finset (Fin n) := Finset.univ.filter (fun v => hit.testBit v.val)
  change S.fold (fun a b : ℕ => a ||| b) 0 (fun v => packVertices ((graph E).neighborFinset v)) < 2^n
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.fold_empty] using (show 0 < 2^n by positivity)
  | insert a S ha ih =>
    rw [Finset.fold_insert ha]
    exact Nat.or_lt_two_pow (pack_lt _) ih

private theorem bit_closure_lt {n : ℕ} (E : Finset (Sym2 (Fin n)))
    {hit : ℕ} (h : hit < 2^n) (t : ℕ) : bitClosure E hit t < 2^n := by
  induction t generalizing hit with
  | zero => exact h
  | succ t ih =>
    unfold bitClosure
    dsimp only
    split_ifs
    · exact h
    · exact h
    · exact ih (bit_closure_step_lt E h)

theorem marked_cuts_covered_iff_bit_closure {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (H : Finset (Fin n)) :
    markedCutsCovered H E ↔ bitClosure E (packVertices H) n = 2^n-1 := by
  have hDec := decode_bit_closure E (packVertices H) n
  rw [decode_pack] at hDec
  rw [marked_cuts_covered_iff_closure,← hDec]
  constructor
  · intro h
    have hLt : 2^n-1 < 2^n := by
      have hPos : 0 < 2^n := by positivity
      omega
    rw [← full_mask_asVertices n] at h
    simpa only [pack_decode (bit_closure_lt E (pack_lt H) n),pack_decode hLt] using
      congrArg packVertices h
  · intro h
    rw [h,full_mask_asVertices]

def bitDegreeFourTemplateEnergy {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  ∑ hit ∈ (Finset.univ : Finset (Fin n)).powerset,
    (∏ v ∈ hit, (2^(4-(graph E).degree v)-1)) *
      ((E.powerset.filter (fun T => bitClosure T (packVertices hit) n = 2^n-1)).card)^2

theorem bit_degree_four_template_energy_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    bitDegreeFourTemplateEnergy E = degreeFourTemplateEnergy E := by
  unfold bitDegreeFourTemplateEnergy degreeFourTemplateEnergy
  apply Finset.sum_congr rfl
  intro H _
  have hFilter :
      E.powerset.filter (fun T => bitClosure T (packVertices H) n = 2^n-1) =
        E.powerset.filter (markedCutsCovered H) :=
    Finset.filter_congr fun T _ => (marked_cuts_covered_iff_bit_closure T H).symm
  rw [hFilter]

private def bitNeighborStep {n : ℕ} (neighbors : Fin n → ℕ) (hit : ℕ) : ℕ :=
  let active := (Finset.univ : Finset (Fin n)).filter (fun v => hit.testBit v.val)
  hit ||| active.fold (fun a b : ℕ => a ||| b) 0 neighbors

private def bitNeighborClosure {n : ℕ} (neighbors : Fin n → ℕ) (hit : ℕ) : ℕ → ℕ
  | 0 => hit
  | t+1 =>
    if hit = 2^n-1 then hit
    else
      let next := bitNeighborStep neighbors hit
      if next = hit then hit else bitNeighborClosure neighbors next t

private theorem bitNeighborClosure_eq {n : ℕ} (T : Finset (Sym2 (Fin n))) (hit k : ℕ) :
    bitNeighborClosure (fun v => packVertices ((graph T).neighborFinset v)) hit k =
      bitClosure T hit k := by
  induction k generalizing hit with
  | zero => rfl
  | succ k ih =>
    simp only [bitNeighborClosure,bitClosure,bitNeighborStep,bitClosureStep,ih]
    rfl

def factoredBitEnergy {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  let neighbors := E.powerset.image fun T =>
    (T,(Vector.ofFn (fun v : Fin n => packVertices ((graph T).neighborFinset v))).toArray)
  ∑ hit ∈ (Finset.univ : Finset (Fin n)).powerset,
    (∏ v ∈ hit, (2^(4-(graph E).degree v)-1)) *
      ((neighbors.filter (fun row => bitNeighborClosure
        (fun v : Fin n => row.2[v.val]?.getD 0) (packVertices hit) n = 2^n-1)).card)^2

theorem factored_bit_energy_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    factoredBitEnergy E = degreeFourTemplateEnergy E := by
  rw [← bit_degree_four_template_energy_eq]
  unfold factoredBitEnergy bitDegreeFourTemplateEnergy
  dsimp only
  apply Finset.sum_congr rfl
  intro H _
  congr 2
  let row (T : Finset (Sym2 (Fin n))) :=
    (T,(Vector.ofFn (fun v : Fin n => packVertices ((graph T).neighborFinset v))).toArray)
  let pred (T : Finset (Sym2 (Fin n))) := bitClosure T (packVertices H) n = 2^n-1
  have hFilt :
      (E.powerset.image row).filter (fun r => bitNeighborClosure
        (fun v : Fin n => r.2[v.val]?.getD 0) (packVertices H) n = 2^n-1) =
      (E.powerset.filter pred).image row := by
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro T _
    have hGet (v : Fin n) : (row T).2[v.val]?.getD 0 = packVertices ((graph T).neighborFinset v) := by
      simp [row,v.isLt]
    simp only [hGet,bitNeighborClosure_eq,pred]
  rw [hFilt,Finset.card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst h

#print axioms bit_degree_four_template_energy_eq
#print axioms factored_bit_energy_eq

end WeissExecutableCount
