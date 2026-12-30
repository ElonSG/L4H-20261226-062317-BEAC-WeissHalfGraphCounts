import WeissQuarticTemplateEnergy

namespace WeissExecutableCount

def quarticCycleBlockPlan : ℕ → List (ℕ × Bool)
  | 3 => [(3,true)]
  | 4 => [(4,true)]
  | 5 => [(5,true)]
  | 6 => [(2,false),(4,false)]
  | 7 => [(2,false),(5,false)]
  | 8 => [(3,false),(5,false)]
  | 9 => [(4,false),(5,false)]
  | 10 => [(5,false),(5,false)]
  | 13 => [(3,false),(5,false),(5,false)]
  | _ => []

def quarticBlockCost : ℕ × Bool → ℕ
  | (2,false) => 210
  | (3,false) => 2978
  | (4,false) => 42210
  | (5,false) => 598254
  | (3,true) => 2844
  | (4,true) => 40350
  | (5,true) => 571932
  | _ => 0

def quarticCycleCost (k : ℕ) : ℕ :=
  ((quarticCycleBlockPlan k).map quarticBlockCost).prod

private theorem cycle_lengths_card_bound (l : List ℕ) (hMin : ∀ v ∈ l, 3 ≤ v) :
    3*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv := hMin v (List.mem_cons_self ..)
    have hl := ih (fun w hw => hMin w (List.mem_cons_of_mem _ hw))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem degree_four_cycle_sum_at_thirteen (l : List ℕ) (hMin : ∀ v ∈ l, 3 ≤ v)
    (hSum : l.sum = 13) :
    4*(l.map quarticCycleCost).prod < 16^13 := by
  have hCard : l.length ≤ 4 := by have h := cycle_lengths_card_bound l hMin; omega
  rcases l with _ | ⟨a,l⟩
  · simp at hSum
  have ha := hMin a (by simp)
  rcases l with _ | ⟨b,l⟩
  · have h : a = 13 := by simpa using hSum
    subst a
    norm_num [quarticCycleCost,quarticCycleBlockPlan,quarticBlockCost]
  have hb := hMin b (by simp)
  rcases l with _ | ⟨c,l⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hSum
    have haUpper : a ≤ 10 := by omega
    have hbUpper : b ≤ 10 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at hSum <;>
      norm_num [quarticCycleCost,quarticCycleBlockPlan,quarticBlockCost]
  have hc := hMin c (by simp)
  rcases l with _ | ⟨d,l⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hSum
    have haUpper : a ≤ 7 := by omega
    have hbUpper : b ≤ 7 := by omega
    have hcUpper : c ≤ 7 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at hSum <;>
      norm_num [quarticCycleCost,quarticCycleBlockPlan,quarticBlockCost]
  have hd := hMin d (by simp)
  have hl : l = [] := by
    rw [← List.length_eq_zero_iff]
    simp only [List.length_cons] at hCard
    omega
  subst l
  simp only [List.sum_cons,List.sum_nil,add_zero] at hSum
  have haUpper : a ≤ 4 := by omega
  have hbUpper : b ≤ 4 := by omega
  have hcUpper : c ≤ 4 := by omega
  have hdUpper : d ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num at hSum <;> norm_num [quarticCycleCost,quarticCycleBlockPlan,quarticBlockCost]

#print axioms degree_four_cycle_sum_at_thirteen

end WeissExecutableCount
