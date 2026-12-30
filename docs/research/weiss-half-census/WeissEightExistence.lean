import WeissMaskDP

open scoped Sym2

namespace WeissExecutableCount

def triangle : EdgeSet 3 := ([(0,1),(0,2),(1,2)] : List (Fin _ × Fin _)).map (fun (u,v) => s(u,v)) |>.toFinset

def sample8 : EdgeSet 8 := ([(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7)] : List (Fin _ × Fin _)).map (fun (u,v) => s(u,v)) |>.toFinset

theorem cached_triangle : cachedRootCount triangle = 4 := by decide +kernel

theorem cached_GEjeno : cachedRootCount sample8 = 32768 := by decide +kernel

theorem order_eight_exists : ∃ G : SimpleGraph (Fin 8), weissHalf G := by
  have hSub : sample8 ⊆ edges := by decide +kernel
  have hCard : sample8.card = 16 := by decide +kernel
  refine ⟨graph sample8, (half_iff sample8 (fun e he => edges_iff.mp (hSub he))).mp ?_⟩
  have hC := cached_GEjeno
  rw [cachedRootCount_eq] at hC
  rw [half, decide_eq_true_eq, hC, hCard]
  decide

#print axioms cached_triangle
#print axioms cached_GEjeno
#print axioms order_eight_exists

end WeissExecutableCount
