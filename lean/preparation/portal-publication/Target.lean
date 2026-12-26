import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

def weissSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G}

def weissConnectedSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G ∧ H.Connected}

def weissHalf {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 * (weissConnectedSpanning G).ncard = (weissSpanning G).ncard

def weissIsomorphic {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n ≃ Fin n, ∀ u v : Fin n, G.Adj u v ↔ H.Adj (f u) (f v)

def weissClasses (n k : ℕ) : Prop :=
  ∃ R : Fin k → SimpleGraph (Fin n),
    (∀ i, weissHalf (R i)) ∧
    (∀ i j, weissIsomorphic (R i) (R j) → i = j) ∧
    ∀ G : SimpleGraph (Fin n), weissHalf G → ∃ i, weissIsomorphic G (R i)

def wishpool_target_prop : Prop :=
  let counts : List ℕ := [0,1,1,0,0,0,1,1,2,12]
  ∀ i : Fin counts.length, weissClasses (i.val + 1) (counts.get i)
