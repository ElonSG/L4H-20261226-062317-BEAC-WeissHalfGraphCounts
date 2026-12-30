import WeissBitCoverage

open SimpleGraph
open scoped BigOperators

namespace WeissExecutableCount

private def maskDegree {n : ℕ} (mask : ℕ) (v : Fin n) : ℕ :=
  (List.finRange n).countP fun u => maskAdj mask v u

private theorem maskDegree_correct {n : ℕ} (mask : ℕ) (v : Fin n) :
    maskDegree mask v = (graph (maskEdges n mask)).degree v := by
  unfold maskDegree
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext u
  simp [maskAdj_correct]

private def maskNeighborDegreeWeight {n : ℕ} (mask : ℕ) (v : Fin n) : ℕ :=
  ((List.finRange n).map fun u => if maskAdj mask v u then 16 ^ maskDegree mask u else 0).sum

private theorem sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ v, f v := by
  have he : ((List.finRange n).toFinset : Finset (Fin n)) = Finset.univ := by ext v; simp
  rw [← he, ← Multiset.sum_coe, ← Multiset.map_coe]
  change _ = ((List.finRange n).toFinset.val.map f).sum
  have h := congrArg Finset.val (List.toFinset_eq (List.nodup_finRange n))
  rw [← h]

private theorem maskedWeights_iso {n source target : ℕ}
    (iso : graph (maskEdges n source) ≃g graph (maskEdges n target)) (v : Fin n) :
    maskNeighborDegreeWeight source v = maskNeighborDegreeWeight target (iso v) := by
  classical
  simp only [maskNeighborDegreeWeight, sum_finRange]
  refine Fintype.sum_equiv iso.toEquiv _ _ (fun u => ?_)
  change (if maskAdj source v u then 16 ^ maskDegree source u else 0) =
    if maskAdj target (iso v) (iso u) then 16 ^ maskDegree target (iso u) else 0
  have hAdj : maskAdj source v u = maskAdj target (iso v) (iso u) := Bool.eq_iff_iff.mpr
    ((maskAdj_correct _ _ _).trans (iso.map_rel_iff.symm.trans (maskAdj_correct _ _ _).symm))
  rw [hAdj, maskDegree_correct, maskDegree_correct, iso.degree_eq]

private def maskFingerprint (n mask : ℕ) (d : Fin n) : ℕ :=
  ((List.finRange n).map fun v =>
    if maskDegree mask v = d.val then maskNeighborDegreeWeight mask v else 0).sum

private theorem fingerprint_invariant {n source target : ℕ}
    (hIso : weissIsomorphic (graph (maskEdges n source)) (graph (maskEdges n target))) :
    maskFingerprint n source = maskFingerprint n target := by
  classical
  obtain ⟨f,hf⟩ := hIso
  let iso : graph (maskEdges n source) ≃g graph (maskEdges n target) :=
    ⟨f,fun {u v} => (hf u v).symm⟩
  funext d
  simp only [maskFingerprint, sum_finRange]
  refine Fintype.sum_equiv f _ _ (fun v => ?_)
  change (if maskDegree source v = d.val then maskNeighborDegreeWeight source v else 0) =
    if maskDegree target (iso v) = d.val then maskNeighborDegreeWeight target (iso v) else 0
  have h := maskedWeights_iso iso v
  rw [h, maskDegree_correct source, maskDegree_correct target, iso.degree_eq]

def tenWitnessMasks : Fin 12 → ℕ := ![13013412321344,8760641127424,30665963947072,13155346615360,16161880387776,13071584309440,34556757185728,31703949358272,8675479883912,26351342654600,7643796706440,25940104287368]

private def tenFingerprints : Fin 12 → Fin 10 → ℕ := ![
  ![0,0,0,52494336,106172416,19210240,35008512,0,0,0],
  ![0,0,0,905969664,922877952,0,336027648,16986112,0,0],
  ![0,0,0,570556416,2466652160,0,268640256,554246144,0,0],
  ![0,0,0,605159424,588259328,606146560,272842752,19013632,0,0],
  ![0,0,0,4325376,55713792,59064320,3342336,0,0,0],
  ![0,0,0,19070976,40906752,59187200,3280896,0,0,0],
  ![0,0,285212672,1343225856,0,1629491200,1074790656,3294646528,0,0],
  ![0,0,0,20054016,24256512,73871360,4263936,0,0,0],
  ![0,0,0,20054016,57679872,42414080,2297856,0,0,0],
  ![0,0,4295032832,0,8613134592,17253662720,4299227136,0,21102848,0],
  ![0,0,0,20054016,39985152,59125760,3280896,0,0,0],
  ![0,0,0,101842944,51519488,50401280,204693504,0,0,0]
]

def tenWitnessGraph (i : Fin 12) : SimpleGraph (Fin 10) := graph (maskEdges 10 (tenWitnessMasks i))

private theorem fingerprints_checked : ∀ i d, maskFingerprint 10 (tenWitnessMasks i) d =
    tenFingerprints i d := by decide +kernel

private theorem fingerprints_distinct : ∀ i j, tenFingerprints i = tenFingerprints j → i = j := by
  decide +kernel

theorem ten_witnesses_distinct (i j : Fin 12) (h : weissIsomorphic (tenWitnessGraph i) (tenWitnessGraph j)) :
    i = j := by
  apply fingerprints_distinct
  funext d
  rw [← fingerprints_checked, ← fingerprints_checked]
  exact congrFun (fingerprint_invariant h) d

#print axioms ten_witnesses_distinct

end WeissExecutableCount
