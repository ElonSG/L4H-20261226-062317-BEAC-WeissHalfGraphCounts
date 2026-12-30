import WeissRootComponentCount
import WeissSubsetConvolution

open scoped BigOperators

namespace WeissExecutableCount

private def oldVertex (n : ℕ) : Fin n ↪ Fin (n+2) :=
  Fin.castSuccEmb.trans Fin.castSuccEmb

private def rootX (n : ℕ) : Fin (n+2) := (Fin.last n).castSucc
private def rootY (n : ℕ) : Fin (n+2) := Fin.last (n+1)

private theorem splitVertex {n : ℕ} (u : Fin (n+2)) :
    (∃ v, u = oldVertex n v) ∨ u = rootX n ∨ u = rootY n := by
  rcases Fin.eq_castSucc_or_eq_last u with (⟨w,rfl⟩ | rfl)
  · rcases Fin.eq_castSucc_or_eq_last w with (⟨v,rfl⟩ | rfl)
    · exact .inl ⟨v,rfl⟩
    · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem rootX_ne_old {n : ℕ} (v : Fin n) :
    rootX n ≠ oldVertex n v := by
  intro h
  apply Fin.castSucc_ne_last v
  exact (Fin.castSucc_injective _ h).symm

private theorem rootY_ne_old {n : ℕ} (v : Fin n) :
    rootY n ≠ oldVertex n v :=
  (Fin.castSucc_ne_last v.castSucc).symm

private theorem rootX_ne_rootY (n : ℕ) : rootX n ≠ rootY n :=
  Fin.castSucc_ne_last (Fin.last n)

private def oldLift {n : ℕ} (S : VertexSet n) : VertexSet (n+2) :=
  S.map (oldVertex n)

private def withX {n : ℕ} (S : VertexSet n) : VertexSet (n+2) :=
  insert (rootX n) (oldLift S)

private def withY {n : ℕ} (S : VertexSet n) : VertexSet (n+2) :=
  insert (rootY n) (oldLift S)

private def withBoth {n : ℕ} (S : VertexSet n) : VertexSet (n+2) :=
  insert (rootX n) (withY S)

@[simp] private theorem old_mem_oldLift {n : ℕ} (S : VertexSet n) (v : Fin n) :
    oldVertex n v ∈ oldLift S ↔ v ∈ S :=
  Finset.mem_map' (oldVertex n)

@[simp] private theorem not_rootX_oldLift {n : ℕ} (S : VertexSet n) :
    rootX n ∉ oldLift S := by
  simp [oldLift, Finset.mem_map, eq_comm, rootX_ne_old]

@[simp] private theorem not_rootY_oldLift {n : ℕ} (S : VertexSet n) :
    rootY n ∉ oldLift S := by
  simp [oldLift, Finset.mem_map, eq_comm, rootY_ne_old]

@[simp] private theorem old_mem_withX {n : ℕ} (S : VertexSet n) (v : Fin n) :
    oldVertex n v ∈ withX S ↔ v ∈ S := by
  simp [withX, (rootX_ne_old v).symm]

@[simp] private theorem old_mem_withY {n : ℕ} (S : VertexSet n) (v : Fin n) :
    oldVertex n v ∈ withY S ↔ v ∈ S := by
  simp [withY, (rootY_ne_old v).symm]

@[simp] private theorem old_mem_withBoth {n : ℕ} (S : VertexSet n) (v : Fin n) :
    oldVertex n v ∈ withBoth S ↔ v ∈ S := by
  simp [withBoth, (rootX_ne_old v).symm]

private theorem both_diff_both {n : ℕ} (S T : VertexSet n) :
    withBoth S \ withBoth T = oldLift (S \ T) := by
  ext u
  rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
  · simp
  · simp [withBoth]
  · simp [withBoth, withY]

private theorem both_diff_X {n : ℕ} (S T : VertexSet n) :
    withBoth S \ withX T = withY (S \ T) := by
  ext u
  rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
  · simp
  · simp [withBoth, withX, withY, rootX_ne_rootY]
  · simp [withBoth, withX, withY, (rootX_ne_rootY n).symm]

private theorem withBoth_injective {n : ℕ} : Function.Injective (@withBoth n) := by
  intro S T h
  ext u
  rw [← old_mem_withBoth S u, h, old_mem_withBoth T u]

private theorem withX_injective {n : ℕ} : Function.Injective (@withX n) := by
  intro S T h
  ext u
  rw [← old_mem_withX S u, h, old_mem_withX T u]

private theorem both_subsets {n : ℕ} (S : VertexSet n) :
    rootSubsets (withBoth S) (rootX n) = S.powerset.image withBoth ∪ S.powerset.image withX := by
  ext U
  rw [rootSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨hU,hr⟩
    let T := S.filter (fun v => oldVertex n v ∈ U)
    have hT : T ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    by_cases hy : rootY n ∈ U
    · left
      refine ⟨T,hT,?_⟩
      ext u
      rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
      · simp only [old_mem_withBoth, T, Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨(old_mem_withBoth S v).mp (hU h),h⟩⟩
      · simp [withBoth, hr]
      · simp [withBoth, withY, hy]
    · right
      refine ⟨T,hT,?_⟩
      ext u
      rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
      · simp only [old_mem_withX, T, Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨(old_mem_withBoth S v).mp (hU h),h⟩⟩
      · simp [withX, hr]
      · simp [withX, (rootX_ne_rootY n).symm, hy]
  · rintro (⟨T,hT,rfl⟩ | ⟨T,hT,rfl⟩)
    all_goals
      refine ⟨?_, by simp [withBoth, withX]⟩
      intro u hu
      rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
      · simp only [old_mem_withX, old_mem_withBoth] at hu ⊢
        exact Finset.mem_powerset.mp hT hu
      · simp [withBoth]
      · simp [withBoth, withY]

private theorem both_subsets_disjoint {n : ℕ} (S : VertexSet n) :
    Disjoint (S.powerset.image withBoth) (S.powerset.image withX) := by
  refine Finset.disjoint_left.mpr ?_
  intro U hU hV
  rcases Finset.mem_image.mp hU with ⟨T,_,rfl⟩
  rcases Finset.mem_image.mp hV with ⟨V,_,h⟩
  have hy : rootY n ∈ withBoth T := by simp [withBoth, withY]
  rw [← h] at hy
  simp [withX, (rootX_ne_rootY n).symm] at hy

def oldWeight {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  2^(internal (oldLift S) E).card

def weightWithX {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  2^(internal (withX S) E).card

def weightWithY {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  2^(internal (withY S) E).card

def weightWithBoth {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  2^(internal (withBoth S) E).card

def connectedWithX {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  connectedCountOn (withX S) E

def connectedWithY {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  connectedCountOn (withY S) E

def connectedWithBoth {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) : ℤ :=
  connectedCountOn (withBoth S) E

theorem two_root_component_split {n : ℕ} (E : EdgeSet (n+2)) :
    weightWithBoth E =
      subsetConvolution (connectedWithBoth E) (oldWeight E) +
      subsetConvolution (connectedWithX E) (weightWithY E) := by
  funext S
  have hr : rootX n ∈ withBoth S := by simp [withBoth]
  have h := component_count_sum E hr
  rw [both_subsets, Finset.sum_union (both_subsets_disjoint S)] at h
  rw [Finset.sum_image (fun a _ b _ hab => withBoth_injective hab),
    Finset.sum_image (fun a _ b _ hab => withX_injective hab)] at h
  simp only [both_diff_both, both_diff_X] at h
  simpa only [Pi.add_apply, weightWithBoth, connectedWithBoth, connectedWithX, oldWeight,
    weightWithY, subsetConvolution, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_sum, Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℤ)) h

private theorem Y_diff_Y {n : ℕ} (S T : VertexSet n) :
    withY S \ withY T = oldLift (S \ T) := by
  ext u
  rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
  · simp
  · simp [withY, rootX_ne_rootY]
  · simp [withY]

private theorem withY_injective {n : ℕ} : Function.Injective (@withY n) := by
  intro S T h
  ext u
  rw [← old_mem_withY S u,h,old_mem_withY T u]

private theorem Y_subsets {n : ℕ} (S : VertexSet n) :
    rootSubsets (withY S) (rootY n) = S.powerset.image withY := by
  ext U
  rw [rootSubsets,Finset.mem_filter,Finset.mem_powerset,Finset.mem_image]
  constructor
  · rintro ⟨hU,hr⟩
    let T := S.filter (fun v => oldVertex n v ∈ U)
    refine ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    ext u
    rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
    · simp only [old_mem_withY,T,Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(old_mem_withY S v).mp (hU h),h⟩⟩
    · constructor
      · simp [withY,rootX_ne_rootY]
      · intro hu
        have hh := hU hu
        simp [withY,rootX_ne_rootY] at hh
    · simp [withY,hr]
  · rintro ⟨T,hT,rfl⟩
    refine ⟨?_, by simp [withY]⟩
    intro u hu
    rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
    · simp only [old_mem_withY] at hu ⊢
      exact Finset.mem_powerset.mp hT hu
    · simp [withY,rootX_ne_rootY] at hu
    · simp [withY]

theorem rootY_component_split {n : ℕ} (E : EdgeSet (n+2)) :
    subsetConvolution (connectedWithY E) (oldWeight E) = weightWithY E := by
  funext S
  have hr : rootY n ∈ withY S := by simp [withY]
  have h := component_count_sum E hr
  rw [Y_subsets, Finset.sum_image (fun a _ b _ hab => withY_injective hab)] at h
  simp only [Y_diff_Y] at h
  simpa only [weightWithY,connectedWithY,oldWeight,subsetConvolution,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sum,Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℤ)) h.symm

private theorem oldLift_eq_doubleMap {n : ℕ} (S : VertexSet n) :
    oldLift S = (S.map Fin.castSuccEmb).map Fin.castSuccEmb := by
  rw [Finset.map_map]
  rfl

theorem oldWeight_lifted {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) :
    oldWeight E S = 2^(internal ((S.map Fin.castSuccEmb).map Fin.castSuccEmb) E).card := by
  rw [oldWeight, oldLift_eq_doubleMap]

theorem weightWithX_lifted {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) :
    weightWithX E S =
      2^(internal (insert (Fin.last n).castSucc ((S.map Fin.castSuccEmb).map Fin.castSuccEmb)) E).card := by
  rw [weightWithX, withX, oldLift_eq_doubleMap]
  rfl

theorem weightWithY_lifted {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) :
    weightWithY E S =
      2^(internal (insert (Fin.last (n+1)) ((S.map Fin.castSuccEmb).map Fin.castSuccEmb)) E).card := by
  rw [weightWithY, withY, oldLift_eq_doubleMap]
  rfl

theorem weightWithBoth_lifted {n : ℕ} (E : EdgeSet (n+2)) (S : VertexSet n) :
    weightWithBoth E S =
      2^(internal (insert (Fin.last n).castSucc
        (insert (Fin.last (n+1)) ((S.map Fin.castSuccEmb).map Fin.castSuccEmb))) E).card := by
  rw [weightWithBoth, withBoth, withY, oldLift_eq_doubleMap]
  rfl

private theorem X_diff_X {n : ℕ} (S T : VertexSet n) :
    withX S \ withX T = oldLift (S \ T) := by
  ext u
  rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
  · simp
  · simp [withX]
  · simp [withX, (rootX_ne_rootY n).symm]

private theorem X_subsets {n : ℕ} (S : VertexSet n) :
    rootSubsets (withX S) (rootX n) = S.powerset.image withX := by
  ext U
  rw [rootSubsets,Finset.mem_filter,Finset.mem_powerset,Finset.mem_image]
  constructor
  · rintro ⟨hU,hr⟩
    let T := S.filter (fun v => oldVertex n v ∈ U)
    refine ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    ext u
    rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
    · simp only [old_mem_withX,T,Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(old_mem_withX S v).mp (hU h),h⟩⟩
    · simp [withX,hr]
    · constructor
      · simp [withX,(rootX_ne_rootY n).symm]
      · intro hu
        have hh := hU hu
        simp [withX,(rootX_ne_rootY n).symm] at hh
  · rintro ⟨T,hT,rfl⟩
    refine ⟨?_, by simp [withX]⟩
    intro u hu
    rcases splitVertex u with (⟨v,rfl⟩ | rfl | rfl)
    · simp only [old_mem_withX] at hu ⊢
      exact Finset.mem_powerset.mp hT hu
    · simp [withX]
    · simp [withX,(rootX_ne_rootY n).symm] at hu

theorem rootX_component_split {n : ℕ} (E : EdgeSet (n+2)) :
    subsetConvolution (connectedWithX E) (oldWeight E) = weightWithX E := by
  funext S
  have hr : rootX n ∈ withX S := by simp [withX]
  have h := component_count_sum E hr
  rw [X_subsets, Finset.sum_image (fun a _ b _ hab => withX_injective hab)] at h
  simp only [X_diff_X] at h
  simpa only [weightWithX,connectedWithX,oldWeight,subsetConvolution,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sum,Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℤ)) h.symm

theorem connectedWithBoth_univ {n : ℕ} (E : EdgeSet (n+2)) :
    connectedWithBoth E Finset.univ = connectedCount E := by
  have hAll : withBoth (Finset.univ : VertexSet n) = Finset.univ := by
    ext v
    rcases splitVertex v with (⟨u,rfl⟩ | rfl | rfl)
    · simp
    · simp [withBoth]
    · simp [withBoth,withY]
  rw [connectedWithBoth,hAll,connectedCountOn_univ]

#print axioms two_root_component_split

end WeissExecutableCount
