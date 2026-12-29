import WeissExecutableSmall
import WeissExtensionCertificate

open scoped Sym2

namespace WeissExecutableCount

def reps0 : EdgeSets 0 := [edgeList []]

theorem cover0 : coverGraphs reps0 := by
  intro G
  refine ⟨edgeList [], by simp [reps0], Equiv.refl _, fun u => u.elim0⟩

def reps1 : EdgeSets 1 := [
  edgeList []]

private def rows1_0 : List (ExtensionRow 0) := [
  ⟨[],0,[0]⟩]

private theorem passes1_0 : checkExtensions (edgeList []) reps1 rows1_0 = true := by
  decide +kernel

theorem cover1 : coverGraphs reps1 := by
  apply cover_next reps0 _ cover0
  intro E hE N
  simp only [reps0, List.mem_cons, List.not_mem_nil, or_false] at hE
  subst E
  exact checkExtensions_sound _ _ _ passes1_0 N

def reps2 : EdgeSets 2 := [
  edgeList [],
  edgeList [(0,1)]]

private def rows2_0 : List (ExtensionRow 1) := [
  ⟨[],0,[0,1]⟩,
  ⟨[0],1,[0,1]⟩]

private theorem passes2_0 : checkExtensions (edgeList []) reps2 rows2_0 = true := by
  decide +kernel

theorem cover2 : coverGraphs reps2 := by
  apply cover_next reps1 _ cover1
  intro E hE N
  simp only [reps1, List.mem_cons, List.not_mem_nil, or_false] at hE
  subst E
  exact checkExtensions_sound _ _ _ passes2_0 N

def reps3 : EdgeSets 3 := [
  edgeList [],
  edgeList [(0,2)],
  edgeList [(0,2),(1,2)],
  edgeList [(0,1),(0,2),(1,2)]]

private def rows3_0 : List (ExtensionRow 2) := [
  ⟨[],0,[0,1,2]⟩,
  ⟨[0],1,[0,1,2]⟩,
  ⟨[1],1,[1,0,2]⟩,
  ⟨[0,1],2,[0,1,2]⟩]
private def rows3_1 : List (ExtensionRow 2) := [
  ⟨[],1,[0,2,1]⟩,
  ⟨[0],2,[2,0,1]⟩,
  ⟨[1],2,[0,2,1]⟩,
  ⟨[0,1],3,[0,1,2]⟩]

private theorem passes3_0 : checkExtensions (edgeList []) reps3 rows3_0 = true := by
  decide +kernel
private theorem passes3_1 : checkExtensions (edgeList [(0,1)]) reps3 rows3_1 = true := by
  decide +kernel

theorem cover3 : coverGraphs reps3 := by
  apply cover_next reps2 _ cover2
  intro E hE N
  simp only [reps2, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · exact checkExtensions_sound _ _ _ passes3_0 N
  · exact checkExtensions_sound _ _ _ passes3_1 N

def reps4 : EdgeSets 4 := [
  edgeList [],
  edgeList [(0,3)],
  edgeList [(0,3),(1,3)],
  edgeList [(0,3),(1,3),(2,3)],
  edgeList [(0,2),(1,3)],
  edgeList [(0,2),(0,3),(1,3)],
  edgeList [(0,2),(0,3),(2,3)],
  edgeList [(0,2),(0,3),(1,3),(2,3)],
  edgeList [(0,2),(1,2),(0,3),(1,3)],
  edgeList [(0,2),(1,2),(0,3),(1,3),(2,3)],
  edgeList [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]]

private def rows4_0 : List (ExtensionRow 3) := [
  ⟨[],0,[0,1,2,3]⟩,
  ⟨[0],1,[0,1,2,3]⟩,
  ⟨[1],1,[1,0,2,3]⟩,
  ⟨[0,1],2,[0,1,2,3]⟩,
  ⟨[2],1,[1,2,0,3]⟩,
  ⟨[0,2],2,[0,2,1,3]⟩,
  ⟨[1,2],2,[2,0,1,3]⟩,
  ⟨[0,1,2],3,[0,1,2,3]⟩]
private def rows4_1 : List (ExtensionRow 3) := [
  ⟨[],1,[0,1,3,2]⟩,
  ⟨[0],2,[3,2,0,1]⟩,
  ⟨[1],4,[0,1,2,3]⟩,
  ⟨[0,1],5,[0,1,2,3]⟩,
  ⟨[2],2,[0,2,3,1]⟩,
  ⟨[0,2],6,[0,1,2,3]⟩,
  ⟨[1,2],5,[1,2,3,0]⟩,
  ⟨[0,1,2],7,[0,1,2,3]⟩]
private def rows4_2 : List (ExtensionRow 3) := [
  ⟨[],2,[0,1,3,2]⟩,
  ⟨[0],5,[0,1,3,2]⟩,
  ⟨[1],5,[1,0,3,2]⟩,
  ⟨[0,1],8,[0,1,2,3]⟩,
  ⟨[2],3,[0,1,3,2]⟩,
  ⟨[0,2],7,[0,1,3,2]⟩,
  ⟨[1,2],7,[1,0,3,2]⟩,
  ⟨[0,1,2],9,[0,1,2,3]⟩]
private def rows4_3 : List (ExtensionRow 3) := [
  ⟨[],6,[0,2,3,1]⟩,
  ⟨[0],7,[3,0,2,1]⟩,
  ⟨[1],7,[0,3,2,1]⟩,
  ⟨[0,1],9,[2,3,0,1]⟩,
  ⟨[2],7,[0,2,3,1]⟩,
  ⟨[0,2],9,[2,0,3,1]⟩,
  ⟨[1,2],9,[0,2,3,1]⟩,
  ⟨[0,1,2],10,[0,1,2,3]⟩]

private theorem passes4_0 : checkExtensions (edgeList []) reps4 rows4_0 = true := by
  decide +kernel
private theorem passes4_1 : checkExtensions (edgeList [(0,2)]) reps4 rows4_1 = true := by
  decide +kernel
private theorem passes4_2 : checkExtensions (edgeList [(0,2),(1,2)]) reps4 rows4_2 = true := by
  decide +kernel
private theorem passes4_3 : checkExtensions (edgeList [(0,1),(0,2),(1,2)]) reps4 rows4_3 = true := by
  decide +kernel

theorem cover4 : coverGraphs reps4 := by
  apply cover_next reps3 _ cover3
  intro E hE N
  simp only [reps3, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl
  · exact checkExtensions_sound _ _ _ passes4_0 N
  · exact checkExtensions_sound _ _ _ passes4_1 N
  · exact checkExtensions_sound _ _ _ passes4_2 N
  · exact checkExtensions_sound _ _ _ passes4_3 N

def reps5 : EdgeSets 5 := [
  edgeList [],
  edgeList [(0,4)],
  edgeList [(0,4),(1,4)],
  edgeList [(0,4),(1,4),(2,4)],
  edgeList [(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,3),(1,4)],
  edgeList [(0,3),(0,4),(1,4)],
  edgeList [(0,3),(1,4),(2,4)],
  edgeList [(0,3),(0,4),(1,4),(2,4)],
  edgeList [(0,3),(0,4),(3,4)],
  edgeList [(0,3),(0,4),(1,4),(3,4)],
  edgeList [(0,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,3),(1,3),(0,4),(1,4)],
  edgeList [(0,3),(1,3),(0,4),(2,4)],
  edgeList [(0,3),(1,3),(0,4),(1,4),(2,4)],
  edgeList [(0,3),(1,3),(0,4),(1,4),(3,4)],
  edgeList [(0,3),(1,3),(0,4),(2,4),(3,4)],
  edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4)],
  edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,2),(1,3),(0,4),(2,4)],
  edgeList [(0,2),(1,3),(0,4),(1,4),(2,4)],
  edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,2),(0,3),(1,3),(1,4),(2,4)],
  edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4)],
  edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4)],
  edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4)],
  edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4)],
  edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)],
  edgeList [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)]]

private def rows5_0 : List (ExtensionRow 4) := [
  ⟨[],0,[0,1,2,3,4]⟩,
  ⟨[0],1,[0,1,2,3,4]⟩,
  ⟨[1],1,[1,0,2,3,4]⟩,
  ⟨[0,1],2,[0,1,2,3,4]⟩,
  ⟨[2],1,[1,2,0,3,4]⟩,
  ⟨[0,2],2,[0,2,1,3,4]⟩,
  ⟨[1,2],2,[2,0,1,3,4]⟩,
  ⟨[0,1,2],3,[0,1,2,3,4]⟩,
  ⟨[3],1,[1,2,3,0,4]⟩,
  ⟨[0,3],2,[0,2,3,1,4]⟩,
  ⟨[1,3],2,[2,0,3,1,4]⟩,
  ⟨[0,1,3],3,[0,1,3,2,4]⟩,
  ⟨[2,3],2,[2,3,0,1,4]⟩,
  ⟨[0,2,3],3,[0,3,1,2,4]⟩,
  ⟨[1,2,3],3,[3,0,1,2,4]⟩,
  ⟨[0,1,2,3],4,[0,1,2,3,4]⟩]
private def rows5_1 : List (ExtensionRow 4) := [
  ⟨[],1,[0,1,2,4,3]⟩,
  ⟨[0],2,[4,2,3,0,1]⟩,
  ⟨[1],5,[0,1,2,3,4]⟩,
  ⟨[0,1],6,[0,1,2,3,4]⟩,
  ⟨[2],5,[0,2,1,3,4]⟩,
  ⟨[0,2],6,[0,2,1,3,4]⟩,
  ⟨[1,2],7,[0,1,2,3,4]⟩,
  ⟨[0,1,2],8,[0,1,2,3,4]⟩,
  ⟨[3],2,[0,2,3,4,1]⟩,
  ⟨[0,3],9,[0,1,2,3,4]⟩,
  ⟨[1,3],6,[1,3,2,4,0]⟩,
  ⟨[0,1,3],10,[0,1,2,3,4]⟩,
  ⟨[2,3],6,[1,2,3,4,0]⟩,
  ⟨[0,2,3],10,[0,2,1,3,4]⟩,
  ⟨[1,2,3],8,[3,1,2,0,4]⟩,
  ⟨[0,1,2,3],11,[0,1,2,3,4]⟩]
private def rows5_2 : List (ExtensionRow 4) := [
  ⟨[],2,[0,1,2,4,3]⟩,
  ⟨[0],6,[0,1,2,4,3]⟩,
  ⟨[1],6,[1,0,2,4,3]⟩,
  ⟨[0,1],12,[0,1,2,3,4]⟩,
  ⟨[2],7,[1,2,0,4,3]⟩,
  ⟨[0,2],13,[0,1,2,3,4]⟩,
  ⟨[1,2],13,[1,0,2,3,4]⟩,
  ⟨[0,1,2],14,[0,1,2,3,4]⟩,
  ⟨[3],3,[0,1,3,4,2]⟩,
  ⟨[0,3],10,[0,1,2,4,3]⟩,
  ⟨[1,3],10,[1,0,2,4,3]⟩,
  ⟨[0,1,3],15,[0,1,2,3,4]⟩,
  ⟨[2,3],8,[1,2,3,4,0]⟩,
  ⟨[0,2,3],16,[0,1,2,3,4]⟩,
  ⟨[1,2,3],16,[1,0,2,3,4]⟩,
  ⟨[0,1,2,3],17,[0,1,2,3,4]⟩]
private def rows5_3 : List (ExtensionRow 4) := [
  ⟨[],3,[0,1,2,4,3]⟩,
  ⟨[0],8,[0,1,2,4,3]⟩,
  ⟨[1],8,[1,0,2,4,3]⟩,
  ⟨[0,1],14,[0,1,2,4,3]⟩,
  ⟨[2],8,[1,2,0,4,3]⟩,
  ⟨[0,2],14,[0,2,1,4,3]⟩,
  ⟨[1,2],14,[2,0,1,4,3]⟩,
  ⟨[0,1,2],18,[0,1,2,3,4]⟩,
  ⟨[3],4,[0,1,2,4,3]⟩,
  ⟨[0,3],11,[0,1,2,4,3]⟩,
  ⟨[1,3],11,[1,0,2,4,3]⟩,
  ⟨[0,1,3],17,[0,1,2,4,3]⟩,
  ⟨[2,3],11,[1,2,0,4,3]⟩,
  ⟨[0,2,3],17,[0,2,1,4,3]⟩,
  ⟨[1,2,3],17,[2,0,1,4,3]⟩,
  ⟨[0,1,2,3],19,[0,1,2,3,4]⟩]
private def rows5_4 : List (ExtensionRow 4) := [
  ⟨[],5,[0,1,3,4,2]⟩,
  ⟨[0],7,[4,0,1,3,2]⟩,
  ⟨[1],7,[0,4,3,1,2]⟩,
  ⟨[0,1],13,[3,4,1,2,0]⟩,
  ⟨[2],7,[1,0,4,3,2]⟩,
  ⟨[0,2],20,[0,1,2,3,4]⟩,
  ⟨[1,2],13,[1,4,3,2,0]⟩,
  ⟨[0,1,2],21,[0,1,2,3,4]⟩,
  ⟨[3],7,[0,1,3,4,2]⟩,
  ⟨[0,3],13,[3,2,1,4,0]⟩,
  ⟨[1,3],20,[1,0,3,2,4]⟩,
  ⟨[0,1,3],21,[1,0,3,2,4]⟩,
  ⟨[2,3],13,[1,2,3,4,0]⟩,
  ⟨[0,2,3],21,[0,3,2,1,4]⟩,
  ⟨[1,2,3],21,[3,0,1,2,4]⟩,
  ⟨[0,1,2,3],22,[0,1,2,3,4]⟩]
private def rows5_5 : List (ExtensionRow 4) := [
  ⟨[],6,[0,1,3,4,2]⟩,
  ⟨[0],8,[4,3,1,0,2]⟩,
  ⟨[1],13,[3,4,1,0,2]⟩,
  ⟨[0,1],14,[4,3,2,0,1]⟩,
  ⟨[2],13,[0,1,4,3,2]⟩,
  ⟨[0,2],21,[4,3,0,1,2]⟩,
  ⟨[1,2],23,[0,1,2,3,4]⟩,
  ⟨[0,1,2],24,[0,1,2,3,4]⟩,
  ⟨[3],8,[0,1,3,4,2]⟩,
  ⟨[0,3],16,[3,2,1,4,0]⟩,
  ⟨[1,3],21,[1,0,3,4,2]⟩,
  ⟨[0,1,3],25,[0,1,2,3,4]⟩,
  ⟨[2,3],14,[0,2,3,4,1]⟩,
  ⟨[0,2,3],25,[3,2,1,0,4]⟩,
  ⟨[1,2,3],24,[1,2,3,4,0]⟩,
  ⟨[0,1,2,3],26,[0,1,2,3,4]⟩]
private def rows5_6 : List (ExtensionRow 4) := [
  ⟨[],9,[0,1,3,4,2]⟩,
  ⟨[0],10,[4,2,0,3,1]⟩,
  ⟨[1],20,[0,1,2,4,3]⟩,
  ⟨[0,1],21,[4,3,0,2,1]⟩,
  ⟨[2],10,[0,2,4,3,1]⟩,
  ⟨[0,2],15,[3,2,4,0,1]⟩,
  ⟨[1,2],21,[0,3,4,2,1]⟩,
  ⟨[0,1,2],25,[3,2,4,1,0]⟩,
  ⟨[3],10,[0,2,3,4,1]⟩,
  ⟨[0,3],15,[3,2,0,4,1]⟩,
  ⟨[1,3],21,[0,3,2,4,1]⟩,
  ⟨[0,1,3],25,[3,2,1,4,0]⟩,
  ⟨[2,3],15,[0,2,3,4,1]⟩,
  ⟨[0,2,3],27,[0,1,2,3,4]⟩,
  ⟨[1,2,3],25,[1,2,3,4,0]⟩,
  ⟨[0,1,2,3],28,[0,1,2,3,4]⟩]
private def rows5_7 : List (ExtensionRow 4) := [
  ⟨[],10,[0,1,3,4,2]⟩,
  ⟨[0],16,[3,2,0,4,1]⟩,
  ⟨[1],21,[0,1,2,4,3]⟩,
  ⟨[0,1],24,[0,1,2,4,3]⟩,
  ⟨[2],16,[0,1,4,3,2]⟩,
  ⟨[0,2],25,[3,2,4,0,1]⟩,
  ⟨[1,2],24,[2,1,0,4,3]⟩,
  ⟨[0,1,2],29,[0,1,2,3,4]⟩,
  ⟨[3],11,[0,1,3,4,2]⟩,
  ⟨[0,3],17,[3,2,0,4,1]⟩,
  ⟨[1,3],22,[0,1,2,4,3]⟩,
  ⟨[0,1,3],26,[0,1,2,4,3]⟩,
  ⟨[2,3],17,[0,2,3,4,1]⟩,
  ⟨[0,2,3],28,[0,1,2,4,3]⟩,
  ⟨[1,2,3],26,[1,2,3,4,0]⟩,
  ⟨[0,1,2,3],30,[0,1,2,3,4]⟩]
private def rows5_8 : List (ExtensionRow 4) := [
  ⟨[],12,[0,1,3,4,2]⟩,
  ⟨[0],14,[4,3,0,1,2]⟩,
  ⟨[1],14,[3,4,0,1,2]⟩,
  ⟨[0,1],18,[3,4,0,1,2]⟩,
  ⟨[2],14,[0,1,4,3,2]⟩,
  ⟨[0,2],24,[0,1,4,3,2]⟩,
  ⟨[1,2],24,[1,0,4,3,2]⟩,
  ⟨[0,1,2],29,[3,4,0,1,2]⟩,
  ⟨[3],14,[0,1,3,4,2]⟩,
  ⟨[0,3],24,[0,1,3,4,2]⟩,
  ⟨[1,3],24,[1,0,3,4,2]⟩,
  ⟨[0,1,3],29,[3,4,1,0,2]⟩,
  ⟨[2,3],18,[0,1,3,4,2]⟩,
  ⟨[0,2,3],29,[0,1,3,4,2]⟩,
  ⟨[1,2,3],29,[1,0,3,4,2]⟩,
  ⟨[0,1,2,3],31,[0,1,2,3,4]⟩]
private def rows5_9 : List (ExtensionRow 4) := [
  ⟨[],15,[0,1,3,4,2]⟩,
  ⟨[0],25,[0,1,3,4,2]⟩,
  ⟨[1],25,[1,0,3,4,2]⟩,
  ⟨[0,1],29,[3,4,0,2,1]⟩,
  ⟨[2],17,[0,1,4,3,2]⟩,
  ⟨[0,2],26,[0,1,4,3,2]⟩,
  ⟨[1,2],26,[1,0,4,3,2]⟩,
  ⟨[0,1,2],31,[0,1,4,2,3]⟩,
  ⟨[3],17,[0,1,3,4,2]⟩,
  ⟨[0,3],26,[0,1,3,4,2]⟩,
  ⟨[1,3],26,[1,0,3,4,2]⟩,
  ⟨[0,1,3],31,[0,1,2,4,3]⟩,
  ⟨[2,3],19,[0,1,3,4,2]⟩,
  ⟨[0,2,3],30,[0,1,3,4,2]⟩,
  ⟨[1,2,3],30,[1,0,3,4,2]⟩,
  ⟨[0,1,2,3],32,[0,1,2,3,4]⟩]
private def rows5_10 : List (ExtensionRow 4) := [
  ⟨[],27,[0,2,3,4,1]⟩,
  ⟨[0],28,[4,0,2,3,1]⟩,
  ⟨[1],28,[0,4,2,3,1]⟩,
  ⟨[0,1],30,[3,4,0,2,1]⟩,
  ⟨[2],28,[0,2,4,3,1]⟩,
  ⟨[0,2],30,[3,0,4,2,1]⟩,
  ⟨[1,2],30,[0,3,4,2,1]⟩,
  ⟨[0,1,2],32,[2,3,4,0,1]⟩,
  ⟨[3],28,[0,2,3,4,1]⟩,
  ⟨[0,3],30,[3,0,2,4,1]⟩,
  ⟨[1,3],30,[0,3,2,4,1]⟩,
  ⟨[0,1,3],32,[2,3,0,4,1]⟩,
  ⟨[2,3],30,[0,2,3,4,1]⟩,
  ⟨[0,2,3],32,[2,0,3,4,1]⟩,
  ⟨[1,2,3],32,[0,2,3,4,1]⟩,
  ⟨[0,1,2,3],33,[0,1,2,3,4]⟩]

private theorem passes5_0 : checkExtensions (edgeList []) reps5 rows5_0 = true := by
  decide +kernel
private theorem passes5_1 : checkExtensions (edgeList [(0,3)]) reps5 rows5_1 = true := by
  decide +kernel
private theorem passes5_2 : checkExtensions (edgeList [(0,3),(1,3)]) reps5 rows5_2 = true := by
  decide +kernel
private theorem passes5_3 : checkExtensions (edgeList [(0,3),(1,3),(2,3)]) reps5 rows5_3 = true := by
  decide +kernel
private theorem passes5_4 : checkExtensions (edgeList [(0,2),(1,3)]) reps5 rows5_4 = true := by
  decide +kernel
private theorem passes5_5 : checkExtensions (edgeList [(0,2),(0,3),(1,3)]) reps5 rows5_5 = true := by
  decide +kernel
private theorem passes5_6 : checkExtensions (edgeList [(0,2),(0,3),(2,3)]) reps5 rows5_6 = true := by
  decide +kernel
private theorem passes5_7 : checkExtensions (edgeList [(0,2),(0,3),(1,3),(2,3)]) reps5 rows5_7 = true := by
  decide +kernel
private theorem passes5_8 : checkExtensions (edgeList [(0,2),(1,2),(0,3),(1,3)]) reps5 rows5_8 = true := by
  decide +kernel
private theorem passes5_9 : checkExtensions (edgeList [(0,2),(1,2),(0,3),(1,3),(2,3)]) reps5 rows5_9 = true := by
  decide +kernel
private theorem passes5_10 : checkExtensions (edgeList [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]) reps5 rows5_10 = true := by
  decide +kernel

theorem cover5 : coverGraphs reps5 := by
  apply cover_next reps4 _ cover4
  intro E hE N
  simp only [reps4, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkExtensions_sound _ _ _ passes5_0 N
  · exact checkExtensions_sound _ _ _ passes5_1 N
  · exact checkExtensions_sound _ _ _ passes5_2 N
  · exact checkExtensions_sound _ _ _ passes5_3 N
  · exact checkExtensions_sound _ _ _ passes5_4 N
  · exact checkExtensions_sound _ _ _ passes5_5 N
  · exact checkExtensions_sound _ _ _ passes5_6 N
  · exact checkExtensions_sound _ _ _ passes5_7 N
  · exact checkExtensions_sound _ _ _ passes5_8 N
  · exact checkExtensions_sound _ _ _ passes5_9 N
  · exact checkExtensions_sound _ _ _ passes5_10 N


theorem order_five : weissClasses 5 0 := by
  refine no_halves_of_list_cover reps5 cover5 ?_ ?_
  · decide +kernel
  · decide +kernel

#print axioms order_five

end WeissExecutableCount
