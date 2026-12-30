import WeissSixCoverage
import WeissPartialLayers

open scoped Sym2

namespace WeissExecutableCount

private abbrev BoundRow := Finset (Sym2 (Fin 6)) × Option (Finset (Sym2 (Fin 6)))

private def passesBound (row : BoundRow) : Bool :=
  checkNotHalf row.1 row.2

private def chunk0 : List BoundRow := [
  (edgeList [], none),
  (edgeList [(0,5)], none),
  (edgeList [(0,5),(1,5)], none),
  (edgeList [(0,5),(1,5),(2,5)], none),
  (edgeList [(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,5)], none),
  (edgeList [(0,4),(0,5),(1,5)], none),
  (edgeList [(0,4),(1,5),(2,5)], none),
  (edgeList [(0,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,4),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,4),(0,5),(4,5)], none),
  (edgeList [(0,4),(0,5),(1,5),(4,5)], none),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(1,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(2,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,4),(1,4),(2,5),(3,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk1 : List BoundRow := [
  (edgeList [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(2,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(2,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5)], none),
]

private def chunk2 : List BoundRow := [
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(3,5),(4,5)], none),
]

private def chunk3 : List BoundRow := [
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk4 : List BoundRow := [
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk5 : List BoundRow := [
  (edgeList [(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5)], none),
]

private def chunk6 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk7 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk8 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5)], none),
]

private def chunk9 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5)], none),
]

private def chunk10 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk11 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk12 : List BoundRow := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk13 : List BoundRow := [
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5)], none),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk14 : List BoundRow := [
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk15 : List BoundRow := [
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private def chunk16 : List BoundRow := [
  (edgeList [(0,2),(1,3),(0,4),(2,4),(1,5),(3,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(2,5),(4,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5)], none),
]

private def chunk17 : List BoundRow := [
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5)], none),
]

private def chunk18 : List BoundRow := [
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk19 : List BoundRow := [
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk20 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5)], none),
]

private def chunk21 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5)], none),
]

private def chunk22 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5)], none),
]

private def chunk23 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk24 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5)], none),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5)], none),
]

private def chunk25 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk26 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk27 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private def chunk28 : List BoundRow := [
  (edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(2,5),(3,5),(4,5)], none),
]

private def chunk29 : List BoundRow := [
  (edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], none),
]

private def chunk30 : List BoundRow := [
  (edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk31 : List BoundRow := [
  (edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)])),
]

private def chunk32 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5)], none),
]

private def chunk33 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private def chunk34 : List BoundRow := [
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private def chunk35 : List BoundRow := [
  (edgeList [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)], some (edgeList [(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)])),
]

private def chunk36 : List BoundRow := [
  (edgeList [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(1,2),(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private def chunk37 : List BoundRow := [
  (edgeList [(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private def chunk38 : List BoundRow := [
  (edgeList [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)], some (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)])),
]

private theorem valid0 : chunk0.all passesBound = true := by
  decide +kernel

private theorem valid1 : chunk1.all passesBound = true := by
  decide +kernel

private theorem valid2 : chunk2.all passesBound = true := by
  decide +kernel

private theorem valid3 : chunk3.all passesBound = true := by
  decide +kernel

private theorem valid4 : chunk4.all passesBound = true := by
  decide +kernel

private theorem valid5 : chunk5.all passesBound = true := by
  decide +kernel

private theorem valid6 : chunk6.all passesBound = true := by
  decide +kernel

private theorem valid7 : chunk7.all passesBound = true := by
  decide +kernel

private theorem valid8 : chunk8.all passesBound = true := by
  decide +kernel

private theorem valid9 : chunk9.all passesBound = true := by
  decide +kernel

private theorem valid10 : chunk10.all passesBound = true := by
  decide +kernel

private theorem valid11 : chunk11.all passesBound = true := by
  decide +kernel

private theorem valid12 : chunk12.all passesBound = true := by
  decide +kernel

private theorem valid13 : chunk13.all passesBound = true := by
  decide +kernel

private theorem valid14 : chunk14.all passesBound = true := by
  decide +kernel

private theorem valid15 : chunk15.all passesBound = true := by
  decide +kernel

private theorem valid16 : chunk16.all passesBound = true := by
  decide +kernel

private theorem valid17 : chunk17.all passesBound = true := by
  decide +kernel

private theorem valid18 : chunk18.all passesBound = true := by
  decide +kernel

private theorem valid19 : chunk19.all passesBound = true := by
  decide +kernel

private theorem valid20 : chunk20.all passesBound = true := by
  decide +kernel

private theorem valid21 : chunk21.all passesBound = true := by
  decide +kernel

private theorem valid22 : chunk22.all passesBound = true := by
  decide +kernel

private theorem valid23 : chunk23.all passesBound = true := by
  decide +kernel

private theorem valid24 : chunk24.all passesBound = true := by
  decide +kernel

private theorem valid25 : chunk25.all passesBound = true := by
  decide +kernel

private theorem valid26 : chunk26.all passesBound = true := by
  decide +kernel

private theorem valid27 : chunk27.all passesBound = true := by
  decide +kernel

private theorem valid28 : chunk28.all passesBound = true := by
  decide +kernel

private theorem valid29 : chunk29.all passesBound = true := by
  decide +kernel

private theorem valid30 : chunk30.all passesBound = true := by
  decide +kernel

private theorem valid31 : chunk31.all passesBound = true := by
  decide +kernel

private theorem valid32 : chunk32.all passesBound = true := by
  decide +kernel

private theorem valid33 : chunk33.all passesBound = true := by
  decide +kernel

private theorem valid34 : chunk34.all passesBound = true := by
  decide +kernel

private theorem valid35 : chunk35.all passesBound = true := by
  decide +kernel

private theorem valid36 : chunk36.all passesBound = true := by
  decide +kernel

private theorem valid37 : chunk37.all passesBound = true := by
  decide +kernel

private theorem valid38 : chunk38.all passesBound = true := by
  decide +kernel

def bounds6 : List BoundRow :=
  chunk0 ++
  chunk1 ++
  chunk2 ++
  chunk3 ++
  chunk4 ++
  chunk5 ++
  chunk6 ++
  chunk7 ++
  chunk8 ++
  chunk9 ++
  chunk10 ++
  chunk11 ++
  chunk12 ++
  chunk13 ++
  chunk14 ++
  chunk15 ++
  chunk16 ++
  chunk17 ++
  chunk18 ++
  chunk19 ++
  chunk20 ++
  chunk21 ++
  chunk22 ++
  chunk23 ++
  chunk24 ++
  chunk25 ++
  chunk26 ++
  chunk27 ++
  chunk28 ++
  chunk29 ++
  chunk30 ++
  chunk31 ++
  chunk32 ++
  chunk33 ++
  chunk34 ++
  chunk35 ++
  chunk36 ++
  chunk37 ++
  chunk38

private theorem validBounds : bounds6.all passesBound = true := by
  simp only [bounds6, List.all_append, Bool.true_and,
    valid0,
    valid1,
    valid2,
    valid3,
    valid4,
    valid5,
    valid6,
    valid7,
    valid8,
    valid9,
    valid10,
    valid11,
    valid12,
    valid13,
    valid14,
    valid15,
    valid16,
    valid17,
    valid18,
    valid19,
    valid20,
    valid21,
    valid22,
    valid23,
    valid24,
    valid25,
    valid26,
    valid27,
    valid28,
    valid29,
    valid30,
    valid31,
    valid32,
    valid33,
    valid34,
    valid35,
    valid36,
    valid37,
    valid38]
theorem order_six : weissClasses 6 0 := by
  apply no_halves_of_list_cover_zipped bounds6
  · change coverGraphs reps6
    exact cover6
  · decide +kernel
  · exact validBounds

#print axioms order_six

end WeissExecutableCount
