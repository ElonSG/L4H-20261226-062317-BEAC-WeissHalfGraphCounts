import WeissPackedCover8
import WeissPackedRootExample
import WeissEightPageGroup00
import WeissEightPageGroup01
import WeissEightPageGroup02
import WeissEightPageGroup03
import WeissEightPageGroup04
import WeissEightPageGroup05
import WeissEightPageGroup06
import WeissEightPageGroup07
import WeissEightPageGroup08
import WeissEightPageGroup09
import WeissEightPageGroup10
import WeissEightPageGroup11
import WeissEightPageGroup12

open scoped Sym2

namespace WeissExecutableCount

private theorem source8_half : weissHalf (graph (maskEdges 8 source8)) := by
  have hC := packedCountGEjeno
  rw [packedRootCount_eq] at hC
  change connectedCount (maskEdges 8 source8) = 32768 at hC
  apply (half_iff _ (fun e he => edges_iff.mp (maskEdges_loopless source8 he))).mp
  have hCard : (maskEdges 8 source8).card = 16 := by decide +kernel
  rw [half, decide_eq_true_eq, hC, hCard]

  decide

private theorem allPages (i : Fin 97) : ∃ rows, checkSignedPage (packed8[i.val]?.getD #[]) rows = true := by
  fin_cases i
  · exact verifyPage0
  · exact verifyPage1
  · exact verifyPage2
  · exact verifyPage3
  · exact verifyPage4
  · exact verifyPage5
  · exact verifyPage6
  · exact verifyPage7
  · exact verifyPage8
  · exact verifyPage9
  · exact verifyPage10
  · exact verifyPage11
  · exact verifyPage12
  · exact verifyPage13
  · exact verifyPage14
  · exact verifyPage15
  · exact verifyPage16
  · exact verifyPage17
  · exact verifyPage18
  · exact verifyPage19
  · exact verifyPage20
  · exact verifyPage21
  · exact verifyPage22
  · exact verifyPage23
  · exact verifyPage24
  · exact verifyPage25
  · exact verifyPage26
  · exact verifyPage27
  · exact verifyPage28
  · exact verifyPage29
  · exact verifyPage30
  · exact verifyPage31
  · exact verifyPage32
  · exact verifyPage33
  · exact verifyPage34
  · exact verifyPage35
  · exact verifyPage36
  · exact verifyPage37
  · exact verifyPage38
  · exact verifyPage39
  · exact verifyPage40
  · exact verifyPage41
  · exact verifyPage42
  · exact verifyPage43
  · exact verifyPage44
  · exact verifyPage45
  · exact verifyPage46
  · exact verifyPage47
  · exact verifyPage48
  · exact verifyPage49
  · exact verifyPage50
  · exact verifyPage51
  · exact verifyPage52
  · exact verifyPage53
  · exact verifyPage54
  · exact verifyPage55
  · exact verifyPage56
  · exact verifyPage57
  · exact verifyPage58
  · exact verifyPage59
  · exact verifyPage60
  · exact verifyPage61
  · exact verifyPage62
  · exact verifyPage63
  · exact verifyPage64
  · exact verifyPage65
  · exact verifyPage66
  · exact verifyPage67
  · exact verifyPage68
  · exact verifyPage69
  · exact verifyPage70
  · exact verifyPage71
  · exact verifyPage72
  · exact verifyPage73
  · exact verifyPage74
  · exact verifyPage75
  · exact verifyPage76
  · exact verifyPage77
  · exact verifyPage78
  · exact verifyPage79
  · exact verifyPage80
  · exact verifyPage81
  · exact verifyPage82
  · exact verifyPage83
  · exact verifyPage84
  · exact verifyPage85
  · exact verifyPage86
  · exact verifyPage87
  · exact verifyPage88
  · exact verifyPage89
  · exact verifyPage90
  · exact verifyPage91
  · exact verifyPage92
  · exact verifyPage93
  · exact verifyPage94
  · exact verifyPage95
  · exact verifyPage96

theorem order_eight : weissClasses 8 1 := by
  apply classify_signed packedCover8 _ source8_half
  intro page hp
  have hpa : page ∈ packed8 := by simpa using hp
  obtain ⟨i,hi,hGet⟩ := Array.mem_iff_getElem.mp hpa
  have hsize : packed8.size = 97 := by decide +kernel
  have hi97 : i < 97 := hsize ▸ hi
  have hOpt : packed8[i]? = some page := Array.getElem?_eq_some_iff.mpr ⟨hi,hGet⟩
  simpa only [hOpt, Option.getD_some] using allPages ⟨i,hi97⟩

#print axioms order_eight

end WeissExecutableCount
