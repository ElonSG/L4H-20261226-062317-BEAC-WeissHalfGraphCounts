import WeissSevenCoverage
import WeissPackedCoverage00
import WeissPackedCoverage01
import WeissPackedCoverage02
import WeissPackedCoverage03
import WeissPackedCoverage04
import WeissPackedCoverage05
import WeissPackedCoverage06
import WeissPackedCoverage07
import WeissPackedCoverage08
import WeissPackedCoverage09
import WeissPackedCoverage10
import WeissPackedCoverage11
import WeissPackedCoverage12
import WeissPackedCoverage13
import WeissPackedCoverage14
import WeissPackedCoverage15
import WeissPackedCoverage16
import WeissPackedCoverage17
import WeissPackedCoverage18
import WeissPackedCoverage19
import WeissPackedCoverage20
import WeissPackedCoverage21
import WeissPackedCoverage22
import WeissPackedCoverage23
import WeissPackedCoverage24
import WeissPackedCoverage25
import WeissPackedCoverage26
import WeissPackedCoverage27
import WeissPackedCoverage28
import WeissPackedCoverage29
import WeissPackedCoverage30
import WeissPackedCoverage31
import WeissPackedCoverage32
import WeissPackedCoverage33
import WeissPackedCoverage34
import WeissPackedCoverage35
import WeissPackedCoverage36
import WeissPackedCoverage37
import WeissPackedCoverage38
import WeissPackedCoverage39
import WeissPackedCoverage40
import WeissPackedCoverage41
import WeissPackedCoverage42
import WeissPackedCoverage43
import WeissPackedCoverage44
import WeissPackedCoverage45
import WeissPackedCoverage46
import WeissPackedCoverage47
import WeissPackedCoverage48
import WeissPackedCoverage49
import WeissPackedCoverage50
import WeissPackedCoverage51
import WeissPackedCoverage52
import WeissPackedCoverage53
import WeissPackedCoverage54
import WeissPackedCoverage55
import WeissPackedCoverage56
import WeissPackedCoverage57
import WeissPackedCoverage58
import WeissPackedCoverage59
import WeissPackedCoverage60
import WeissPackedCoverage61
import WeissPackedCoverage62
import WeissPackedCoverage63
import WeissPackedCoverage64
import WeissPackedCoverage65

namespace WeissExecutableCount

private def parentGroups : List (List ℕ) := [
  masks0,
  masks1,
  masks2,
  masks3,
  masks4,
  masks5,
  masks6,
  masks7,
  masks8,
  masks9,
  masks10,
  masks11,
  masks12,
  masks13,
  masks14,
  masks15,
  masks16,
  masks17,
  masks18,
  masks19,
  masks20,
  masks21,
  masks22,
  masks23,
  masks24,
  masks25,
  masks26,
  masks27,
  masks28,
  masks29,
  masks30,
  masks31,
  masks32,
  masks33,
  masks34,
  masks35,
  masks36,
  masks37,
  masks38,
  masks39,
  masks40,
  masks41,
  masks42,
  masks43,
  masks44,
  masks45,
  masks46,
  masks47,
  masks48,
  masks49,
  masks50,
  masks51,
  masks52,
  masks53,
  masks54,
  masks55,
  masks56,
  masks57,
  masks58,
  masks59,
  masks60,
  masks61,
  masks62,
  masks63,
  masks64,
  masks65
]

private def parentMasks : List ℕ := parentGroups.flatten

private theorem parents_eq : parentMasks.map (maskEdges 7) = reps7 := by
  decide +kernel

theorem packedCover8 : coverGraphs (packedRepresentatives 8 packed8) := by
  apply cover_next reps7 _ cover7
  intro E he N
  rw [← parents_eq] at he
  obtain ⟨mask,hMask,rfl⟩ := List.mem_map.mp he
  obtain ⟨chunk,hChunk,hMem⟩ := List.mem_flatten.mp hMask
  simp only [parentGroups, List.mem_cons, List.not_mem_nil, or_false] at hChunk
  rcases hChunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group0 mask hMem N
  · exact group1 mask hMem N
  · exact group2 mask hMem N
  · exact group3 mask hMem N
  · exact group4 mask hMem N
  · exact group5 mask hMem N
  · exact group6 mask hMem N
  · exact group7 mask hMem N
  · exact group8 mask hMem N
  · exact group9 mask hMem N
  · exact group10 mask hMem N
  · exact group11 mask hMem N
  · exact group12 mask hMem N
  · exact group13 mask hMem N
  · exact group14 mask hMem N
  · exact group15 mask hMem N
  · exact group16 mask hMem N
  · exact group17 mask hMem N
  · exact group18 mask hMem N
  · exact group19 mask hMem N
  · exact group20 mask hMem N
  · exact group21 mask hMem N
  · exact group22 mask hMem N
  · exact group23 mask hMem N
  · exact group24 mask hMem N
  · exact group25 mask hMem N
  · exact group26 mask hMem N
  · exact group27 mask hMem N
  · exact group28 mask hMem N
  · exact group29 mask hMem N
  · exact group30 mask hMem N
  · exact group31 mask hMem N
  · exact group32 mask hMem N
  · exact group33 mask hMem N
  · exact group34 mask hMem N
  · exact group35 mask hMem N
  · exact group36 mask hMem N
  · exact group37 mask hMem N
  · exact group38 mask hMem N
  · exact group39 mask hMem N
  · exact group40 mask hMem N
  · exact group41 mask hMem N
  · exact group42 mask hMem N
  · exact group43 mask hMem N
  · exact group44 mask hMem N
  · exact group45 mask hMem N
  · exact group46 mask hMem N
  · exact group47 mask hMem N
  · exact group48 mask hMem N
  · exact group49 mask hMem N
  · exact group50 mask hMem N
  · exact group51 mask hMem N
  · exact group52 mask hMem N
  · exact group53 mask hMem N
  · exact group54 mask hMem N
  · exact group55 mask hMem N
  · exact group56 mask hMem N
  · exact group57 mask hMem N
  · exact group58 mask hMem N
  · exact group59 mask hMem N
  · exact group60 mask hMem N
  · exact group61 mask hMem N
  · exact group62 mask hMem N
  · exact group63 mask hMem N
  · exact group64 mask hMem N
  · exact group65 mask hMem N

#print axioms packedCover8

end WeissExecutableCount
