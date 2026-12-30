import WeissSevenBoundary

namespace WeissExecutableCount

def boundary10 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary11 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary12 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary13 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩
def boundary14 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary15 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary16 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary17 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary18 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary19 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], .above, by decide +kernel⟩

end WeissExecutableCount
