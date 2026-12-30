import WeissSevenBoundary

namespace WeissExecutableCount

def boundary40 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], .above, by decide +kernel⟩
def boundary41 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary42 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩
def boundary43 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary44 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary45 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary46 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary47 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩
def boundary48 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary49 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩

end WeissExecutableCount
