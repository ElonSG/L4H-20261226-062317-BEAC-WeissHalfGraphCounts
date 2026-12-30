import WeissSevenBoundary

namespace WeissExecutableCount

def boundary20 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary21 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩
def boundary22 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary23 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary24 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary25 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary26 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary27 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary28 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary29 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩

end WeissExecutableCount
