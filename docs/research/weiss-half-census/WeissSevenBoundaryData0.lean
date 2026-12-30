import WeissSevenBoundary

namespace WeissExecutableCount

def boundary0 : BoundaryCertificate 7 := ⟨[(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary1 : BoundaryCertificate 7 := ⟨[(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary2 : BoundaryCertificate 7 := ⟨[(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary3 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary4 : BoundaryCertificate 7 := ⟨[(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary5 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary6 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary7 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], .below, by decide +kernel⟩
def boundary8 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary9 : BoundaryCertificate 7 := ⟨[(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩

end WeissExecutableCount
