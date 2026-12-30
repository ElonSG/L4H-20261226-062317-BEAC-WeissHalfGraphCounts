import WeissSevenBoundary

namespace WeissExecutableCount

def boundary30 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary31 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩
def boundary32 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary33 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary34 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary35 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary36 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], .below, by decide +kernel⟩
def boundary37 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary38 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary39 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], .above, by decide +kernel⟩

end WeissExecutableCount
