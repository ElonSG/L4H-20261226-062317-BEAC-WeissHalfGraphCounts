import WeissSevenBoundary

namespace WeissExecutableCount

def boundary70 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary71 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary72 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary73 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary74 : BoundaryCertificate 7 := ⟨[(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩
def boundary75 : BoundaryCertificate 7 := ⟨[(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], .above, by decide +kernel⟩
def boundary76 : BoundaryCertificate 7 := ⟨[(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary77 : BoundaryCertificate 7 := ⟨[(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary78 : BoundaryCertificate 7 := ⟨[(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary79 : BoundaryCertificate 7 := ⟨[(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩

end WeissExecutableCount
