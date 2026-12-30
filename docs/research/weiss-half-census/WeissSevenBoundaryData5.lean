import WeissSevenBoundary

namespace WeissExecutableCount

def boundary50 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary51 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary52 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary53 : BoundaryCertificate 7 := ⟨[(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary54 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary55 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary56 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary57 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary58 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary59 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .above, by decide +kernel⟩

end WeissExecutableCount
