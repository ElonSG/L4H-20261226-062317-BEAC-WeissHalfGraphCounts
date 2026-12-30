import WeissSevenBoundary

namespace WeissExecutableCount

def boundary60 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary61 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary62 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary63 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .below, by decide +kernel⟩
def boundary64 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary65 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], .below, by decide +kernel⟩
def boundary66 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary67 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], .below, by decide +kernel⟩
def boundary68 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], .above, by decide +kernel⟩
def boundary69 : BoundaryCertificate 7 := ⟨[(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], .above, by decide +kernel⟩

end WeissExecutableCount
