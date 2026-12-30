import WeissSignedBoundaries
import WeissEightBoundaryData00

namespace WeissExecutableCount

def signed0 : SignedBoundary := signBoundary boundary0 .below (by decide +kernel)
def signed1 : SignedBoundary := signBoundary boundary1 .below (by decide +kernel)
def signed10 : SignedBoundary := signBoundary boundary10 .below (by decide +kernel)
def signed11 : SignedBoundary := signBoundary boundary11 .above (by decide +kernel)
def signed12 : SignedBoundary := signBoundary boundary12 .below (by decide +kernel)
def signed13 : SignedBoundary := signBoundary boundary13 .below (by decide +kernel)
def signed14 : SignedBoundary := signBoundary boundary14 .above (by decide +kernel)
def signed15 : SignedBoundary := signBoundary boundary15 .below (by decide +kernel)
def signed2 : SignedBoundary := signBoundary boundary2 .below (by decide +kernel)
def signed3 : SignedBoundary := signBoundary boundary3 .below (by decide +kernel)
def signed4 : SignedBoundary := signBoundary boundary4 .above (by decide +kernel)
def signed5 : SignedBoundary := signBoundary boundary5 .below (by decide +kernel)
def signed6 : SignedBoundary := signBoundary boundary6 .above (by decide +kernel)
def signed7 : SignedBoundary := signBoundary boundary7 .below (by decide +kernel)
def signed8 : SignedBoundary := signBoundary boundary8 .below (by decide +kernel)
def signed9 : SignedBoundary := signBoundary boundary9 .below (by decide +kernel)

end WeissExecutableCount
