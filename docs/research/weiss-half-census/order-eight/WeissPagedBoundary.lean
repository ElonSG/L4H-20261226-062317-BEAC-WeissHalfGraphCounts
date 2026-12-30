import WeissPagedTableCheck
import WeissEightClassification

namespace WeissExecutableCount

def pagedBoundary (mask : ℕ) (weights counts : PagedCounts)
    (h : checkPagedTables 8 mask weights counts = true) : CountedBoundary :=
  ⟨mask, flatCounts 8 weights, flatCounts 8 counts, checkPagedTables_transport _ _ _ _ h⟩

end WeissExecutableCount
