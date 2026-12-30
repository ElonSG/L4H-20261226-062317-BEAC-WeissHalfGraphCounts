import WeissTwoRootComponents
import WeissSubsetConvolutionAssoc

open scoped BigOperators

namespace WeissExecutableCount

private theorem convolution_add_left {α : Type*} [DecidableEq α]
    (f g h : Finset α → ℤ) :
    subsetConvolution (f+g) h = subsetConvolution f h + subsetConvolution g h := by
  funext S
  simp only [subsetConvolution, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem two_root_convolution_inverse {n : ℕ} (E : EdgeSet (n+2))
    (inverse : VertexSet n → ℤ)
    (hI : subsetConvolution (oldWeight E) inverse = subsetDelta) :
    connectedWithBoth E =
      subsetConvolution (weightWithBoth E) inverse -
        subsetConvolution (connectedWithX E) (connectedWithY E) := by
  have hProduct : subsetConvolution (connectedWithBoth E +
      subsetConvolution (connectedWithX E) (connectedWithY E)) (oldWeight E) =
      weightWithBoth E := by
    rw [convolution_add_left, subsetConvolution_assoc, rootY_component_split E, ← two_root_component_split E]
  have h := subsetConvolution_cancel
    (connectedWithBoth E + subsetConvolution (connectedWithX E) (connectedWithY E))
    (oldWeight E) (weightWithBoth E) inverse hProduct hI
  rw [← h, add_sub_cancel_right]

#print axioms two_root_convolution_inverse

end WeissExecutableCount
