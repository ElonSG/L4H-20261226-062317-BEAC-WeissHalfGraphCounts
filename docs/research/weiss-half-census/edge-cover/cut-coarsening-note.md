# Merging two blocks improves the cut bound

Let the two blocks be \(V\) and \(W\). Let \(I_1\) and \(I_2\) contain their internal edges, \(Z\) the edges between them, and \(A\) and \(B\) their respective edges to vertices outside both blocks. Use \(E(V,A\cup Z,I_1)\) for \(V\)'s squared cut factor and define the corresponding factor for \(W\) likewise. Then
\[
 E(V\cup W,A\cup B,Z\cup I_1\cup I_2)
 \le E(V,A\cup Z,I_1)E(W,B\cup Z,I_2).
\]

For fixed choices \(s\subseteq A\), \(t\subseteq B\), \(z\subseteq Z\), \(i\subseteq I_1\) and \(j\subseteq I_2\), the merged block's cut test implies each constituent's cut test. For a nonempty cut set in \(V\), the only edges removed from the merged test are from \(t\cup j\). Those edges have no endpoint in \(V\) and cannot cross that cut. The argument for \(W\) uses \(s\cup i\).

Let \(f(s,z)\) and \(g(t,z)\) count the admissible internal edge choices of the constituent blocks. Summing over disjoint internal coordinates bounds the merged count at \(s,t\) by \(\sum_z f(s,z)g(t,z)\). Cauchy–Schwarz bounds its square by \((\sum_z f(s,z)^2)(\sum_z g(t,z)^2)\). Summing over \(s,t\) gives the product of the original squared factors. [Lean source](WeissCutCoarsening.lean)

The global cut-product bound applies after merging two blocks whose union is proper in the graph. The improvement can be strict. Give each of two adjacent singleton blocks one external edge. Separate singleton factors have squared product \(3\cdot3=9\). The merged factor has squared value \(1^2+1^2+2^2=6\) from the three nonempty choices of external edges. Larger blocks make the finite local enumeration more expensive. [Checked matching factor](WeissBoundaryFactorBound.lean)
