# A cut bound for the connected spanning subgraph count

Let \(G\) be a finite simple graph and partition its vertices into proper blocks \(B_i\). Write \(T_i\) for the set of all internal edges of \(B_i\) and \(S_i\) for all edges crossing from \(B_i\) to its complement. For chosen edge sets \(S\subseteq S_i\) and \(T\subseteq T_i\), let \(F_i(S,T)=1\) when every nonempty subset \(A\subseteq B_i\) has some edge of \(S\cup T\) crossing it, and let \(F_i(S,T)=0\) otherwise.

Every connected spanning edge set satisfies each block test. A nonempty subset of a proper block has a vertex outside it. A path to such a vertex crosses the subset. Its crossing edge is internal to the block or in the block's boundary. Equivalently, every connected component of the selected internal graph on \(B_i\) meets a selected boundary edge. A component with no such edge witnesses a failed cut. If a cut fails, every internal component meeting that cut stays inside it and cannot reach a selected boundary edge. [Checked equivalence](WeissBoundaryComponents.lean)

First sum out the choices of internal edges. Each remaining variable is a boundary edge used by exactly two block factors. Applying the two-support Cauchy–Schwarz inequality yields
\[
 C(G)\le \prod_i
 \Bigg[\sum_{S\subseteq S_i}
       \bigg(\sum_{T\subseteq T_i}F_i(S,T)\bigg)^2
 \Bigg]^{1/2}.
\]
Lean formalizes the bound as [connected_count_le_partition_cut_product](WeissPartitionCuts.lean). The whole block cut requires at least one selected boundary edge, and singleton cuts require each vertex to meet a selected edge. These are exactly the conditions used in the earlier boundary edge-cover factor. [Previous Lean bound](https://github.com/ElonSG/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/tree/801e86a54a54e3260f81b603e5d097c1da02eabb/docs/research/weiss-half-census/edge-cover) · [Pelekis, Ramon and Wang, Theorem 2.1](https://arxiv.org/pdf/1511.07204v1)

For a triangle with one outside edge at each vertex, one chosen outside edge forces the internal triangle choice to be connected. There are four such choices. Two chosen outside edges allow six internal choices, and three allow all eight. The squared local factor is \(3\cdot4^2+3\cdot6^2+8^2=220\). The earlier boundary edge-cover factor was \(247\), since with one chosen outside edge it also permits the edge joining the other two vertices alone. Those two vertices form a component without a selected boundary edge. [Checked triangle calculation](WeissTriangleCuts.lean)

## Relation to network-reliability splitting

The latest arXiv revision of Burgos and Robledo's *Factorization of network reliability with perfect nodes I* associates each chosen edge set with its induced partition of the shared vertices. In §3, Definition 3.1 and Lemma 3.1 use connectedness of these partitions as a test for all-terminal connectivity. As written, this test can count a disconnected component wholly outside the shared vertices. For the cycle made of paths \(0-2-1\) and \(0-3-1\) with shared vertices \(\{0,1\}\), take the first path empty and the second fully selected. The shared vertices are connected and vertex \(2\) is isolated. Adding only \(0-2\) makes the whole graph connected while preserving both induced partitions. For equally likely edge subsets of the cycle the shared-vertex test admits seven of sixteen choices, whereas the spanning connectivity test admits five. [Fixed original text, pp. 5–7](https://arxiv.org/pdf/1305.0972v2) · [Checked cycle witness](WeissBoundaryPartitionWitness.lean)

For connected pieces, the reliability splitting formula also follows from Burgos's later Tutte-polynomial derivation. His *Quantum network reliability with perfect nodes* explicitly restricts the domain to states with no islands, meaning each component meets the shared vertices. Lemmas 8.1 and 8.2 supply that condition and use it in the connectivity test. The block bound above uses the same local condition with a sum of squares. [Burgos, Tutte-polynomial derivation, §3](https://arxiv.org/pdf/1605.05499v3) · [Burgos, no-island criterion, Lemmas 8.1–8.2](https://arxiv.org/pdf/2209.08761v1)

The following SHA-256 digests identify the downloaded PDF files.

- arXiv:1305.0972v2 · f978118fc20e23098e418e2572816b05d226f4072ef28a694cf2906e643354c6
- arXiv:1605.05499v3 · f400760ca159442739937d0df09f5a73f4937bf86721bd9e85a8104641ae2054
- arXiv:2209.08761v1 · 1d62d0f0f5330d98657e3bfbb67fa524b7808771cd9ce666ad01de3c4c3ef8a4
