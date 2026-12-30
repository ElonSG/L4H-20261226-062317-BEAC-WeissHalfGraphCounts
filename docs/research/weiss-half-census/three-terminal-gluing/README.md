# Three-terminal gluing of known half graphs

Kao analyzes gluing graphs along two terminals. Burgos uses the partition of an arbitrary separator to factor the network reliability. The three-terminal calculation below specializes that method and tests pairs of graphs from Kao's pinned catalogue. [Kao's two-terminal calculus](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L151-L183) · [Burgos, Lemmas 8.1–8.2](https://arxiv.org/pdf/2209.08761v1)

Choose three distinct terminal vertices in each input graph. Identify the terminals by a bijection and keep the other vertices distinct. Retain only gluings for which the two input edge sets remain disjoint. Then the resulting graph is simple and every spanning edge choice splits uniquely into one choice in each input.

Any component of an input edge choice that misses the terminals is still a component after gluing. Discard such a choice. A remaining choice induces one of five partitions of the three terminals. Let $A$ count choices in which all terminals lie in one component, $B_i$ count choices with exactly two components and terminal $i$ in the singleton part of the terminal partition, and $D$ count choices with three components. Use the same symbols with primes for the other input, in the aligned order.

After gluing, two terminals are connected if a sequence of connections inside the two pieces joins them. The glued graph is connected exactly when the join of the two terminal partitions has one class. Either one local partition has one class, or both have two classes and their singleton parts differ. This gives the connected count

$$
A\left(A'+\sum_i B_i'+D'\right)
+A'\left(\sum_i B_i+D\right)
+\sum_{i\ne j} B_iB_j'.
$$

Lean checks the connectivity equivalence for an arbitrary nonempty interface, the five reachable states on exactly three terminals, and the resulting five-state bilinear sum. The code counts only configurations in which every component of each edge choice meets the shared vertex set.

For each fixed input graph, compute the exact connected counts $N(S)$ of its induced subgraphs. Then $A=N(V)$. To compute $B_i$, sum $N(S)N(V\setminus S)$ over sets containing terminal $i$ and neither of the other terminals. To compute $D$, sum the product of the three connected counts over partitions in which all three specified terminals lie in different parts. Labeling the parts by their terminals counts each case once. Gluing never requires a floating-point comparison.

## Exact computation on the published examples

The input comprises the 79 graphs of order at least three from Kao's pinned lists through twelve vertices. For each unordered pair of inputs, including repeated graphs, the Rust check considers each unordered triple in each graph and all six alignments. The count of tests includes different alignments that happen to give isomorphic results.

| Order of glued graph | Simple gluings tested | Half graphs found |
| ---: | ---: | ---: |
| 13 | 14,078 | 0 |
| 14 | 105,836 | 0 |
| 15 | 884,672 | 0 |

The program also constructs one eligible glued graph of each order and checks the formula against its full connected-count recurrence. These results cover gluing two members of the fixed catalogue by identifying three vertices. Liuning Peng independently published half graphs of orders 13 through 20. [Peng's fixed release](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/tree/be4c25d12845574549aea962890ebb68bef687a0) [Catalogue through order ten](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6) · [Degree-two order-eleven graphs](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n11_deg2.g6) · [Other order-eleven graphs](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n11_mindeg3.g6) · [Order-twelve graph](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n12_example.g6)

## Reproduce

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run in the pinned Lake environment with the compiled BEAC connectivity and edge-cover prerequisites on `LEAN_PATH`.

```sh
lake env sh -c 'cd "$1" && sh replay-gluing.sh' sh "$package_dir"
```

Place the four unmodified graph6 files linked above in one directory before replaying the independent Rust calculation. The replay checks their SHA-256 values and compares its output with the recorded result.

```sh
sh replay-gluing-catalogue.sh "$graph6_directory"
```

Codex (GPT-6) developed and checked the Lean proof and exact catalogue calculation. The original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
