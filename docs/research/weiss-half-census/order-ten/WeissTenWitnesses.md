# Twelve distinct ten-vertex half graphs

The witnesses come from Ming-Chih Kao’s fixed graph6 list. Lean checks their edge counts, exact connected spanning counts and half predicates. Their nonisomorphism is established by a degree-based invariant. Within each degree group, it sums the weights \(16^{d}\) for all neighbors, where \(d\) is the neighbor’s degree. A relabeling preserves every group and every weight. Lean calculates all twelve vectors and checks that no two are equal. [Fixed graph6 list](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6)

| Graph6 | Edges | Connected spanning subgraphs |
| --- | ---: | ---: |
| ``I?`eJtynO`` | 22 | 2,097,152 |
| `I?ABf^]~_` | 23 | 4,194,304 |
| `I?aJFf{^W` | 23 | 4,194,304 |
| `I?bBBzu~O` | 23 | 4,194,304 |
| `I?ovCvsto` | 22 | 2,097,152 |
| `I?ovCzk^O` | 22 | 2,097,152 |
| `I?qc{}zZw` | 26 | 33,554,432 |
| `I?qvDXYkw` | 22 | 2,097,152 |
| `ICOefT{^_` | 22 | 2,097,152 |
| `ICQbUXm~g` | 24 | 8,388,608 |
| `ICQeRj[\|_` | 22 | 2,097,152 |
| `ICQfLX]fg` | 23 | 4,194,304 |

The final proposition states that there are twelve **pairwise nonisomorphic** half graphs on ten vertices. An exhaustive Lean classification would also require ruling out all other classes. The frozen target asks for that stronger conclusion.

The source input file `half_n_le_10.g6` has SHA-256 `d3da73cac95a9843d998dcf930a23fdbc7d014cbef4e8d12118ffa3c6bcda527`. The generators read a local copy named `weiss-half-graphs.b3377d2.g6`. This package includes every Lean certificate used by its final statement and does not need to run a generator during replay. All twelve graphs use the formally verified packed subset convolution on the given graph's nine-vertex parent. All counts rely on the same frozen connectivity definition.

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Enter the pinned Lake environment with the compiled eight-vertex core through `WeissPagedTableCheck` and `WeissBitCoverage` and the earlier frozen proof layers on its import path. Then run `sh replay-ten-witnesses.sh` in this directory. The script builds the included subset-convolution dependencies before the witness certificates.
