# A 31-edge half graph on thirteen vertices

The graph6 row ``LhcIIMPOGF{`^A`` encodes a simple graph with 13 vertices and 31 edges. Exactly 1,073,741,824 of its 2,147,483,648 spanning edge subsets are connected. The two exact arithmetic checks below agree. Lean verifies the exact count and existence using the frozen BEAC predicate. [Lean certificate](lean-witness/README.md) [Graph6 input](candidate.g6) · [Frozen BEAC half-graph predicate](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean)

Philip Weiss asked whether qualifying graphs exist at arbitrarily large orders. Ming-Chih Kao's v0.2.0 catalogue reaches order twelve. Liuning Peng's December 27 release already gives examples at orders thirteen through twenty. Its order-thirteen files list three 32-edge graphs and three 34-edge rows. The 31-edge witness here differs from each by its edge count. It is a single witness. [Original question](https://mathoverflow.net/questions/516850) · [Kao's catalogue](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L193-L225) · [Peng's fixed release](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/tree/be4c25d12845574549aea962890ebb68bef687a0) · [Peng's stated order range](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/blob/be4c25d12845574549aea962890ebb68bef687a0/lean/KnownOrders.lean#L32-L41) · [Exact comparison](catalogue-compares.log) · [Fixed comparison inputs](catalogue-inputs.sha256)

The search sampled 12-vertex parents consisting of a fixed spanning cycle and extra edges. For each parent it computed all extensions by one vertex using subset convolution, then tested the neighborhoods by exact integer equality. The hit used a 25-edge parent and a degree-six new vertex. The search seed was `990527018724308957`. Its parent edge mask is `38332405994971284069`, and the last vertex's neighborhood mask is `1086`. [Sampler](sample-order-thirteen.rs) · [Discovery output](discovery.log)

## Independent exact count

The verifier processes each edge, branching into inclusion and omission. It counts all choices giving the same partition of vertices into components together. A disconnected partition can be discarded when some component misses all future edge endpoints. Such a component cannot join another one. At the end only the one-block partition contributes. The verifier decodes the graph6 row and recovers the exact edge mask `80170988662189263503973`. It also enumerates all subsets for the triangle, four-cycle and two disjoint edges. Their connected counts are 4, 5 and 0. A separate least-vertex component recurrence agrees on the witness. [Partition count output](partition-count.log) · [Recurrence output and edge list](direct-recurrence.log)

Run the following command from this package directory with Rust 1.73 or later.

```sh
sh replay-arithmetic.sh
```

The SHA-256 list for the comparison names Peng's three JSON files and three search logs. From a directory containing those six files, check their hashes and read their recorded edge counts.

```sh
LC_ALL=C shasum -a 256 -c "$package/catalogue-inputs.sha256"
jq -r '.[] | [.n, (.edges | length)] | @tsv' examples13.json swapped13.json joined13b.json
```

To rerun the sampler from this package directory, use the recorded seed and parent sample count.

```sh
scratch=$(mktemp -d)
BEAC_ASSAY_SOURCE="$PWD/discovery-counts.rs" rustc --edition=2021 -D warnings -O \
  -C overflow-checks=yes sample-order-thirteen.rs -o "$scratch/sample"
"$scratch/sample" 200000 990527018724308957
```

Codex (GPT-6) found the witness, implemented the independent exact counts and checked the published literature. The original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The two-root component identity has its own Lean proof. A Rust application computes the same count using an 11-vertex parent. The linked Lean certificate checks both terms and the specific witness. [Two-root formula and cold replay](two-root/README.md)
