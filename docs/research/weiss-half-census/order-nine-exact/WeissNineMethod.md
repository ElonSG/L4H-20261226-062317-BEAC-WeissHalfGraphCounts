# BEAC nine-vertex certificate

The frozen target defines a half graph by the equality between twice its number of connected spanning subgraphs and its total number of spanning subgraphs. The theorem `order_nine_two_distinct` verifies that at least two nine-vertex isomorphism classes satisfy it. The entries published by Ming-Chih Kao `HCRvfPv` and `HCXfert` have 20 and 19 edges. Their connected counts are 524,288 and 262,144, out of 1,048,576 and 524,288 spanning subgraphs. Their edge counts distinguish them up to every allowed relabeling. [Frozen Lean source](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean) · [Published graph6 data](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6)

The full certificate starts from the previously proved eight-vertex cover. Every nine-vertex graph is an extension of an eight-vertex representative by one of the 256 possible neighborhoods. A certificate checks all neighborhoods for each of the 12,346 listed representatives. At an equality row it verifies a concrete isomorphism to one of the two published witnesses. The proof of `nine_of_packed_batches` reduces `weissClasses 9 2` to these computations and the eight-vertex cover.

The complete replay proves `WeissExecutableCount.order_nine : weissClasses 9 2`. The strict Lean compilation of all 97 pages finished, and the final theorem passed `leanchecker WeissNineFinal`. An independent exact recurrence agreed at all 3,160,576 neighborhoods. The generator recorded 19 labeled equality rows, all mapped to the two stated witnesses. The nine-vertex result verifies the count reported by Weiss and Kao. Exhaustiveness at order ten remains a separate task. [Final Lean output](nine-combine-final.log) · [Six-lane replay output](nine-full-replay.log)

## Counting all neighborhoods of a fixed graph

Let \(V\) be the vertex set of the parent and \(W(S)=2^{|E[S]|}\). For a neighborhood \(N\subseteq V\), let \(C_N(S)\) count the connected spanning subgraphs induced by \(S\) and the new vertex. Group all spanning choices on this set by the old vertices \(T\) that lie in the component of the new vertex. The edges inside \(S\setminus T\) are arbitrary. Each edge crossing from that set to the root component is absent. Thus
\[
\sum_{T\subseteq S} C_N(T)\, W(S\setminus T)
  = W(S)\, 2^{|S\cap N|}.
\]
For the subset convolution \((f*g)(S)=\sum_{T\subseteq S}f(T)g(S\setminus T)\), the right inverse \(I\) of \(W\) exists because \(W(\varnothing)=1\). Lean checks each supplied inverse. It proves the following evaluation formula using associativity of multiplication in the incidence algebra.
\[
C_N(V)=\sum_{S\subseteq V} W(S)\,I(V\setminus S)\,2^{|S\cap N|}.
\]
To compute all values at once, each vertex contributes the matrix with rows \((1,1)\) and \((1,2)\). Applying the matrix successively along the vertex coordinates requires \(O(|V|2^{|V|})\) operations after the coefficients have been supplied. For the single-edge parent on two vertices the connected counts are \(0,1,1,4\) for the empty neighborhood, the two singleton neighborhoods and the full neighborhood. These four outputs also follow by direct enumeration of edge subsets.

## Checking the inverse by integer multiplication

Encode the bit mask \(s\) as the ternary integer with the same digits. Multiplying encodings in base \(2^{64}\) yields the convolution coefficient at the digit indexed by \(s\). The equality of ternary indices requires the two input masks to be disjoint and to have union \(s\). Lean checks that the product of the sums of nonnegative input coefficients is below the base, so the coefficient extraction has no carries. It treats positive and negative inverse entries in separate products. After confirming the constant term directly, a bit mask selects precisely the bits needed to compare the other coefficients.

The Rust generator supplies edge masks, weight and inverse tables, and isomorphisms. For each generated row, Lean verifies the correspondence with the parent mask at its index. Each generated page verifies the correspondence with its page in the eight-vertex cover. The final theorem consumes checked certificates covering all page and mask indices.

## Replay

Use the existing pinned Lean 4.35.0 and Mathlib environment. Compile the eight-vertex cover and its prerequisites first. The shared path contains its core proof modules, its coverage modules and the earlier prerequisites. The generator input and cover declaration hashes are pinned in `base-inputs.sha256`, relative to this directory. Compile the nine-vertex modules in the order listed in `order-nine-lean.txt`. Set `LEAN_PATH` to include them and the generated directory. Compile each source with `lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 -DwarningAsError=true -o MODULE.olean MODULE.lean`. [Eight-vertex source replay](../order-eight/WeissPlainReplay.sh)

Compile the certificate generator with `rustc -D warnings -O generate-order-nine.rs -o generate-order-nine` and run `./generate-order-nine PATH_TO_WeissPackedTargets8.lean 2 GENERATED_DIR`. Compare the generated files with `shasum -a 256 -c /path/to/generated-source.sha256` from that directory. Then run the package scripts with `sh /path/to/replay.sh 0 97 JOBS` and `sh /path/to/combine.sh`. The final script invokes `leanchecker WeissNineFinal`. [Generated-file hashes](generated-source.sha256) · [Replay script](replay.sh) · [Final checker script](combine.sh)

The generator produced 389 Lean source modules. There are 97 parent rosters, 194 certificate modules, 97 page joins and one final module. Page zero completed in an earlier serial replay. The six remaining lanes each covered 16 pages, for 96 more pages. The wall time of their shared command was 8,529.87 seconds. The six originals exited zero before the final checker, and the terminal page list names every page from 01 through 96. [Page zero replay](nine-page-zero.log) · [Lane exits](lane-exits.txt) · [Page terminal results](verified-pages-one-through-ninety-six.txt) · [Original log hashes](replay.sha256)

The original additions by the Codex GPT-6 research run are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Philip Weiss supplied the original question and census. Ming-Chih Kao supplied the checked graph6 list.
