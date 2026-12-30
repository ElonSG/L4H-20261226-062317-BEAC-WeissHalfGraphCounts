# Two-root split for connected spanning subsets

Choose two vertices $x,y$ and let $V$ be the remaining vertices. For $S\subseteq V$ let $W(S)$ count the edge subsets induced by $S$. Let $T_x(S),T_y(S),T_{xy}(S)$ count all edge subsets induced by $S$ with the indicated roots added. Write $C_x(S),C_y(S),C_{xy}(S)$ for the corresponding connected counts. In each count the induced vertex set is fixed.

Write $f*g$ for subset convolution, $(f*g)(S)=\sum_{U\subseteq S} f(U)g(S\setminus U)$. Classify each spanning edge subset on $S\cup\{x,y\}$ by the component containing $x$. If it contains $y$, the two-root connected count appears. If it misses $y$, the component contributes $C_x$ and the complement contributes $T_y$. Hence

$$T_{xy}=C_{xy}*W+C_x*T_y.$$

The one-root split gives $T_y=C_y*W$. If $I$ is the subset-convolution inverse of $W$, then

$$C_{xy}=T_{xy}*I-C_x*C_y.$$

The proof starts from the one-root count used in Kao's component recurrence. [Kao's fixed note, section 4](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L193-L199)

The Lean theorem `two_root_component_split` verifies the first identity by splitting the root-subset sum. `two_root_convolution_inverse` verifies the second over the integers. It needs only the stated inverse identity as an extra hypothesis. The formula permits an edge between the two roots, and the Rust calculation counts both possible states of that edge where applicable. [Lean split](WeissTwoRootComponents.lean) · [Lean inverse formula](WeissTwoRootInverse.lean)

On the triangle all eight edge subsets can be checked directly. Four are connected. The two-root convolution terms are 6 and 2. On the four-cycle five of the sixteen choices are connected, and the two terms are 8 and 3. For the 13-vertex witness, taking vertices 11 and 12 as the roots gives terms 1,146,063,332 and 72,321,508. Their difference equals the independently checked connected count 1,073,741,824. These numerical results are from the Rust calculation. [Program](dual-root-assay.rs) · [Observed output](dual-root-assay.log) · [Independent counters](../README.md)

## Replay

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the pinned Lake environment run `lake env sh "$package/replay.sh"` with `package` set to this absolute directory. [Pinned sources](source.sha256) · [Original Lean replay](cold-replay.log)

From this directory, run the Rust calculation and compare its output.

```sh
scratch=$(mktemp -d)
rustc --edition=2021 -D warnings -O -C overflow-checks=yes dual-root-assay.rs -o "$scratch/two-root"
"$scratch/two-root" ../candidate.g6 > "$scratch/output"
cmp dual-root-assay.log "$scratch/output"
```

Codex (GPT-6) derived, formalized and checked these identities. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
