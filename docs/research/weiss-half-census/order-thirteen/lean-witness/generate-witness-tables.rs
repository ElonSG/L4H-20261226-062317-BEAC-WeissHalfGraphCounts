fn subsets(mask: usize) -> impl Iterator<Item = usize> {
    std::iter::successors(Some(mask), move |&subset| {
        (subset != 0).then(|| (subset - 1) & mask)
    })
}

fn graph6(text: &str) -> (usize, Vec<(usize, usize)>) {
    let bytes = text.trim_end().as_bytes();
    let order = (bytes[0] - 63) as usize;
    let edges = (1..order)
        .flat_map(|v| (0..v).map(move |u| (u, v)))
        .enumerate()
        .filter_map(|(bit, pair)| {
            let word = bytes[1 + bit / 6] - 63;
            (word & (1 << (5 - bit % 6)) != 0).then_some(pair)
        })
        .collect();
    (order, edges)
}

fn lean_rows(table: &[i64], signed: bool) -> String {
    let mut text = String::from("#[\n");
    for row in table.chunks(16) {
        let terms = row
            .iter()
            .map(|&value| {
                if !signed {
                    return value.to_string();
                }
                if value < 0 {
                    format!("Int.negSucc {}", -value - 1)
                } else {
                    format!("Int.ofNat {value}")
                }
            })
            .collect::<Vec<_>>()
            .join(",");
        text.push_str(&format!("  #[{terms}],\n"));
    }
    text.push(']');
    text
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let (order, edges) = graph6(&std::fs::read_to_string(&args[1]).unwrap());
    assert_eq!((order, edges.len()), (13, 31));
    let n = order - 2;
    let mut adj = vec![0_usize; order];
    let mut base_mask = 0_u64;
    for &(u, v) in &edges {
        adj[u] |= 1 << v;
        adj[v] |= 1 << u;
        if v < n {
            base_mask |= 1 << (v * (v - 1) / 2 + u);
        }
    }
    let x_mask = adj[n] & ((1 << n) - 1);
    let y_mask = adj[n + 1] & ((1 << n) - 1);
    assert_eq!(adj[n], x_mask);
    let limit = 1 << n;
    let mut weights = vec![1_i64; limit];
    let mut inverse = vec![1_i64; limit];
    for mask in 1..limit {
        let first = mask.trailing_zeros() as usize;
        let rest = mask ^ (1 << first);
        weights[mask] = weights[rest] << (adj[first] & rest).count_ones();
        inverse[mask] = -subsets(mask)
            .take_while(|&subset| subset != 0)
            .map(|subset| weights[subset] * inverse[mask ^ subset])
            .sum::<i64>();
    }
    let mut roots = [vec![0_i64; limit], vec![0_i64; limit]];
    for (table, neighborhood) in roots.iter_mut().zip([x_mask, y_mask]) {
        for mask in 0..limit {
            table[mask] = subsets(mask)
                .map(|t| (weights[t] * inverse[mask ^ t]) << (neighborhood & t).count_ones())
                .sum();
        }
        assert!(table.iter().all(|&c| c >= 0));
    }
    let full = limit - 1;
    let joined: i64 = subsets(full)
        .map(|s| {
            (weights[s] * inverse[full ^ s])
                << ((x_mask & s).count_ones() + (y_mask & s).count_ones())
        })
        .sum();
    let separated: i64 = subsets(full)
        .map(|s| roots[0][s] * roots[1][full ^ s])
        .sum();
    assert_eq!((joined, separated), (1_146_063_332, 72_321_508));
    let w = weights.iter().sum::<i64>();
    let p = inverse.iter().copied().filter(|&v| v > 0).sum::<i64>();
    let m = -inverse.iter().copied().filter(|&v| v < 0).sum::<i64>();
    for (i, neighborhood) in [x_mask, y_mask].into_iter().enumerate() {
        let t = weights
            .iter()
            .enumerate()
            .map(|(s, w)| w << (s & neighborhood).count_ones())
            .sum::<i64>();
        println!(
            "root{i}: sumC={} sumT={} bound={}",
            roots[i].iter().sum::<i64>(),
            t,
            w * roots[i].iter().sum::<i64>()
        );
    }
    println!(
        "base={base_mask} x={x_mask} y={y_mask} edges={} W*I+={} W*I-={}",
        base_mask.count_ones(),
        w * p,
        w * m
    );
    for (module, name, table, signed) in [
        ("WeissTwoRootWitnessXCounts", "cx11", &roots[0], false),
        ("WeissTwoRootWitnessYCounts", "cy11", &roots[1], false),
        ("WeissTwoRootWitnessWeights", "w11", &weights, false),
        ("WeissTwoRootWitnessInverse", "i11", &inverse, true),
    ] {
        let kind = if signed {
            "Array (Array ℤ)"
        } else {
            "PagedCounts"
        };
        let source = format!(
            "import WeissPagedTableCheck\n\nnamespace WeissExecutableCount\n\ndef {name} : {kind} := {}\n\nend WeissExecutableCount\n",
            lean_rows(table, signed),
        );
        std::fs::write(format!("{}/{module}.lean", args[2]), source).unwrap();
    }
}
