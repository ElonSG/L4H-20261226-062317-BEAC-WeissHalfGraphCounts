fn subsets(mask: usize) -> impl Iterator<Item = usize> {
    std::iter::successors(Some(mask), move |&subset| {
        (subset != 0).then(|| (subset - 1) & mask)
    })
}

fn two_root_count(order: usize, edges: &[(usize, usize)]) -> (i64, i64, i64) {
    let parent_order = order - 2;
    let x = parent_order;
    let y = parent_order + 1;
    let limit = 1 << parent_order;
    let mut adjacency = vec![0_usize; order];
    for &(u, v) in edges {
        adjacency[u] |= 1 << v;
        adjacency[v] |= 1 << u;
    }
    let mut weights = vec![1_i64; limit];
    let mut inverse = vec![1_i64; limit];
    for mask in 1..limit {
        let first = mask.trailing_zeros() as usize;
        let rest = mask ^ (1 << first);
        weights[mask] = weights[rest] << (adjacency[first] & rest).count_ones();
        inverse[mask] = -subsets(mask)
            .take_while(|&subset| subset != 0)
            .map(|subset| weights[subset] * inverse[mask ^ subset])
            .sum::<i64>();
    }
    let mut connected_x = vec![0_i64; limit];
    let mut connected_y = vec![0_i64; limit];
    for mask in 0..limit {
        for subset in subsets(mask) {
            let term = weights[subset] * inverse[mask ^ subset];
            connected_x[mask] += term << (adjacency[x] & subset).count_ones();
            connected_y[mask] += term << (adjacency[y] & subset).count_ones();
        }
    }
    let full = limit - 1;
    let one_class: i64 = subsets(full)
        .map(|subset| {
            let attached = (adjacency[x] & subset).count_ones()
                + (adjacency[y] & subset).count_ones()
                + ((adjacency[x] >> y) & 1) as u32;
            (weights[subset] * inverse[full ^ subset]) << attached
        })
        .sum();
    let two_classes: i64 = subsets(full)
        .map(|subset| connected_x[subset] * connected_y[full ^ subset])
        .sum();
    (one_class - two_classes, one_class, two_classes)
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

fn main() {
    for (label, order, edges, expected) in [
        ("triangle", 3, vec![(0, 1), (0, 2), (1, 2)], 4),
        ("cycle4", 4, vec![(0, 1), (1, 2), (2, 3), (0, 3)], 5),
        ("two-independent-edges", 4, vec![(0, 1), (2, 3)], 0),
    ] {
        let (result, merged, separated) = two_root_count(order, &edges);
        assert_eq!(result, expected);
        println!(
            "{label} choices={} connected={result} effective_merged={merged} separated={separated}",
            1 << edges.len()
        );
    }
    let path = std::env::args().nth(1).unwrap();
    let (order, edges) = graph6(&std::fs::read_to_string(path).unwrap());
    let (result, merged, separated) = two_root_count(order, &edges);
    assert_eq!((order, edges.len(), result), (13, 31, 1_073_741_824));
    println!(
        "order={order} edges={} connected={result} effective_merged={merged} separated={separated}",
        edges.len()
    );
}
