use std::{collections::HashMap, env, fs};

type Edge = (usize, usize);

fn decode_small_graph6(row: &str) -> (usize, Vec<Edge>, u128) {
    let bytes = row.as_bytes();
    let order = usize::from(bytes[0].checked_sub(63).unwrap());
    assert!((1..=13).contains(&order));
    let pairs = order * (order - 1) / 2;
    assert_eq!(bytes.len(), 1 + pairs.div_ceil(6));
    assert!(bytes[1..].iter().all(|byte| (63..=126).contains(byte)));
    let mut edges = Vec::new();
    let mut mask = 0_u128;
    for (index, (a, b)) in (1..order)
        .flat_map(|b| (0..b).map(move |a| (a, b)))
        .enumerate()
    {
        let value = bytes[1 + index / 6] - 63;
        if value & (1 << (5 - index % 6)) != 0 {
            edges.push((a, b));
            mask |= 1 << index;
        }
    }
    if pairs % 6 != 0 {
        assert_eq!((bytes[bytes.len() - 1] - 63) % (1 << (6 - pairs % 6)), 0);
    }
    (order, edges, mask)
}

fn count_connected(order: usize, edges: &[Edge]) -> u64 {
    let mut future = vec![0_u16; edges.len() + 1];
    for (i, &(a, b)) in edges.iter().enumerate().rev() {
        future[i] = future[i + 1] | (1 << a) | (1 << b);
    }
    let initial: Vec<u8> = (0..order as u8).collect();
    let mut states = HashMap::from([(initial, 1_u64)]);
    for (i, &(a, b)) in edges.iter().enumerate() {
        let mut next = HashMap::new();
        for (omitted, multiplicity) in states {
            let mut retained = omitted.clone();
            let from = retained[a].max(retained[b]);
            let to = retained[a].min(retained[b]);
            for label in &mut retained {
                if *label == from {
                    *label = to;
                }
            }
            for partition in [omitted, retained] {
                let mut all_components = 0_u16;
                let mut active_components = 0_u16;
                for (vertex, &label) in partition.iter().enumerate() {
                    all_components |= 1 << label;
                    if future[i + 1] & (1 << vertex) != 0 {
                        active_components |= 1 << label;
                    }
                }
                if all_components.count_ones() == 1 || all_components == active_components {
                    *next.entry(partition).or_insert(0_u64) += multiplicity;
                }
            }
        }
        states = next;
    }
    states.get(&vec![0; order]).copied().unwrap_or(0)
}

fn direct_count(order: usize, edges: &[Edge]) -> u64 {
    let mut connected = 0;
    for selected in 0..1_u64 << edges.len() {
        let mut reached = 1_u16;
        loop {
            let previous = reached;
            for (i, &(a, b)) in edges.iter().enumerate() {
                let pair = (1 << a) | (1 << b);
                if selected & (1 << i) != 0 && reached & pair != 0 {
                    reached |= pair;
                }
            }
            if reached == previous {
                break;
            }
        }
        connected += u64::from(reached.count_ones() as usize == order);
    }
    connected
}

fn main() {
    let path = env::args().nth(1).expect("usage: verify-half GRAPH6");
    let input = fs::read_to_string(path).expect("read graph6");
    let mut rows = input.lines();
    let row = rows.next().expect("missing graph6 row");
    assert!(rows.next().is_none(), "expected one graph6 row");
    for (order, edges, expected) in [
        (3, vec![(0, 1), (0, 2), (1, 2)], 4),
        (4, vec![(0, 1), (1, 2), (2, 3), (0, 3)], 5),
        (4, vec![(0, 1), (2, 3)], 0),
    ] {
        let direct = direct_count(order, &edges);
        let partition = count_connected(order, &edges);
        assert_eq!((direct, partition), (expected, expected));
        println!(
            "control order={order} choices={} direct={direct} partition={partition}",
            1 << edges.len()
        );
    }
    let (order, edges, mask) = decode_small_graph6(row);
    assert_eq!(
        (order, edges.len(), mask),
        (13, 31, 80_170_988_662_189_263_503_973)
    );
    let all = 1_u64 << edges.len();
    let connected = count_connected(order, &edges);
    assert_eq!(connected, 1_073_741_824);
    assert_eq!(2 * connected, all);
    println!(
        "graph6={row} order={order} mask={mask} edges={} connected={connected} total={all}",
        edges.len()
    );
}
