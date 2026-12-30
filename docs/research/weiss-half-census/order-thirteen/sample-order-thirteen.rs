#[allow(dead_code)]
mod census {
    include!(env!("BEAC_ASSAY_SOURCE"));

    fn next_random(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    fn encode(graph: &Graph) -> String {
        let mut output = vec![63 + graph.adjacent.len() as u8];
        let mut cell = 0;
        let mut bits = 0;
        for b in 1..graph.adjacent.len() {
            for a in 0..b {
                cell = 2*cell + (((graph.adjacent[a] >> b) & 1) as u8);
                bits += 1;
                if bits == 6 {
                    output.push(63+cell);
                    cell = 0;
                    bits = 0;
                }
            }
        }
        if bits != 0 {
            output.push(63+(cell << (6-bits)));
        }
        String::from_utf8(output).unwrap()
    }

    fn add_edge(graph: &mut Graph, a: usize, b: usize) {
        assert!((graph.adjacent[a] & (1 << b)) == 0);
        graph.adjacent[a] |= 1 << b;
        graph.adjacent[b] |= 1 << a;
        graph.edges += 1;
    }

    pub fn sample(per_size: usize, mut seed: u64) {
        let order = 12;
        let chords: Vec<_> = (0..order).flat_map(|a| (a+2..order).map(move |b| (a,b)))
            .filter(|&(a,b)| a != 0 || b != order-1).collect();
        assert_eq!(chords.len(),54);
        assert_ne!(seed,0);
        let start = std::time::Instant::now();
        let initial_seed = seed;
        for parent_edges in 24..=27 {
            let mut seen = std::collections::BTreeSet::new();
            let mut tested = 0_u64;
            let mut near = 0_u64;
            let mut best = (i64::MAX,1_i64,0_u64,0_usize,0_i64);
            while seen.len() < per_size {
                let mut selected = 0_u64;
                while selected.count_ones() < (parent_edges-order) as u32 {
                    let k = next_random(&mut seed) as usize % chords.len();
                    selected |= 1 << k;
                }
                if !seen.insert(selected) {
                    continue;
                }
                let mut parent = Graph { adjacent: vec![0;order], edges: 0 };
                for a in 0..order {
                    add_edge(&mut parent,a,(a+1) % order);
                }
                for (k,&(a,b)) in chords.iter().enumerate() {
                    if selected & (1 << k) != 0 {
                        add_edge(&mut parent,a,b);
                    }
                }
                assert_eq!(parent.edges,parent_edges);
                let counts = count_masks(&parent);
                for (neighbors,&count) in counts.iter().enumerate() {
                    let degree = neighbors.count_ones() as usize;
                    let total_edges = parent_edges+degree;
                    if degree < 2 || !(27..=32).contains(&total_edges) {
                        continue;
                    }
                    tested += 1;
                    let total = 1_i64 << total_edges;
                    let defect = (2*count-total).abs();
                    if (defect as i128) * (best.1 as i128) < (best.0 as i128) * (total as i128) {
                        best = (defect,total,selected,neighbors,count);
                    }
                    near += u64::from(defect*100 <= total);
                    if defect == 0 {
                        let graph = parent.with_new_vertex(neighbors);
                        println!("half graph6={} edges={total_edges} count={count}",encode(&graph));
                        return;
                    }
                }
            }
            println!(
                "parent_edges={parent_edges} parent_masks={} rows={tested} near={near} closest={best:?}",
                seen.len()
            );
        }
        println!("stop=completed half_hits=0 seed={initial_seed} seconds={:.4}",start.elapsed().as_secs_f64());
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(),3,"usage: sample PARENTS_PER_EDGE_COUNT SEED");
    census::sample(args[1].parse().unwrap(),args[2].parse().unwrap());
}
