const EDGES: [(usize, usize); 7] = [(0,3),(0,4),(1,3),(1,5),(2,3),(2,4),(2,5)];

fn main() {
    let start = std::time::Instant::now();
    let mut edge_covers = 0;
    let mut connected = 0;
    let mut degrees = [0_u32; 6];
    for (a,b) in EDGES {
        degrees[a] += 1;
        degrees[b] += 1;
    }
    for chosen in 0..1_usize << EDGES.len() {
        let mut adjacency = [0_usize; 6];
        for (i,(a,b)) in EDGES.into_iter().enumerate() {
            if chosen & (1 << i) != 0 {
                adjacency[a] |= 1 << b;
                adjacency[b] |= 1 << a;
            }
        }
        edge_covers += usize::from(adjacency.iter().all(|&row| row != 0));
        let mut reached = 1_usize;
        for _ in 0..6 {
            for (v,&row) in adjacency.iter().enumerate() {
                if reached & (1 << v) != 0 {
                    reached |= row;
                }
            }
        }
        connected += usize::from(reached == 63);
    }
    let cardinality_product: u64 = degrees.iter().map(|&degree| (1_u64 << degree)-1).product();
    println!("subsets=128 degrees={degrees:?} edge_covers={edge_covers} connected={connected} squared_covers={} product={cardinality_product} seconds={:.6} stop=completed",edge_covers*edge_covers,start.elapsed().as_secs_f64());
}
