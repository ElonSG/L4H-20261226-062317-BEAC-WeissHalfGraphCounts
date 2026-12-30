
#[derive(Clone)]
struct Graph {
    adjacent: Vec<usize>,
    edges: usize,
}

impl Graph {
    fn from_edge_mask(vertices: usize, mut mask: u64) -> Self {
        let mut graph = Self {
            adjacent: vec![0; vertices],
            edges: mask.count_ones() as usize,
        };
        for v in 1..vertices {
            for u in 0..v {
                if mask & 1 != 0 {
                    graph.adjacent[u] |= 1 << v;
                    graph.adjacent[v] |= 1 << u;
                }
                mask >>= 1;
            }
        }
        graph
    }

    fn with_new_vertex(&self, neighbors: usize) -> Self {
        let mut adjacent = self.adjacent.clone();
        let new_vertex = adjacent.len();
        for (vertex, row) in adjacent.iter_mut().enumerate() {
            if neighbors & (1 << vertex) != 0 {
                *row |= 1 << new_vertex;
            }
        }
        adjacent.push(neighbors);
        Self { adjacent, edges: self.edges + neighbors.count_ones() as usize }
    }

    fn extend_isomorphism(&self, other: &Self, images: &mut Vec<usize>, used: usize) -> bool {
        let next = images.len();
        if next == self.adjacent.len() {
            return true;
        }
        for candidate in 0..other.adjacent.len() {
            let bit = 1 << candidate;
            if used & bit != 0
                || self.adjacent[next].count_ones() != other.adjacent[candidate].count_ones()
            {
                continue;
            }
            let matches = images.iter().enumerate().all(|(vertex, image)| {
                (self.adjacent[next] >> vertex) & 1
                    == (other.adjacent[candidate] >> image) & 1
            });
            if matches {
                images.push(candidate);
                if self.extend_isomorphism(other, images, used | bit) {
                    return true;
                }
                images.pop();
            }
        }
        false
    }
}

fn graph_key(g: &Graph) -> Vec<(u32, u64)> {
    let degrees: Vec<_> = g.adjacent.iter().map(|row| row.count_ones()).collect();
    let mut sig = Vec::with_capacity(degrees.len());
    for (vertex, &degree) in degrees.iter().enumerate() {
        let mut neighbors = g.adjacent[vertex];
        let mut weight = 0;
        while neighbors != 0 {
            let index = neighbors.trailing_zeros() as usize;
            neighbors &= neighbors-1;
            weight += 1_u64 << (4*degrees[index]);
        }
        sig.push((degree,weight));
    }
    sig.sort_unstable();
    sig
}

fn preconnected_after_delete(graph: &Graph, skip: usize) -> bool {
    let allowed: usize = ((1 << graph.adjacent.len()) - 1) & !(1 << skip);
    let mut visited: usize = 1 << allowed.trailing_zeros();
    let mut frontier = visited;
    while frontier != 0 {
        let vertex = frontier.trailing_zeros() as usize;
        frontier &= frontier-1;
        let new_vertices = graph.adjacent[vertex] & allowed & !visited;
        visited |= new_vertices;
        frontier |= new_vertices;
    }
    visited == allowed
}

fn count_masks(graph: &Graph) -> Vec<i64> {
    let size = 1 << graph.adjacent.len();
    let mut weights = vec![1_i64; size];
    let mut inverse = vec![1_i64; size];
    for set in 1..size {
        let vertex = set.trailing_zeros() as usize;
        let rest = set ^ (1 << vertex);
        weights[set] = weights[rest] << (graph.adjacent[vertex] & rest).count_ones();
        let mut rem = set;
        let mut sum = 0;
        while rem != 0 {
            sum += weights[rem] * inverse[set ^ rem];
            rem = (rem-1) & set;
        }
        inverse[set] = -sum;
    }
    let mut output: Vec<_> = (0..size).map(|s| weights[s]*inverse[(size-1)^s]).collect();
    for vertex in 0..graph.adjacent.len() {
        let bit = 1 << vertex;
        for low in (0..size).filter(|&s| s & bit == 0) {
            let high = low | bit;
            let (a,b) = (output[low],output[high]);
            output[low] = a+b;
            output[high] = a+2*b;
        }
    }
    output
}



fn has_minimum_degree(g: &Graph, neighbors: usize) -> bool {
    let degree = neighbors.count_ones();
    degree >= 2 && g.adjacent.iter().enumerate()
        .all(|(v,row)| row.count_ones() + ((neighbors>>v)&1) as u32 >= degree)
}

fn neighborhood_degree_weight(g: &Graph, vertex: usize) -> u64 {
    let mut neighbors = g.adjacent[vertex];
    let mut value = 0;
    while neighbors != 0 {
        let index = neighbors.trailing_zeros() as usize;
        neighbors &= neighbors-1;
        value += 1_u64 << (4*g.adjacent[index].count_ones());
    }
    value
}

fn mod_three_rows(graph: &Graph) -> Vec<i32> {
    let order = graph.adjacent.len();
    let size = 1 << order;
    let full = size-1;
    let parity_degree = graph.adjacent.iter().enumerate()
        .fold(0_usize, |bits,(v,adj)| bits | (((adj.count_ones() as usize)&1) << v));
    let sign_mask = parity_degree ^ full;
    let mut weights: Vec<_> = (0..size).map(|subset: usize| {
        let mut scan = subset;
        while scan != 0 {
            let v = scan.trailing_zeros() as usize;
            scan &= scan-1;
            if (subset & graph.adjacent[v]).count_ones() % 2 != 0 {
                return 0;
            }
        }
        if (subset & sign_mask).count_ones() % 2 == 0 { 1 } else { -1 }
    }).collect();
    for vertex in 0..order {
        let bit = 1 << vertex;
        for lower in (0..size).filter(|&s| s & bit == 0) {
            let upper = lower | bit;
            let (a,b) = (weights[lower],weights[upper]);
            weights[lower] = a+b;
            weights[upper] = a-b;
        }
    }
    weights.into_iter().enumerate().map(|(s,c)| {
        if (graph.edges + (s.count_ones() as usize))%2 == 0 {c} else {-c}
    }).collect()
}


fn main() {
    let start = std::time::Instant::now();
    let mut layer = vec![Graph::from_edge_mask(1,0)];
    for n in 2..=9 {
        let mut buckets = std::collections::BTreeMap::<_,Vec<usize>>::new();
        let mut next = Vec::new();
        for graph in &layer {
            for mask in 0..(1<<(n-1)) {
                let extension = graph.with_new_vertex(mask);
                let bucket = buckets.entry(graph_key(&extension)).or_default();
                if bucket.iter().all(|&index| !extension.extend_isomorphism(&next[index],&mut Vec::new(),0)) {
                    bucket.push(next.len());
                    next.push(extension);
                }
            }
        }
        layer = next;
    }
    let generation = start.elapsed();
    let mut candidates_by_order = [0_usize; 10];
    let mut mod_three_by_order = [0_usize; 10];
    let mut exact_tie_by_order = [0_usize; 10];
    let mut parents_with_candidates = 0;
    let mut parents_with_mod_three = 0;
    let mut parents_with_tie = 0;
    let mut maximum_candidates = 0;
    for parent in &layer {
        if !preconnected_after_delete(&parent.with_new_vertex(0),9) {
            continue;
        }
        let exact = count_masks(parent);
        let modular = mod_three_rows(parent);
        let mut parent_candidates = 0;
        let mut parent_mod_three = 0;
        let mut parent_tie = 0;
        for (neighborhood, (&count,&residue)) in exact.iter().zip(&modular).enumerate() {
            let degree = neighborhood.count_ones();
            let edges = parent.edges + degree as usize;
            assert_eq!(count.rem_euclid(3), i64::from(residue).rem_euclid(3));
            if !has_minimum_degree(parent,neighborhood) {
                continue;
            }
            let ext = parent.with_new_vertex(neighborhood);
            if (0..9).any(|r| !preconnected_after_delete(&ext,r)) {
                continue;
            }
            let score = neighborhood_degree_weight(&ext,9);
            if (0..9).any(|r| ext.adjacent[r].count_ones()==degree && neighborhood_degree_weight(&ext,r)>score) {
                continue;
            }
            let expected = 1_i64 << edges;
            parent_candidates += 1;
            candidates_by_order[degree as usize] += 1;
            if (2*i64::from(residue)-expected).rem_euclid(3)==0 {
                parent_mod_three += 1;
                mod_three_by_order[degree as usize] += 1;
            }
            if 2*count==expected {
                parent_tie += 1;
                exact_tie_by_order[degree as usize] += 1;
            }
        }
        maximum_candidates = maximum_candidates.max(parent_candidates);
        parents_with_candidates += usize::from(parent_candidates>0);
        parents_with_mod_three += usize::from(parent_mod_three>0);
        parents_with_tie += usize::from(parent_tie>0);
    }
    println!("parents={} all_extensions={} candidate_parents={parents_with_candidates} mod_three_candidate_parents={parents_with_mod_three} tied_parents={parents_with_tie} maximum_candidates={maximum_candidates}",layer.len(),layer.len()*512);
    println!("candidate_by_degree={candidates_by_order:?} mod_three_by_degree={mod_three_by_order:?} exact_by_degree={exact_tie_by_order:?}");
    println!("generation={:.4}s total={:.4}s stop=completed",generation.as_secs_f64(),start.elapsed().as_secs_f64());
}
