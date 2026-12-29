use std::collections::BTreeMap;
use std::fs;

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

    fn from_graph6(line: &str) -> Self {
        let mut chars = line.bytes();
        let vertices = usize::from(chars.next().expect("order") - 63);
        assert!((1..=10).contains(&vertices));
        let needed = vertices * (vertices - 1) / 2;
        let payload: Vec<_> = chars.collect();
        assert_eq!(payload.len(), needed.div_ceil(6));
        let mut mask = 0;
        for (chunk, byte) in payload.into_iter().enumerate() {
            assert!((63..=126).contains(&byte));
            for bit in 0..6 {
                let index = 6 * chunk + bit;
                let value = u64::from(((byte - 63) >> (5 - bit)) & 1);
                if index < needed {
                    mask |= value << index;
                } else {
                    assert_eq!(value, 0);
                }
            }
        }
        Self::from_edge_mask(vertices, mask)
    }

    fn connected_spanning_count(&self) -> u64 {
        let order = self.adjacent.len();
        let mut all_choices = vec![1_u64; 1 << order];
        let mut connected = vec![0; 1 << order];

        for set in 1_usize..1 << order {
            let first = set & set.wrapping_neg();
            let rest = set ^ first;
            let first_vertex = first.trailing_zeros() as usize;
            let new_edges = (self.adjacent[first_vertex] & rest).count_ones();
            all_choices[set] = all_choices[rest] << new_edges;
            let mut total = all_choices[set];

            // The component of the first vertex determines its induced
            // connected choices. Cross edges must all be absent.
            let mut other_vertices = rest;
            while other_vertices != 0 {
                let component = set ^ other_vertices;
                total -= connected[component] * all_choices[other_vertices];
                other_vertices = (other_vertices - 1) & rest;
            }
            connected[set] = total;
        }
        connected[(1 << order) - 1]
    }

    fn connected(&self) -> bool {
        let mut visited = 1;
        let mut frontier: usize = 1;
        while frontier != 0 {
            let vertex = frontier.trailing_zeros() as usize;
            frontier &= frontier - 1;
            let neighbors = self.adjacent[vertex] & !visited;
            visited |= neighbors;
            frontier |= neighbors;
        }
        visited.count_ones() as usize == self.adjacent.len()
    }

    fn brute_connected_spanning_count(&self) -> u64 {
        let order = self.adjacent.len();
        let edges: Vec<_> = (1..order)
            .flat_map(|v| (0..v).map(move |u| (u, v)))
            .filter(|&(u, v)| self.adjacent[v] & (1 << u) != 0)
            .collect();
        (0_u64..1 << edges.len())
            .filter(|&choice| {
                let mut subgraph = Self { adjacent: vec![0; order], edges: 0 };
                for (i, &(u, v)) in edges.iter().enumerate() {
                    if choice & (1 << i) != 0 {
                        subgraph.adjacent[u] |= 1 << v;
                        subgraph.adjacent[v] |= 1 << u;
                    }
                }
                subgraph.connected()
            })
            .count() as u64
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

    fn degree_neighborhood_key(&self) -> Vec<(u32, Vec<u32>)> {
        let degrees: Vec<_> = self.adjacent.iter().map(|m| m.count_ones()).collect();
        let mut key: Vec<_> = self.adjacent.iter().enumerate().map(|(v, &neighbors)| {
            let mut neighbor_degrees: Vec<_> = degrees.iter().enumerate()
                .filter(|&(w, _)| neighbors & (1 << w) != 0)
                .map(|(_, &degree)| degree).collect();
            neighbor_degrees.sort_unstable();
            (degrees[v], neighbor_degrees)
        }).collect();
        key.sort_unstable();
        key
    }

    fn isomorphic(&self, other: &Self) -> bool {
        if self.adjacent.len() != other.adjacent.len() || self.edges != other.edges {
            return false;
        }
        self.extend_isomorphism(other, &mut Vec::new(), 0)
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

fn check_small_orders() {
    let class_counts = [0, 1, 1, 0, 0, 0, 1];
    let labeled_counts = [0, 1, 1, 0, 0, 0];
    for vertices in 1..=7 {
        let edge_count = vertices * (vertices - 1) / 2;
        let mut representatives = Vec::<Graph>::new();
        let mut labeled = 0;
        for mask in 0..1 << edge_count {
            let graph = Graph::from_edge_mask(vertices, mask);
            if !graph.connected() || 2 * graph.connected_spanning_count() != 1 << graph.edges {
                continue;
            }
            labeled += 1;
            if !representatives.iter().any(|known| graph.isomorphic(known)) {
                representatives.push(graph);
            }
        }
        if vertices <= labeled_counts.len() {
            assert_eq!(labeled, labeled_counts[vertices - 1]);
        }
        assert_eq!(representatives.len(), class_counts[vertices - 1]);
        println!(
            "n={vertices}: checked {} labeled graphs; {labeled} witnesses; {} classes",
            1 << edge_count,
            representatives.len()
        );
    }
}

fn classify_by_vertex_extension(max_order: usize, witnesses: &[Graph]) {
    let expected = [1, 2, 4, 11, 34, 156, 1044, 12346, 274668, 12005168];
    let mut layer = vec![Graph::from_edge_mask(1, 0)];
    for old_order in 1..max_order {
        let new_order = old_order + 1;
        let mut neighborhoods: BTreeMap<_, Vec<Graph>> = BTreeMap::new();
        for graph in &layer {
            for neighbors in 0..1 << old_order {
                let candidate = graph.with_new_vertex(neighbors);
                let bucket = neighborhoods.entry(candidate.degree_neighborhood_key()).or_default();
                if !bucket.iter().any(|known| candidate.isomorphic(known)) {
                    bucket.push(candidate);
                }
            }
        }
        layer = neighborhoods.into_values().flatten().collect();
        assert_eq!(layer.len(), expected[new_order - 1]);
        let half: Vec<_> = layer.iter().filter(|g| {
            g.connected() && 2 * g.connected_spanning_count() == 1 << g.edges
        }).collect();
        let at_order: Vec<_> = witnesses.iter()
            .filter(|g| g.adjacent.len() == new_order).collect();
        assert_eq!(half.len(), at_order.len());
        assert!(half.iter().all(|g| at_order.iter().any(|h| g.isomorphic(h))));
        println!("vertex extension n={new_order}: {} exact isomorphism classes, {} witnesses",
            layer.len(), half.len());
    }
}

fn main() {
    let input = std::env::args().nth(1).expect("graph6 input file");
    check_small_orders();
    let mut witnesses: Vec<Graph> = Vec::new();
    let mut counts = [0; 10];
    for encoded in fs::read_to_string(input).expect("read graph6 input").lines() {
        let graph = Graph::from_graph6(encoded);
        assert!(witnesses.iter().all(|known| !graph.isomorphic(known)));
        let order = graph.adjacent.len();
        let connected = graph.connected_spanning_count();
        if graph.edges <= 13 {
            assert_eq!(connected, graph.brute_connected_spanning_count());
        }
        assert_eq!(2 * connected, 1 << graph.edges, "{encoded}");
        println!("{encoded}: n={order}, m={}, connected={connected}", graph.edges);
        counts[order - 1] += 1;
        witnesses.push(graph);
    }
    assert_eq!(counts, [0, 1, 1, 0, 0, 0, 1, 1, 2, 12]);
    println!("All 18 witnesses have exactly half connected spanning subgraphs and are pairwise nonisomorphic.");
    let max_order = std::env::args().nth(2).expect("maximum order").parse().expect("integer");
    assert!((1..=10).contains(&max_order));
    classify_by_vertex_extension(max_order, &witnesses);
}
