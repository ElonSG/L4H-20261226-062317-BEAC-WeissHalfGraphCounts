use std::fs;

const ORDERS: [usize; 3] = [13,14,15];
const ALIGNMENTS: [[usize; 3]; 6] = [
    [0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0],
];

struct Graph {
    adjacent: Vec<usize>,
    edges: usize,
}

impl Graph {
    fn decode_graph6(row: &str) -> Self {
        let bytes = row.as_bytes();
        let order = usize::from(bytes[0] - 63);
        let bits = order*(order-1)/2;
        assert_eq!(bytes.len(),1+bits.div_ceil(6));
        let mut graph = Self { adjacent: vec![0;order], edges: 0 };
        let mut bit = 0;
        for b in 1..order {
            for a in 0..b {
                let value = bytes[1+bit/6] - 63;
                assert!(value <= 63);
                if (value >> (5-bit%6)) & 1 != 0 {
                    graph.add_edge(a,b);
                }
                bit += 1;
            }
        }
        graph
    }

    fn add_edge(&mut self, a: usize, b: usize) {
        assert_ne!(a,b);
        assert!(!self.has_edge(a,b));
        self.adjacent[a] |= 1 << b;
        self.adjacent[b] |= 1 << a;
        self.edges += 1;
    }

    fn has_edge(&self, a: usize, b: usize) -> bool {
        (self.adjacent[a] & (1 << b)) != 0
    }

    fn connected_counts(&self) -> Vec<u128> {
        let size = 1 << self.adjacent.len();
        let mut counts = vec![0;size];
        let mut weights = vec![1_u128;size];
        for set in 1..size {
            let root = set & set.wrapping_neg();
            let vertex = root.trailing_zeros() as usize;
            let remainder = set ^ root;
            weights[set] = weights[remainder] << (self.adjacent[vertex] & remainder).count_ones();
            let disconnected: u128 = submasks(remainder).skip(1)
                .map(|part| counts[part | root] * weights[remainder ^ part]).sum();
            counts[set] = weights[set] - disconnected;
        }
        counts
    }

    fn glue(&self, other: &Self, left: [usize;3], right: [usize;3]) -> Self {
        let order = self.adjacent.len() + other.adjacent.len() - 3;
        let mut joined = Self { adjacent: vec![0;order], edges: 0 };
        for b in 1..self.adjacent.len() {
            for a in 0..b {
                if self.has_edge(a,b) {
                    joined.add_edge(a,b);
                }
            }
        }
        let mut cursor = self.adjacent.len();
        let images: Vec<_> = (0..other.adjacent.len()).map(|v| {
            if let Some(i) = right.iter().position(|&x| x == v) {
                left[i]
            } else {
                let x = cursor;
                cursor += 1;
                x
            }
        }).collect();
        for b in 1..other.adjacent.len() {
            for a in 0..b {
                if other.has_edge(a,b) {
                    joined.add_edge(images[a],images[b]);
                }
            }
        }
        joined
    }
}

fn submasks(set: usize) -> impl Iterator<Item=usize> {
    std::iter::successors(Some(set),move |&s| (s != 0).then(|| (s-1) & set))
}

struct TerminalType {
    terminals: [usize;3],
    joined: u128,
    split: [u128;3],
    separate: u128,
}

fn terminal_types(graph: &Graph) -> Vec<TerminalType> {
    let order = graph.adjacent.len();
    let counts = graph.connected_counts();
    let full = (1 << order) - 1;
    let joined = counts[full];
    assert_eq!(2 * joined,1_u128 << graph.edges);
    let mut result = Vec::new();
    for a in 0..order {
        for b in a+1..order {
            for c in b+1..order {
                let terminals = [a,b,c];
                let occupied = terminals.map(|v| 1 << v);
                let free = full ^ occupied.iter().fold(0,|a,b| a | b);
                let split = occupied.map(|root| submasks(free).map(|part| {
                    let component = root | part;
                    counts[component] * counts[full ^ component]
                }).sum());
                let mut separate = 0;
                for first in submasks(free) {
                    let remaining = free ^ first;
                    let weight = counts[occupied[0] | first];
                    if weight == 0 {
                        continue;
                    }
                    for second in submasks(remaining) {
                        separate += weight * counts[occupied[1] | second]
                            * counts[occupied[2] | (remaining ^ second)];
                    }
                }
                assert!(joined + split.iter().sum::<u128>() + separate <= 1_u128 << graph.edges);
                result.push(TerminalType { terminals, joined, split, separate });
            }
        }
    }
    result
}

struct Entry {
    name: String,
    graph: Graph,
    types: Vec<TerminalType>,
}

fn main() {
    let mut entries = Vec::new();
    for path in std::env::args().skip(1) {
        let content = fs::read_to_string(path).expect("read fixed graph6 list");
        for row in content.lines() {
            let graph = Graph::decode_graph6(row);
            if graph.adjacent.len() < 3 {
                continue;
            }
            let types = terminal_types(&graph);
            entries.push(Entry { name: row.to_string(), graph, types });
        }
    }
    assert_eq!(entries.len(),79);
    let mut tested = [0_u64;3];
    let mut hits = [0_u64;3];
    let mut confirmed_control = [false;3];
    for (i,left) in entries.iter().enumerate() {
        for right in &entries[i..] {
            let order = left.graph.adjacent.len()+right.graph.adjacent.len()-3;
            let Some(out) = ORDERS.iter().position(|&n|n==order) else { continue };
            let spanning = 1_u128 << (left.graph.edges+right.graph.edges);
            for lt in &left.types {
                for rt in &right.types {
                    for &alignment in &ALIGNMENTS {
                        let aligned = alignment.map(|v| rt.terminals[v]);
                        if (0..3).any(|a| (a+1..3).any(|b| {
                            left.graph.has_edge(lt.terminals[a],lt.terminals[b])
                                && right.graph.has_edge(aligned[a],aligned[b])
                        })) {
                            continue;
                        }
                        let right_split = alignment.map(|i| rt.split[i]);
                        let connections = lt.joined * (rt.joined + rt.split.iter().sum::<u128>() + rt.separate)
                            + rt.joined * (lt.split.iter().sum::<u128>() + lt.separate)
                            + (0..3).map(|k| lt.split[k] * (rt.split.iter().sum::<u128>()-right_split[k])).sum::<u128>();
                        tested[out] += 1;
                        if !confirmed_control[out] || 2*connections == spanning {
                            let glued = left.graph.glue(&right.graph,lt.terminals,aligned);
                            let check = glued.connected_counts()[(1 << order)-1];
                            assert_eq!(connections,check);
                            confirmed_control[out] = true;
                        }
                        if 2*connections == spanning {
                            hits[out] += 1;
                            println!(
                                "half order={order} left={} terminals={:?} right={} terminals={aligned:?} count={connections}",
                                left.name,lt.terminals,right.name
                            );
                        }
                    }
                }
            }
        }
    }
    for (i,order) in ORDERS.iter().enumerate() {
        assert!(confirmed_control[i]);
        println!("order={order} simple_gluings={} half_hits={}",tested[i],hits[i]);
    }
}
