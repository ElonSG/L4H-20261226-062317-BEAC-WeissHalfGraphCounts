#[allow(dead_code)]
mod gluing {
    include!(env!("BEAC_GLUING_SOURCE"));

    pub fn verify(row: &str) {
        let graph = Graph::decode_graph6(row);
        assert_eq!(graph.adjacent.len(),13);
        assert_eq!(graph.edges,31);
        let counts = graph.connected_counts();
        let total = 1_u128 << graph.edges;
        let connected = counts[(1 << 13)-1];
        assert_eq!(2*connected,total);
        let degrees = graph.adjacent.iter().map(|row| row.count_ones()).collect::<Vec<_>>();
        println!("graph6={row} order=13 edges={} connected={connected} total={total} degrees={degrees:?}",graph.edges);
        for b in 1..13 {
            for a in 0..b {
                if graph.has_edge(a,b) {
                    println!("{a} {b}");
                }
            }
        }
    }
}

fn main() {
    let input = std::env::args().nth(1).expect("graph6 file");
    let text = std::fs::read_to_string(input).expect("read graph6 input");
    gluing::verify(text.trim_end());
}
