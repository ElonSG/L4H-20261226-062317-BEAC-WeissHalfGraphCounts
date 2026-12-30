use std::fs;

fn graph6_mask(line: &str) -> u64 {
    let bytes = line.as_bytes();
    assert_eq!(bytes[0] - 63, 10);
    assert_eq!(bytes.len(), 9);
    let mut edge_mask = 0;
    for index in 0..48 {
        let byte = bytes[1 + index/6];
        assert!((63..=126).contains(&byte));
        let bit = ((byte-63) >> (5 - index%6)) & 1;
        if index < 45 {
            edge_mask |= u64::from(bit) << index;
        } else {
            assert_eq!(bit,0);
        }
    }
    edge_mask
}

fn parent_tables(mask: u64) -> ([i64; 512],[i64; 512]) {
    let mut adjacent = [0_usize;9];
    let mut position = 0;
    for v in 1..9 {
        for u in 0..v {
            if mask & (1 << position) != 0 {
                adjacent[v] |= 1 << u;
                adjacent[u] |= 1 << v;
            }
            position += 1;
        }
    }
    let mut weights = [1;512];
    let mut inverse = [1;512];
    for vertices in 1..512_usize {
        let first = vertices.trailing_zeros() as usize;
        let others = vertices ^ (1 << first);
        weights[vertices] = weights[others] << (adjacent[first] & others).count_ones();
        let mut outside = vertices;
        let mut total = 0;
        while outside != 0 {
            total += weights[outside] * inverse[vertices ^ outside];
            outside = (outside-1) & vertices;
        }
        inverse[vertices] = -total;
    }
    (weights,inverse)
}

fn print_pages(values: &[i64]) {
    for row in values.chunks(16) {
        let entries = row.iter().map(ToString::to_string).collect::<Vec<_>>().join(",");
        println!("  #[{entries}],");
    }
    println!("]");
}

fn main() {
    let data = fs::read_to_string("weiss-half-graphs.b3377d2.g6").expect("fixed graph6 list");
    let lines: Vec<_> = data.lines().filter(|line| line.starts_with('I')).collect();
    assert_eq!(lines.len(),12);
    let i: usize = std::env::args().nth(1).expect("witness index").parse().expect("integer index");
    let line = lines[i];
    let mask = graph6_mask(line);
    let base = mask & ((1<<36)-1);
    let neighbors = (mask >> 36) as usize;
    let (weights,inverse) = parent_tables(base);
    let edges = mask.count_ones();
    let count = (0..512_usize).map(|s| {
        let factor = 1 << (s & neighbors).count_ones();
        weights[s] * inverse[511^s] * factor
    }).sum::<i64>();
    assert_eq!(count*2, 1 << edges);
    let width = 80;
    let coeff_weight = weights.iter().sum::<i64>() as i128;
    let coeff_inverse = inverse.iter().map(|x| x.abs()).sum::<i64>() as i128;
    assert!(coeff_weight * coeff_inverse < 1_i128 << width);
    eprintln!("index={i} graph6={line} mask={mask} base={base} neighbors={neighbors} edges={edges} count={count}");
    println!("import WeissTenPackedWitnessCore\n\nnamespace WeissExecutableCount\n");
    println!("abbrev graphTen{i} := graph (maskEdges 10 {mask})");
    println!("private def weights : PagedCounts := #[");
    print_pages(&weights);
    println!("private def inverse : Array (Array Int) := #[");
    print_pages(&inverse);
    println!("theorem connectedTen{i} : connectedCount (maskEdges 10 {mask}) = {count} := by");
    println!("  apply packedTenCount {mask} {base} {neighbors} {width} weights inverse {count}");
    for _ in 0..5 {
        println!("  · decide +kernel");
    }
    println!("theorem tenHalf{i} : weissHalf graphTen{i} := by");
    println!("  apply (half_iff _ (fun e he => edges_iff.mp (maskEdges_loopless _ he))).mp");
    println!("  have hCard : (maskEdges 10 {mask}).card = {edges} := by decide +kernel");
    println!("  rw [half, decide_eq_true_eq, connectedTen{i}, hCard]");
    println!("  decide\n");
    println!("#print axioms tenHalf{i}");
    println!("\nend WeissExecutableCount");
}
