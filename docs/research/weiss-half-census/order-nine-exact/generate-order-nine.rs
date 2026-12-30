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

fn all_extensions(weights: &[i64; 256], inverse: &[i64; 256]) -> Vec<i64> {
    let size = weights.len();
    let full = size - 1;
    let mut values: Vec<_> = (0..size).map(|s| weights[s] * inverse[full ^ s]).collect();
    for vertex in 0..size.trailing_zeros() {
        let bit = 1 << vertex;
        for low in (0..size).filter(|&s| s & bit == 0) {
            let high = low | bit;
            let (a, b) = (values[low], values[high]);
            values[low] = a + b;
            values[high] = a + 2 * b;
        }
    }
    values
}

fn page<T: std::fmt::Display>(values: &[T]) -> String {
    values.chunks(16).map(|row| {
        let entries: Vec<_> = row.iter().map(ToString::to_string).collect();
        format!("#[{}]", entries.join(","))
    }).collect::<Vec<_>>().join(",\n  ")
}

fn coefficients(graph: &Graph) -> ([i64; 256], [i64; 256]) {
    let mut weights = [1_i64; 256];
    let mut inverse = [1_i64; 256];
    for set in 1..256_usize {
        let vertex = set.trailing_zeros() as usize;
        let rest = set ^ (1 << vertex);
        weights[set] = weights[rest] << (graph.adjacent[vertex] & rest).count_ones();
        let mut rem = set;
        let mut sum = 0;
        while rem != 0 {
            sum += weights[rem] * inverse[set ^ rem];
            rem = (rem - 1) & set;
        }
        inverse[set] = -sum;
    }
    (weights, inverse)
}

fn merged(
    values: &[String],
    join: &str,
) -> String {
    match values {
        [] => panic!("cannot combine empty range"),
        [only] => only.clone(),
        list => {
            let mid = list.len() / 2;
            format!("({join} {} {})", merged(&list[..mid],join), merged(&list[mid..],join))
        }
    }
}

fn ties_for(graph: &Graph, witnesses: &[Graph; 2], counts: Vec<i64>) -> Vec<String> {
    let mut matches = Vec::new();
    for (neighbors, count) in counts.into_iter().enumerate() {
        let edge_count = graph.edges + neighbors.count_ones() as usize;
        if 2 * count != 1_i64 << edge_count {
            continue;
        }
        let candidate = graph.with_new_vertex(neighbors);
        let (which, images) = witnesses.iter().enumerate().find_map(|(which, target)| {
            let mut images = Vec::new();
            if candidate.extend_isomorphism(target, &mut images, 0) {
                Some((which,images))
            } else {
                None
            }
        }).expect("all tied masks have a representative");
        let encoded = images.iter().rev().fold(0, |p, v| p*9+v);
        matches.push(format!("⟨{neighbors},{},{encoded}⟩", which == 1));
    }
    matches
}

fn main() {
    let start = std::time::Instant::now();
    let args: Vec<_> = std::env::args().collect();
    let packed = fs::read_to_string(&args[1]).expect("read pinned packed targets source");
    let pages: Vec<Vec<u64>> = packed.lines()
        .filter(|line| line.starts_with("private def page"))
        .map(|line| line.split_once("#[").expect("page literal").1.trim().trim_end_matches(']'))
        .map(|list| list.split(',').map(|mask| mask.parse().expect("mask")).collect())
        .collect();
    assert_eq!(pages.iter().map(Vec::len).sum::<usize>(), 12346);
    let modules_per_page: usize = args[2].parse().expect("modules per page");
    assert!((1..=8).contains(&modules_per_page));
    let output = std::path::Path::new(&args[3]);
    fs::create_dir_all(output).expect("snapshot directory");
    let witnesses = [Graph::from_edge_mask(9, 63936380040), Graph::from_edge_mask(9, 47033325960)];
    let mut ties_total = 0;
    let mut records = 0;
    let mut modules = Vec::new();
    let mut page_proofs = Vec::new();
    for (p, masks) in pages.iter().enumerate() {
        let chunk_size = masks.len().div_ceil(modules_per_page);
        let roster = masks.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(",");
        let parent_module = format!("WeissNineRoster{p:02}");
        let page_intro = format!("import WeissNineIndexedRanges\n\nnamespace WeissExecutableCount\n\ndef roster{p} : Array ℕ := #[{roster}]\n\nend WeissExecutableCount\n");
        fs::write(output.join(format!("{parent_module}.lean")), page_intro).expect("write roster");
        modules.push(parent_module.clone());
        let mut pieces = Vec::new();
        for (group, chunk) in masks.chunks(chunk_size).enumerate() {
            let begin = group * chunk_size;
            let end = begin + chunk.len();
            let module = format!("WeissNinePage{p:02}Part{group:02}");
            let mut text = format!("import {parent_module}\n\nnamespace WeissExecutableCount\n");
            let mut proofs = Vec::new();
            for (i, &mask) in chunk.iter().enumerate() {
                let id = begin + i;
                let graph = Graph::from_edge_mask(8, mask);
                let (weights, inverse) = coefficients(&graph);
                assert!(weights.iter().sum::<i64>() < 1 << 31);
                assert!(inverse.iter().map(|x| x.abs()).sum::<i64>() < 1 << 31);
                let matches = ties_for(&graph, &witnesses, all_extensions(&weights, &inverse));
                ties_total += matches.len();
                records += 1;
                text += &format!("\nprivate def weights{id} : PagedCounts := #[{}]\n", page(&weights));
                text += &format!("private def inverse{id} : Array (Array Int) := #[{}]\n", page(&inverse));
                text += &format!("private def ties{id} : List NineTie := [{}]\n", matches.join(","));
                text += &format!("private theorem verified{id} : checkNineBatchPacked {mask} weights{id} inverse{id} ties{id} = true := by\n  decide +kernel\n");
                text += &format!("private theorem index{id} : nineMaskRange {id} {} roster{p}.toList :=\n  nineMaskRange_single _ {id} {mask} (by decide +kernel) ⟨weights{id}, inverse{id}, ties{id}, verified{id}⟩\n", id+1);
                proofs.push(format!("index{id}"));
            }
            let piece = format!("packedNinePage{p}Part{group}");
            text += &format!("\ntheorem {piece} : nineMaskRange {begin} {end} roster{p}.toList :=\n  {}\n", merged(&proofs,"nineMaskRange_join"));
            pieces.push((module.clone(),piece));
            text += "\nend WeissExecutableCount\n";
            fs::write(output.join(format!("{module}.lean")), text).expect("write certificate module");
            modules.push(module);
        }
        let name = format!("WeissNinePackedPage{p:02}");
        let mut text = pieces.iter().map(|(m,_)| format!("import {m}\n")).collect::<String>();
        let page_name = format!("packedNinePage{p}");
        text += &format!("\nnamespace WeissExecutableCount\n\ntheorem {page_name} : nineRange {p} {} :=\n  nineRange_page {p} roster{p} {} (by decide +kernel) (by decide +kernel)\n    {}\n\nend WeissExecutableCount\n",
            p+1,masks.len(),merged(&pieces.iter().map(|(_,claim)| claim.clone()).collect::<Vec<_>>(),"nineMaskRange_join"));
        fs::write(output.join(format!("{name}.lean")), text).expect("write page aggregator");
        page_proofs.push((name.clone(),page_name));
        modules.push(name);
    }
    let mut text = String::from("import WeissPackedCover8\n");
    text += &page_proofs.iter().map(|(m,_)| format!("import {m}\n")).collect::<String>();
    text += &format!("\nnamespace WeissExecutableCount\n\ntheorem order_nine : weissClasses 9 2 :=\n  nine_of_packed_batches packedCover8\n    (nineRange_collect {} (by decide +kernel) {})\n\n#print axioms order_nine\n\nend WeissExecutableCount\n",
        pages.len(), merged(&page_proofs.iter().map(|(_,claim)| claim.clone()).collect::<Vec<_>>(),"nineRange_join"));
    fs::write(output.join("WeissNineFinal.lean"), text).expect("write final theorem");
    modules.push("WeissNineFinal".to_string());
    fs::write(output.join("order.txt"), modules.join("\n") + "\n").expect("write replay order");
    println!("pages={} parents={records} rows={} matches={ties_total} modules={} seconds={:.4} stop=completed",
        pages.len(), records*256, modules.len(), start.elapsed().as_secs_f64());
}
