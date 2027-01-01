# Graphs used in the experiments

The program reads a text file whose first line is `n m`, followed by one edge "u v" per line, vertices numbered from 0.
`src/benchmark.py` downloads and converts the public graphs automatically.

## Real networks — SNAP (https://snap.stanford.edu/data/)
| name in paper | SNAP file |
|---|---|
| ca-AstroPh    | ca-AstroPh.txt.gz |
| email-Enron   | email-Enron.txt.gz |
| cit-HepTh     | cit-HepTh.txt.gz |
| soc-Slashdot  | soc-Slashdot0902.txt.gz |
| com-DBLP      | com-dblp.ungraph.txt.gz |
| web-Google    | web-Google.txt.gz |
| com-YouTube   | com-youtube.ungraph.txt.gz |
| ego-Twitter   | twitter_combined.txt.gz |
| as-skitter    | as-skitter.txt.gz |
| wiki-Talk     | wiki-Talk.txt.gz |
| soc-Pokec     | soc-pokec-relationships.txt.gz |

## DIMACS clique benchmark
http://archive.dimacs.rutgers.edu/pub/challenge/graph/benchmarks/clique/
MANN_a9, brock200_4, johnson16-2-4, p_hat1000-1, sanr400_0.5, hamming8-4,
p_hat300-2, DSJC500_5, keller4 (clq format; converted to edge lists by the scripts).

## Generated graphs (built by the scripts, deterministic)
- **Keller graph** of dimension 4 (full graph on 256 vertices).
- **AND graph (12 bits)**: vertices 1..4095, adjacent when bitwise AND is zero.
- **Moon–Moser** graph on 42 vertices (the 3^(n/3) extremal graph).
- **Random** G(n,p) instances, generated with fixed seeds in `src/test.py` / `src/benchmark.py`.
