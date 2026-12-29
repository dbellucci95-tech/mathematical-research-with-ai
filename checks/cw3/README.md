# Finite checks for extension preservation · v1.3

Run these commands from the directory containing `check_graphs.cpp`. Use a C++17 compiler with GCC or Clang bit-count builtins. The recorded run used GCC 14.2.0. Keep assertions enabled.

```sh
set -eu
mkdir -p build
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check_graphs.cpp -o build/check_graphs
build/check_graphs > build/observed.json
cmp check_graphs.json build/observed.json
```

The program uses Boolean and integer operations. The companion JSON records each test count. The commands completed successfully and reproduced the file byte for byte.

## Graph family

- For n from 3 to 29 the program constructs the graph from its adjacency rule, compares it with a three-label construction and checks all mixed pairs in the contraction sequence. It also checks a four-vertex induced path and counts exactly two parameter triples.
- For n from 3 to 8, the program evaluates the sentence over every proper induced restriction, including the empty graph. It rejects all 1,397,754 restrictions. All parameter choices are available on each restriction.
- For the same range, the program checks all 1,397,760 extensions by one vertex. For n = 3 it also tests all 2,097,152 extensions by two vertices, including both choices of the edge between them. The original parameter triple works in all 3,494,912 extensions. The JSON classifies each extension by the first applicable reason. At n = 3 only 37 of the 1,024 one-vertex extensions satisfy the local conditions at that triple. The remaining extensions satisfy the implication because one of the conditions fails.
- As a control, the program removes the unique-head condition. The modified sentence fails under an explicit extension of the ten-vertex graph. The original sentence still holds.

## Other graphs

Of all 2,097,152 labelled simple graphs on seven vertices, 76,230 satisfy the sentence. All 9,757,440 extensions of these models by an eighth vertex also satisfy it. The program evaluates the full sentence in both orders.

These finite computations test the implementation and the stated cases. The proofs of preservation, minimality and the width bounds for all graph orders are in the manuscript.

## Historical implementation · v1.2

Run from this directory with Python 3.10 or later and the standard library. Leave assertions enabled.

```sh
python3 -B check.py
```

For each of the 11 graphs $G_n$ with $3 \le n \le 13$, the script compares the three-label expression with the edge definition and checks every red pair after each contraction. It finds exactly two witness tuples for $P$ up to permutation of the three independent neighbours. Both satisfy $A$ and $B$. All 220 single-vertex deletions agree with restriction of the expression and fail $\Phi$.

For $3 \le n \le 9$, the script checks all 10,924 induced restrictions retaining the witness vertices, including the seven full graphs. Only the full graphs satisfy $\Phi$. A restriction omitting a required vertex cannot introduce a witness tuple because each tuple is determined by incidences among its vertices.

For $3 \le n \le 5$, the script tries every neighbourhood of one added vertex, once for each original tuple. Every test satisfies $A \Rightarrow B$.

| n | Tests | Tests satisfying A |
|---|---:|---:|
| 3 | 2,048 | 74 |
| 4 | 8,192 | 88 |
| 5 | 32,768 | 110 |

These checks cover the specified graphs and extensions only. They do not prove preservation for arbitrary finite graphs or minimality for all $n$.
