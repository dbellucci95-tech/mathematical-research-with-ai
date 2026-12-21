# Finite checks for extension preservation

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
