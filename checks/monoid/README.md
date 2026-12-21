# Finite checks for monoid compression

Run from this directory with Python 3.10 or later and the standard library. Keep the three scripts together.

```sh
python3 -B check_compression.py
python3 -B check_words.py
python3 -B check_resolution.py
```

## Conormal sequence

The first script compares predicted dimensions with direct ranks of products of relation differences and lifts of annihilator pairs. It tests 338 single-relation cases and 24 two-relation cases through degree 10, then nine further cases through degree 13. Each case includes a choice of seal. All 4,108 degree checks agree over both $\mathbb F_2$ and $\mathbb F_3$, giving 8,216 comparisons.

The correction is nonzero in 343 degrees. Omitting the balancing over $E$ gives a wrong dimension in 18 degrees. For example, with `aaaaa = aabaa` and seal `aa`, the image in degree 9 has dimension 5, while the unbalanced calculation gives 6.

## Return words

The second script checks all 126 nonempty binary seals of length at most six. It verifies 642 short-return conditions, 123,564 longer connector conditions, 1,585,650 factorizations with exterior words and 851,718 products. The factorizations include 121,086 empty middle words and 109,554 proper overlaps.

It also checks two graded examples over $\mathbb F_2$ through the degrees shown. The last two columns give the predicted decomposition of the dimension of $J/J^2$ in the final degree.

| Seal | Degree | dim J | dim J² | Kernel | Quotient |
|---|---:|---:|---:|---:|---:|
| `aa` | 16 | 26,984 | 2,925 | 4,563 | 19,496 |
| `aba` | 19 | 46,752 | 320 | 2,048 | 44,384 |

## Periodic resolution

For `aba = aca`, the third script checks integral exactness in word degrees 0 through 8 by testing consecutive composites, ranks and unit pivots. In degree 8 the monoid algebra has rank 5,257 and the first four differentials have ranks 44,372, 1,252, 100 and 6.

These bounded computations do not prove integral exactness in general or the homological finiteness theorem.
