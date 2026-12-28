# Joint last-swap times in the type B oriented swap process

Yitzchak Shmalo

DOI: [10.5281/zenodo.25725526](https://doi.org/10.5281/zenodo.25725526)

The paper is [paper/main.pdf](paper/main.pdf), with its source beside it.

## Result

In the oriented swap process of type B the letters of a signed permutation are sorted into the longest element by
independent Poisson clocks, one on each adjacent pair and one, of rate mu > 0, on the sign of the first letter.
Jimmy He conjectured that the last times at which the n clocks act have jointly the law of n point-to-point passage
times in half-space exponential last passage percolation, the endpoints running along an antidiagonal. He showed
that the single times have the right laws. The paper proves the joint statement.

## Files

- `check.py` tests the identities and the theorem in small cases (n at most 5). Run `python check.py`.
- `python check.py figure` writes `figure_data.dat`, the data of Figure 1. It takes several minutes.

Only the Python standard library is needed. The proofs do not rely on the computer.
