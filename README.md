# Rank loss and progressive extensions at bounded matroid depth

Computational supplement to the paper by Lucas Wolff. The tests compare the constructions in the paper with direct enumeration on small instances. No proof depends on these computations.

## Reproduce the checks

From the root of this directory run `python3 -B verify.py`. The reference run used CPython 3.14.2 and only the standard library. The runner checks the file hashes in `SHA256SUMS`, runs ten suites with assertions enabled and compares their output with the logs in `expected/`. It prints one PASS line per suite. To run a single suite, use, for example, `python3 -B checks/geometry.py`.

## What each suite checks

| File in `checks/` | Comparison |
| --- | --- |
| structure.py | Partial trees, ranks, short-tree profiles and compatible splits |
| edge.py | Extension axioms, mixed ranks and tree contractions |
| trace.py | Deletion and lifting, including the conic example |
| restore.py | Cut closures, pivot bounds, erasures and simultaneous restoration |
| account.py | Erasure minima from direct enumeration and antichains |
| search.py | Basis and completion choices against directly computed optima |
| packing.py | Labelled families against the output of deletion, branching and restoration |
| support.py | Fundamental supports, partitions, pivots and additive decoding |
| geometry.py | Direct counts of subspaces against the recursion and small-field examples |
| cases.py | Worked examples including the conic, height-one optima and point counts |

The shared module `checks/base.py` implements finite matroid operations. Labels and page references in diagnostic output refer to the manuscript at the time of testing. The tests cover finite instances and do not constitute a formal verification.
