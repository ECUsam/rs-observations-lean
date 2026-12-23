# Algebraic lemmas for Reed–Solomon observations

Lean 4 companion to *The Arithmetic Cost of Distinguishing Reed–Solomon Words at Random Points* by Yanzhao Wang, Nara Institute of Science and Technology.

[RSAlgebra.lean](RSAlgebra.lean) contains eight theorems in the `RS` namespace. They justify three steps of the paper. **The main arithmetic lower bound remains a paper proof.**

## What is checked

| Step | Lean declarations | Result |
| --- | --- | --- |
| Scalar descent | [`descend_rows`, `critical_rows`](RSAlgebra.lean#L24-L50) | A finite row relation with coefficients in a field extension descends to the base field. The extension may be infinite or inseparable. |
| Frobenius and zero gradients | [`coeff_frobenius`, `support_divisible`, `pure_power`, `homogeneous_remainder`](RSAlgebra.lean#L58-L132) | Taking a power of prime order scales the coefficient indices. Over a perfect field of characteristic $p$, a nonzero homogeneous polynomial of degree $D$ with zero gradient has a homogeneous $p$-th root of degree $D/p$, and $p$ divides $D$. |
| Filtered moments | [`hankel_filter`, `moments_test`](RSAlgebra.lean#L143-L188) | For distinct nodes and nonzero weights, a filtered Hankel determinant is nonzero exactly when the filter is nonzero at every node. Only the moment identities used by the matrix are required. |

The row relation, the vanishing gradient and the relevant moment identities enter as hypotheses. The proofs that produce these hypotheses, including the geometric and Taylor constructions, remain in the paper. The files here also leave point counting, permutation separation and the final rank comparison to the paper.

## Reproduce

With Git and [elan](https://github.com/leanprover/elan) installed, run the following commands from a shell.

```sh
git clone https://github.com/ECUsam/rs-observations-lean.git
cd rs-observations-lean
lake exe cache get
lake env lean -DwarningAsError=true -j2 RSAlgebra.lean
```

The first run fetches Lean and the pinned dependencies. The project uses Lean **4.36.0** and [mathlib at `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [manifest](lake-manifest.json) fixes transitive revisions. Run `lake build` to build the library.

The [eight axiom checks](RSAlgebra.lean#L191-L198) at the end of the source print the dependencies of each declaration. Expect only `propext`, `Classical.choice` and `Quot.sound`. The [verification log](verification.txt) records the source digest and the compiler output.
