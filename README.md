# Regular Cuboctahedron Translative Packing Upper Bound (`δ_T(CO) ≤ 0.918912684`)

Self-contained Lean `v4.36.0` / Mathlib `v4.36.0` formalization proving that the 3D translative packing density of the regular cuboctahedron satisfies

$$\delta_T(\mathrm{CO}) \le \frac{918\,912\,684}{1\,000\,000\,000} = 0.918912684,$$

strictly improving both Dostert, Guzmán, de Oliveira Filho, and Vallentin (*Discrete Comput. Geom.* 58, 2017, `0.936420888`) and Alexander Pütz (Master's thesis, University of Cologne, 2016, `0.920833460`), and closing **`96.98%`** of Dostert et al.'s gap (and **`77.89%`** of Pütz's gap) to Hoylman's optimal lattice packing density `45/49 ≈ 0.918367347`.

Because the regular tetrahedron $T$ and the regular cuboctahedron $\mathrm{CO}$ share the same difference body up to scaling ($\mathrm{CO} - \mathrm{CO} = 2\mathrm{CO}$ is homothetic to $T - T$, with $\mathrm{vol}(\mathrm{CO}) / \mathrm{vol}(T) = 5/2$ at matched difference-body scale), any Cohn–Elkies witness for $T$ yields a bound for $\mathrm{CO}$ scaled by $5/2$ (matching the $5/2$ ratio in Dostert et al. and Pütz). This repository provides a standalone, direct Lean `v4.36.0` formalization of $\delta_T(\mathrm{CO}) \le 0.918912684$ from Anders Houlberg, *"Computer-Assisted Upper Bounds for Translative Packings of Three-Dimensional Platonic and Archimedean Polytopes"* (`DOI: 10.5281/zenodo.25494357`), verifying both the geometry of `CO` and the shared degree-30 witness directly inside Lean `v4.36.0` with zero floating-point arithmetic.

## Headline Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| Theorem | Statement | Axioms |
|---|---|---|
| `Cuboctahedron.upper_bound` | `deltaT ≤ (918912684 : ℝ≥0∞) / 1000000000` | `propext`, `Classical.choice`, `Quot.sound` |
| `Cuboctahedron.co_beats_prior_records` | `deltaT ≤ 918912684 / 1000000000 ∧ deltaT < 920833460 / 1000000000 ∧ deltaT < 936420888 / 1000000000` | `propext`, `Classical.choice`, `Quot.sound` |

- **Zero `sorry`** in `Solution.lean` and all imported `Cuboctahedron.*` modules (only the two intended stubs in `Challenge.lean`).
- **Zero `native_decide`**, zero `ofReduceBool`, zero floating-point arithmetic (`Float`), zero `unsafe`/`partial`/`extern`.
- **100% `module` headers** across all 38 `.lean` files (`Challenge.lean` imports only Mathlib; `Solution.lean` does not import `Challenge.lean`).
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`).
- **License:** `CC-BY-NC-SA-4.0` (see `LICENSE`).

## Proof Architecture
- `Challenge.lean` / `Cuboctahedron/Defs.lean`: Textbook definitions of `CO` (convex hull of the 12 vertices `(±1, ±1, 0), (±1, 0, ±1), (0, ±1, ±1)`, all 24 edges of Euclidean length `√2`), `Packing X` (arbitrary translative packings permitting boundary contact, with no periodicity, countability, or measurability assumption on `X`), `upperDensity X`, and `deltaT`.
- `Cuboctahedron/HermiteFourier.lean`, `Cuboctahedron/CohnElkies.lean`, `Cuboctahedron/Geometry.lean`, `Cuboctahedron/PackingBound.lean`: 3D Gaussian–Hermite Fourier transform, 3D Poisson summation, Gaussian–Hermite 3D Cohn–Elkies linear programming bound (for finite sums of products of even Gaussian–Hermite functions) applied to arbitrary translative packings of `CO`, exact H-representation of `CO`, difference-body separation implication for disjoint open translates (`max(|d_i|) ≥ 2` or `|d_0|+|d_1|+|d_2| ≥ 4`), and `volume CO ≤ 20/3`.
- `Cuboctahedron/CholeskyNat.lean`, `Cuboctahedron/CertW1..3.lean`, `Cuboctahedron/GramCore.lean`, `Cuboctahedron/GramW.lean`, `Cuboctahedron/Kronecker.lean`, `Cuboctahedron/CheckGram1..3.lean`, `Cuboctahedron/PolyIdentities.lean`: Pure GMP-`Nat` PSD verification of all 10 `W_int` irrep blocks via a scaled Cholesky approximation with an exact integer diagonal-dominance check on the symmetric residual (`S = 2^40`, 342 rows total) + 54 1D-Kronecker polynomial identities proving `f̂(u) ≥ 0` everywhere on `ℝ^3` and exact origin values `f(0), f̂(0)`.
- `Cuboctahedron/BernsteinNat.lean`, `Cuboctahedron/BernsteinTree.lean`, `Cuboctahedron/BernBridge.lean`, `Cuboctahedron/CertExt1*.lean`: Checkpointed degree-15 pure GMP-`Nat` Bernstein subdivision tree (143 splits, 144 strictly negative leaves) proving `P(y) < 0` on Chart 1 (`y_0 ≥ 21/10`).
- `Cuboctahedron/Chart2Core.lean`, `Cuboctahedron/CertExt2*.lean`: Zero-split 5-pass 1D-binomial exact 3D-simplex negativity proof verifying all 5,456 degree-30 simplex coefficients are strictly negative on Chart 2 (`y_0 < 21/10`, `y_0 + y_1 + y_2 ≥ 21/5`).
- `Cuboctahedron/Main.lean` / `Solution.lean`: Final assembly proving `Cuboctahedron.upper_bound` and `Cuboctahedron.co_beats_prior_records`.

## Build and Verification Commands

```bash
# 1. Verify repository manifest
shasum -a 256 -c SHA256SUMS.txt

# 2. Strict zero-warning build of library and Solution (Challenge has 2 intended stubs)
lake --wfail build
lake build Challenge

# 3. Lean kernel fresh replay
lake env leanchecker --fresh -v Solution
```
