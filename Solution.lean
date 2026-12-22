/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Cuboctahedron.Defs
import Cuboctahedron.Main

/-!
# Solution: Upper Bound `δ_T(CO) ≤ 918912684 / 1000000000` on the 3D Translative Packing Density of the Regular Cuboctahedron

Exposes the exact `Challenge.lean` definitions (via `Cuboctahedron.Defs`) and proves:
- `Cuboctahedron.upper_bound : deltaT ≤ 918912684 / 1000000000`
- `Cuboctahedron.co_beats_prior_records`

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace Cuboctahedron

open scoped ENNReal

/-- Main upper bound `δ_T(CO) ≤ 0.918912684`. -/
theorem upper_bound : deltaT ≤ (918912684 : ℝ≥0∞) / 1000000000 :=
  upper_bound_proof

/-- Combined upper bound strictly improving Alexander Pütz (2016, `0.920833460`) and
Dostert et al. (*DCG* 2017, `0.936420888`). -/
theorem co_beats_prior_records :
    deltaT ≤ (918912684 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (920833460 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (936420888 : ℝ≥0∞) / 1000000000 :=
  co_beats_prior_records_proof

end Cuboctahedron
