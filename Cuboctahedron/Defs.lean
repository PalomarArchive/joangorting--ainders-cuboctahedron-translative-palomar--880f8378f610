/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Shared Definitions for `Cuboctahedron` (Verbatim Match to `Challenge.lean`)
-/

@[expose] public section

namespace Cuboctahedron

open MeasureTheory Filter
open scoped ENNReal Pointwise

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Regular cuboctahedron `CO ⊂ ℝ³` with the twelve vertices `(±1, ±1, 0), (±1, 0, ±1),
(0, ±1, ±1)` (all twenty-four pairwise adjacent Euclidean edge lengths equal `√2`). -/
noncomputable def CO : Set E :=
  convexHull ℝ
    { !₂[(1 : ℝ), 1, 0], !₂[1, -1, 0], !₂[-1, 1, 0], !₂[-1, -1, 0],
      !₂[1, 0, 1], !₂[1, 0, -1], !₂[-1, 0, 1], !₂[-1, 0, -1],
      !₂[0, 1, 1], !₂[0, 1, -1], !₂[0, -1, 1], !₂[0, -1, -1] }

/-- A set of translation vectors `X ⊆ ℝ³` forms a translative packing of `CO` if the translates
`x + interior CO` (`x ∈ X`) are pairwise disjoint (boundary contact is permitted). -/
def Packing (X : Set E) : Prop :=
  X.PairwiseDisjoint (fun x => (x + ·) '' interior CO)

/-- Upper translative packing density of `X + CO` measured via outer Lebesgue volume in
Euclidean balls `Metric.ball 0 R` as `R → ∞`. -/
noncomputable def upperDensity (X : Set E) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((X + CO) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

/-- Supremum translative packing density `δ_T(CO)` of the regular cuboctahedron in `ℝ³`
(origin-centered Euclidean-ball convention; yields the same supremum over all packings as
moving-center balls). -/
noncomputable def deltaT : ℝ≥0∞ :=
  ⨆ X : Set E, ⨆ _ : Packing X, upperDensity X

end Cuboctahedron
