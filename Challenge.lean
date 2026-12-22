/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Upper Bound `δ_T(CO) ≤ 918912684 / 1000000000` on the 3D Translative Packing Density of the Regular Cuboctahedron

Defines the regular cuboctahedron `CO ⊂ ℝ³` as the convex hull of the twelve vertices
`(±1, ±1, 0), (±1, 0, ±1), (0, ±1, ±1)` in `EuclideanSpace ℝ (Fin 3)` (all twenty-four edges
having Euclidean length `√2`), arbitrary translative packings `Packing X` (permitting boundary
contact and making no countability or measurability assumption on `X`), upper Lebesgue packing
density `upperDensity X` over Euclidean balls `Metric.ball 0 R`, and the supremum translative
packing density `deltaT`.

States the upper bound `deltaT ≤ 918912684 / 1000000000`, strictly improving the published
bound `0.936420888` of Dostert, Guzmán, de Oliveira Filho, and Vallentin (*Discrete Comput. Geom.*
58, 2017, arXiv:1510.02331) and the master's-thesis bound `0.920833460` of Alexander Pütz
(University of Cologne, 2016), closing `96.98%` of Dostert et al.'s gap to Hoylman's lattice
lower bound `45/49 ≈ 0.918367347`.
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

/-- Main upper bound `δ_T(CO) ≤ 0.918912684`. -/
theorem upper_bound : deltaT ≤ (918912684 : ℝ≥0∞) / 1000000000 := by
  sorry

/-- Combined upper bound strictly improving Alexander Pütz (2016, `0.920833460`) and
Dostert et al. (*DCG* 2017, `0.936420888`). -/
theorem co_beats_prior_records :
    deltaT ≤ (918912684 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (920833460 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (936420888 : ℝ≥0∞) / 1000000000 := by
  sorry

end Cuboctahedron
