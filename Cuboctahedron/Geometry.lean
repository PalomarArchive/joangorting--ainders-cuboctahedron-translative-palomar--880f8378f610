/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Cuboctahedron.Defs
public import Cuboctahedron.CohnElkies
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Regular Cuboctahedron Geometry and Volume Upper Bound

Establishes for the regular cuboctahedron `CO ⊂ ℝ³` (convex hull of the 12 vertices
`(±1, ±1, 0), (±1, 0, ±1), (0, ±1, ±1)`):
1. H-representation `CO_subset_HPoly` / `HPoly_subset_CO` and interior containment
   `strictHPoly_subset_interior_CO`.
2. Difference-body separation `co_diff_exterior` (if `a + interior CO` and `b + interior CO`
   are disjoint, then `d = a - b` lies outside `{d | max |d_i| < 2 ∧ ∑ |d_i| < 4}`).
3. Exact volume upper bound `volume_CO_le : volume CO ≤ ENNReal.ofReal (20 / 3)`.
-/

@[expose] public section

namespace Cuboctahedron

open Real MeasureTheory Filter
open scoped ENNReal Pointwise BigOperators

/-- Closed H-polytope defining the regular cuboctahedron `CO`. -/
def HPoly : Set E :=
  { x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 0| + |x 1| + |x 2| ≤ 2 }

/-- Open strict H-polytope contained in `interior CO`. -/
def StrictHPoly : Set E :=
  { x : E | |x 0| < 1 ∧ |x 1| < 1 ∧ |x 2| < 1 ∧ |x 0| + |x 1| + |x 2| < 2 }

lemma convex_HPoly : Convex ℝ HPoly := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2, hxs⟩
  rcases hy with ⟨hy0, hy1, hy2, hys⟩
  have htri : ∀ i : Fin 3, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = |a| * |x i| + |b| * |y i| := by rw [abs_mul, abs_mul]
      _ = a * |x i| + b * |y i| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [htri 0, mul_le_mul_of_nonneg_left hx0 ha, mul_le_mul_of_nonneg_left hy0 hb]
  · linarith [htri 1, mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · linarith [htri 2, mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  · linarith [htri 0, htri 1, htri 2, mul_le_mul_of_nonneg_left hxs ha, mul_le_mul_of_nonneg_left hys hb]

lemma CO_subset_HPoly : CO ⊆ HPoly := by
  unfold CO
  refine convexHull_min ?_ convex_HPoly
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [HPoly, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

lemma mem_CO_coord_abs_le_one {x : E} (hx : x ∈ CO) (i : Fin 3) : |x i| ≤ 1 := by
  rcases CO_subset_HPoly hx with ⟨h0, h1, h2, _⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma mem_CO_l1_le_two {x : E} (hx : x ∈ CO) : |x 0| + |x 1| + |x 2| ≤ 2 :=
  (CO_subset_HPoly hx).2.2.2

lemma isOpen_StrictHPoly : IsOpen StrictHPoly := by
  have p0 : Continuous (fun x : E => |x 0|) := (PiLp.continuous_apply 2 _ 0).abs
  have p1 : Continuous (fun x : E => |x 1|) := (PiLp.continuous_apply 2 _ 1).abs
  have p2 : Continuous (fun x : E => |x 2|) := (PiLp.continuous_apply 2 _ 2).abs
  have ps : Continuous (fun x : E => |x 0| + |x 1| + |x 2|) := (p0.add p1).add p2
  have heq : StrictHPoly =
      {x : E | |x 0| < 1} ∩ ({x : E | |x 1| < 1} ∩ ({x : E | |x 2| < 1} ∩ {x : E | |x 0| + |x 1| + |x 2| < 2})) := by
    ext x; simp [StrictHPoly]
  rw [heq]
  exact (isOpen_lt p0 continuous_const).inter
    ((isOpen_lt p1 continuous_const).inter
      ((isOpen_lt p2 continuous_const).inter (isOpen_lt ps continuous_const)))

private lemma mem_CO_signed_xy {s0 s1 : ℝ} (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1) :
    (!₂[s0, s1, (0 : ℝ)] : E) ∈ CO := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    exact subset_convexHull ℝ _ (by simp)

private lemma mem_CO_signed_xz {s0 s2 : ℝ} (h0 : s0 = 1 ∨ s0 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    (!₂[s0, (0 : ℝ), s2] : E) ∈ CO := by
  rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    exact subset_convexHull ℝ _ (by simp)

private lemma mem_CO_signed_yz {s1 s2 : ℝ} (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    (!₂[(0 : ℝ), s1, s2] : E) ∈ CO := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    exact subset_convexHull ℝ _ (by simp)

private lemma mem_CO_midpoint {u v w : E} (hu : u ∈ CO) (hv : v ∈ CO)
    (h0 : (1 / 2 : ℝ) * u 0 + (1 / 2 : ℝ) * v 0 = w 0)
    (h1 : (1 / 2 : ℝ) * u 1 + (1 / 2 : ℝ) * v 1 = w 1)
    (h2 : (1 / 2 : ℝ) * u 2 + (1 / 2 : ℝ) * v 2 = w 2) : w ∈ CO := by
  have hc := convex_convexHull ℝ _ hu hv (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = w := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rwa [heq] at hc

private lemma mem_CO_origin : (!₂[(0 : ℝ), 0, 0] : E) ∈ CO :=
  mem_CO_midpoint (mem_CO_signed_xy (Or.inl rfl) (Or.inl rfl))
    (mem_CO_signed_xy (Or.inr rfl) (Or.inr rfl))
    (by simp) (by simp) (by simp)

private lemma mem_CO_axis0 {s0 : ℝ} (h0 : s0 = 1 ∨ s0 = -1) : (!₂[s0, (0 : ℝ), 0] : E) ∈ CO :=
  mem_CO_midpoint (mem_CO_signed_xy h0 (Or.inl rfl)) (mem_CO_signed_xy h0 (Or.inr rfl))
    (by simp; ring) (by simp) (by simp)

private lemma mem_CO_axis1 {s1 : ℝ} (h1 : s1 = 1 ∨ s1 = -1) : (!₂[(0 : ℝ), s1, 0] : E) ∈ CO :=
  mem_CO_midpoint (mem_CO_signed_xy (Or.inl rfl) h1) (mem_CO_signed_xy (Or.inr rfl) h1)
    (by simp) (by simp; ring) (by simp)

private lemma mem_CO_axis2 {s2 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) : (!₂[(0 : ℝ), 0, s2] : E) ∈ CO :=
  mem_CO_midpoint (mem_CO_signed_xz (Or.inl rfl) h2) (mem_CO_signed_xz (Or.inr rfl) h2)
    (by simp) (by simp) (by simp; ring)

private lemma convex_comb4 {v0 v1 v2 v3 : E} (w0 w1 w2 w3 : ℝ)
    (hv0 : v0 ∈ CO) (hv1 : v1 ∈ CO) (hv2 : v2 ∈ CO) (hv3 : v3 ∈ CO)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w0 + w1 + w2 + w3 = 1) :
    w0 • v0 + w1 • v1 + w2 • v2 + w3 • v3 ∈ CO := by
  have hconv : Convex ℝ CO := convex_convexHull ℝ _
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (![v0, v1, v2, v3] i) ∈ CO := by
    intro i _; fin_cases i <;> assumption
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ (![w0, w1, w2, w3] i) := by
    intro i _; fin_cases i <;> assumption
  have hws : ∑ i : Fin 4, (![w0, w1, w2, w3] i) = 1 := by
    simp [Fin.sum_univ_four]; linarith
  have hcomb := hconv.sum_mem hw hws hmem
  convert hcomb using 1
  simp [Fin.sum_univ_four, add_assoc]

lemma HPoly_subset_CO : HPoly ⊆ CO := by
  intro x hx
  rcases hx with ⟨h0, h1, h2, hs⟩
  let a : ℝ := |x 0|
  let b : ℝ := |x 1|
  let c : ℝ := |x 2|
  let s0 : ℝ := if 0 ≤ x 0 then 1 else -1
  let s1 : ℝ := if 0 ≤ x 1 then 1 else -1
  let s2 : ℝ := if 0 ≤ x 2 then 1 else -1
  have hs0 : s0 = 1 ∨ s0 = -1 := by dsimp [s0]; split_ifs <;> simp
  have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
  have hs2 : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; split_ifs <;> simp
  have hx0 : x 0 = a * s0 := by
    dsimp [a, s0]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hx1 : x 1 = b * s1 := by
    dsimp [b, s1]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hx2 : x 2 = c * s2 := by
    dsimp [c, s2]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hc0 : 0 ≤ c := abs_nonneg _
  have ha1 : a ≤ 1 := h0
  have hb1 : b ≤ 1 := h1
  have hc1 : c ≤ 1 := h2
  have habc : a + b + c ≤ 2 := hs
  have hxy : (!₂[s0, s1, (0 : ℝ)] : E) ∈ CO := mem_CO_signed_xy hs0 hs1
  have hxz : (!₂[s0, (0 : ℝ), s2] : E) ∈ CO := mem_CO_signed_xz hs0 hs2
  have hyz : (!₂[(0 : ℝ), s1, s2] : E) ∈ CO := mem_CO_signed_yz hs1 hs2
  have ho : (!₂[(0 : ℝ), 0, 0] : E) ∈ CO := mem_CO_origin
  by_cases hca : b + c ≤ a
  · have hcomb := convex_comb4 b c (a - b - c) (1 - a)
      hxy hxz (mem_CO_axis0 hs0) ho hb0 hc0 (by linarith) (by linarith) (by ring)
    have heq : b • !₂[s0, s1, (0 : ℝ)] + c • !₂[s0, (0 : ℝ), s2] +
        (a - b - c) • !₂[s0, (0 : ℝ), 0] + (1 - a) • !₂[(0 : ℝ), 0, 0] = x := by
      ext i; fin_cases i
      · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx0]; ring
      · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx1]
      · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx2]
    rwa [heq] at hcomb
  · by_cases hcb : a + c ≤ b
    · have hcomb := convex_comb4 a c (b - a - c) (1 - b)
        hxy hyz (mem_CO_axis1 hs1) ho ha0 hc0 (by linarith) (by linarith) (by ring)
      have heq : a • !₂[s0, s1, (0 : ℝ)] + c • !₂[(0 : ℝ), s1, s2] +
          (b - a - c) • !₂[(0 : ℝ), s1, 0] + (1 - b) • !₂[(0 : ℝ), 0, 0] = x := by
        ext i; fin_cases i
        · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx0]
        · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx1]; ring
        · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx2]
      rwa [heq] at hcomb
    · by_cases hcc : a + b ≤ c
      · have hcomb := convex_comb4 a b (c - a - b) (1 - c)
          hxz hyz (mem_CO_axis2 hs2) ho ha0 hb0 (by linarith) (by linarith) (by ring)
        have heq : a • !₂[s0, (0 : ℝ), s2] + b • !₂[(0 : ℝ), s1, s2] +
            (c - a - b) • !₂[(0 : ℝ), 0, s2] + (1 - c) • !₂[(0 : ℝ), 0, 0] = x := by
          ext i; fin_cases i
          · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx0]
          · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx1]
          · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx2]; ring
        rwa [heq] at hcomb
      · have hcomb := convex_comb4 ((a + b - c) / 2) ((a + c - b) / 2) ((b + c - a) / 2) (1 - (a + b + c) / 2)
          hxy hxz hyz ho (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
        have heq : ((a + b - c) / 2) • !₂[s0, s1, (0 : ℝ)] + ((a + c - b) / 2) • !₂[s0, (0 : ℝ), s2] +
            ((b + c - a) / 2) • !₂[(0 : ℝ), s1, s2] + (1 - (a + b + c) / 2) • !₂[(0 : ℝ), 0, 0] = x := by
          ext i; fin_cases i
          · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx0]; ring
          · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx1]; ring
          · dsimp only; simp [PiLp.add_apply, PiLp.smul_apply, hx2]; ring
        rwa [heq] at hcomb

lemma strictHPoly_subset_interior_CO : StrictHPoly ⊆ interior CO := by
  refine interior_maximal ?_ isOpen_StrictHPoly
  intro x hx
  exact HPoly_subset_CO ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

/-- Difference-body separation for the regular cuboctahedron `CO`:
if `a + interior CO` and `b + interior CO` are disjoint, then `d = a - b` satisfies
`2 ≤ |d 0| ∨ 2 ≤ |d 1| ∨ 2 ≤ |d 2| ∨ 4 ≤ |d 0| + |d 1| + |d 2|`. -/
lemma co_diff_exterior {a b : E}
    (hdisj : Disjoint ((a + ·) '' interior CO) ((b + ·) '' interior CO)) :
    2 ≤ |a 0 - b 0| ∨ 2 ≤ |a 1 - b 1| ∨ 2 ≤ |a 2 - b 2| ∨
    4 ≤ |a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2| := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h0, h1, h2, hs⟩
  let d : E := a - b
  let u : E := -((1 / 2 : ℝ) • d)
  let v : E := (1 / 2 : ℝ) • d
  have hu_abs : ∀ i : Fin 3, |u i| = (1 / 2 : ℝ) * |a i - b i| := by
    intro i
    simp only [u, d, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_neg, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hv_abs : ∀ i : Fin 3, |v i| = (1 / 2 : ℝ) * |a i - b i| := by
    intro i
    simp only [v, d, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hu : u ∈ StrictHPoly := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hu_abs] <;> linarith
  have hv : v ∈ StrictHPoly := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hv_abs] <;> linarith
  have hmeet : a + u = b + v := by
    ext i
    simp only [u, v, d, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hmemA : a + u ∈ (a + ·) '' interior CO := ⟨u, strictHPoly_subset_interior_CO hu, rfl⟩
  have hmemB : a + u ∈ (b + ·) '' interior CO := ⟨v, strictHPoly_subset_interior_CO hv, hmeet.symm⟩
  exact Set.disjoint_left.mp hdisj hmemA hmemB

/-- Volume of the unit corner simplex `{u ∈ (0,1)^3 | u0 + u1 + u2 < 1}` is `1 / 6`. -/
lemma volume_stdCorner1 :
    volume ({p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}) =
      ENNReal.ofReal (1 / 6) := by
  let S : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}
  have hS_open : IsOpen S := by
    have heq : S = {p : ℝ × ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2.1} ∩ ({p | 0 < p.2.2} ∩ {p | p.1 + p.2.1 + p.2.2 < 1})) := by
      ext p; simp [S]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
          (isOpen_lt (by fun_prop) continuous_const)))
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hvol : volume S = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z) := by
    rw [← lintegral_indicator_one hS_meas]
    change ∫⁻ p : ℝ × (ℝ × ℝ), S.indicator (fun _ => 1) p ∂(volume.prod (volume.prod volume)) = _
    rw [lintegral_prod _ (measurable_const.indicator hS_meas).aemeasurable]
    congr 1; ext x
    have hm : Measurable (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, p)) :=
      (measurable_const.indicator hS_meas).comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, p)) hm.aemeasurable
  rw [hvol]
  have hz : ∀ x y : ℝ,
      (∫⁻ z : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) =
      if 0 < x ∧ 0 < y ∧ x + y < 1 then ENNReal.ofReal (1 - x - y) else 0 := by
    intro x y
    split_ifs with hxy
    · have heq : (fun z : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) =
          (Set.Ioo (0 : ℝ) (1 - x - y)).indicator (fun _ => 1) := by
        ext z
        by_cases hz : z ∈ Set.Ioo (0 : ℝ) (1 - x - y)
        · have hmem : (x, y, z) ∈ S := ⟨hxy.1, hxy.2.1, hz.1, by linarith [hz.2]⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
        · have hnmem : (x, y, z) ∉ S := fun hm => hz ⟨hm.2.2.1, by linarith [hm.2.2.2]⟩
          simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hz]
      rw [heq]
      change ∫⁻ z : ℝ, (Set.Ioo (0 : ℝ) (1 - x - y)).indicator 1 z = _
      rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    · have heq : (fun z : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) = 0 := by
        ext z
        have hnmem : (x, y, z) ∉ S := fun hm => hxy ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hm.2.2.2]⟩
        simp [Set.indicator_of_notMem hnmem]
      rw [heq]; exact lintegral_zero
  simp_rw [hz]
  have hy : ∀ x : ℝ,
      (∫⁻ y : ℝ, if 0 < x ∧ 0 < y ∧ x + y < 1 then ENNReal.ofReal (1 - x - y) else 0) =
      if 0 < x ∧ x < 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0 := by
    intro x
    split_ifs with hx
    · have heq : (fun y : ℝ => if 0 < x ∧ 0 < y ∧ x + y < 1 then ENNReal.ofReal (1 - x - y) else 0) =
          (Set.Ioo (0 : ℝ) (1 - x)).indicator (fun y => ENNReal.ofReal (1 - x - y)) := by
        ext y
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
        · simp [Set.indicator_of_mem hy, hx.1, hy.1, show x + y < 1 by linarith [hy.2]]
        · have hnot : ¬ (0 < x ∧ 0 < y ∧ x + y < 1) := fun h => hy ⟨h.2.1, by linarith⟩
          simp [Set.indicator_of_notMem hy, hnot]
      rw [heq, lintegral_indicator measurableSet_Ioo]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - x),
            HasDerivAt (fun y => -((1 - x - y) ^ 2 / 2)) (1 - x - t) t := by
          intro t _
          have h1 : HasDerivAt (fun y : ℝ => 1 - x - y) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 - x)
          have h2 := ((h1.pow 2).div_const 2).neg
          refine h2.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        ring
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy; show (0 : ℝ) ≤ 1 - x - y; linarith [hy.2]
    · have heq : (fun y : ℝ => if 0 < x ∧ 0 < y ∧ x + y < 1 then ENNReal.ofReal (1 - x - y) else 0) = 0 := by
        ext y
        have hnot : ¬ (0 < x ∧ 0 < y ∧ x + y < 1) := fun h => hx ⟨h.1, by linarith⟩
        simp [hnot]
      rw [heq]; exact lintegral_zero
  simp_rw [hy]
  have heq : (fun x : ℝ => if 0 < x ∧ x < 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((1 - x) ^ 2 / 2)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp [hx.1, hx.2]
    · have hnot : ¬ (0 < x ∧ x < 1) := fun h => hx h
      simp [hnot]
  rw [heq, lintegral_indicator measurableSet_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => -((1 - x) ^ 3 / 6)) ((1 - t) ^ 2 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := ((h1.pow 3).div_const 6).neg
      refine h2.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _; positivity

/-- Volume of `CO` is at most `20 / 3` (actually exact equality `20 / 3`). -/
lemma volume_CO_le : volume CO ≤ ENNReal.ofReal (20 / 3) := by
  let toProd : E → ℝ × ℝ × ℝ := fun x => (x 0, x 1, x 2)
  have hmp_toFin : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hmp_finToProd : MeasurePreserving (fun f : Fin 3 → ℝ => (f 0, f 1, f 2)) volume volume := by
    have mp1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have mp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have mp3 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have mp23 : MeasurePreserving (fun g : Fin 2 → ℝ => (g 0, g 1)) volume (volume.prod volume) := by
      have := (MeasurePreserving.id (volume : Measure ℝ)).prod mp3
      have hcomp := this.comp mp2
      exact hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
    have hcomp := ((MeasurePreserving.id (volume : Measure ℝ)).prod mp23).comp mp1
    exact hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
  have hmp : MeasurePreserving toProd volume volume := hmp_finToProd.comp hmp_toFin
  have hbij : Function.Bijective toProd := by
    constructor
    · intro x y h
      ext i
      have h0 : x 0 = y 0 := congr_arg Prod.fst h
      have h1 : x 1 = y 1 := congr_arg (Prod.fst ∘ Prod.snd) h
      have h2 : x 2 = y 2 := congr_arg (Prod.snd ∘ Prod.snd) h
      fin_cases i <;> assumption
    · intro ⟨a, b, c⟩
      exact ⟨!₂[a, b, c], by simp [toProd]⟩
  let C : Set (ℝ × ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let corner : Bool × Bool × Bool → Set (ℝ × ℝ × ℝ) := fun b =>
    {p | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧
      sgn b.1 * p.1 + sgn b.2.1 * p.2.1 + sgn b.2.2 * p.2.2 > 2}
  let Sstd : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}
  have hsgn_sq : ∀ b : Bool, sgn b * sgn b = 1 := by intro b; cases b <;> simp [sgn]
  have hsgn_pm : ∀ b : Bool, sgn b = 1 ∨ sgn b = -1 := by intro b; cases b <;> simp [sgn]
  have hopen_corner : ∀ b : Bool × Bool × Bool, IsOpen (corner b) := by
    intro b
    have heq : corner b =
        {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩
          ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩
            {p | 2 < sgn b.1 * p.1 + sgn b.2.1 * p.2.1 + sgn b.2.2 * p.2.2}))))) := by
      ext p; simp [corner]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                (isOpen_lt continuous_const (by fun_prop)))))))
  have hmeas_corner : ∀ b : Bool × Bool × Bool, MeasurableSet (corner b) :=
    fun b => (hopen_corner b).measurableSet
  have hmp_1d : ∀ b : Bool, MeasurePreserving (fun t : ℝ => sgn b * (1 - t)) volume volume := by
    intro b
    have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
    have hadd : MeasurePreserving (fun t : ℝ => 1 + t) volume volume := measurePreserving_add_left volume 1
    have h1sub : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
      (hadd.comp hneg).congr (by fun_prop) (Filter.Eventually.of_forall fun t => by simp [sub_eq_add_neg])
    cases b
    · refine (hneg.comp h1sub).congr (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
      simp [sgn, Function.comp_apply]
    · refine h1sub.congr (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
      simp [sgn]
  have hvol_corner : ∀ b : Bool × Bool × Bool, volume (corner b) = ENNReal.ofReal (1 / 6) := by
    intro b
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (sgn b.1 * (1 - p.1), sgn b.2.1 * (1 - p.2.1), sgn b.2.2 * (1 - p.2.2))
    have hmpφ : MeasurePreserving φ volume volume :=
      (hmp_1d b.1).prod ((hmp_1d b.2.1).prod (hmp_1d b.2.2))
    have hpre : φ ⁻¹' (corner b) = Sstd := by
      ext ⟨u, v, w⟩
      simp only [Set.mem_preimage, φ, corner, Sstd, Set.mem_ofPred_eq]
      have hb1 := hsgn_pm b.1
      have hb2 := hsgn_pm b.2.1
      have hb3 := hsgn_pm b.2.2
      have hsq : sgn b.1 * (sgn b.1 * (1 - u)) + sgn b.2.1 * (sgn b.2.1 * (1 - v)) +
          sgn b.2.2 * (sgn b.2.2 * (1 - w)) = 3 - u - v - w := by
        calc _ = (sgn b.1 * sgn b.1) * (1 - u) + (sgn b.2.1 * sgn b.2.1) * (1 - v) +
              (sgn b.2.2 * sgn b.2.2) * (1 - w) := by ring
          _ = 3 - u - v - w := by rw [hsgn_sq, hsgn_sq, hsgn_sq]; ring
      rw [hsq]
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3 <;>
        simp only [h1, h2, h3, one_mul, neg_mul] <;>
        constructor
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _, _, _, h⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨_, _, _, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rw [← hmpφ.measure_preimage (hmeas_corner b).nullMeasurableSet, hpre, volume_stdCorner1]
  have hdisj_corners : Set.PairwiseDisjoint ((Finset.univ : Finset (Bool × Bool × Bool)) : Set (Bool × Bool × Bool)) corner := by
    intro b1 _ b2 _ hne
    change Disjoint (corner b1) (corner b2)
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 := hp1.2.2.2.2.2.2
    have h2 := hp2.2.2.2.2.2.2
    have hb : ∀ (b : Bool) (t : ℝ), -1 < t → t < 1 → sgn b * t < 1 := by
      intro b t ht1 ht2; cases b <;> simp [sgn] <;> linarith
    rcases b1 with ⟨a1, a2, a3⟩
    rcases b2 with ⟨c1, c2, c3⟩
    have hdiff : a1 ≠ c1 ∨ a2 ≠ c2 ∨ a3 ≠ c3 := by
      by_contra h; push Not at h; exact hne (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    rcases hdiff with h | h | h
    · have hsum0 : sgn a1 + sgn c1 = 0 := by cases a1 <;> cases c1 <;> simp_all [sgn]
      have hc : sgn a1 * p.1 + sgn c1 * p.1 = 0 := by calc _ = (sgn a1 + sgn c1) * p.1 := by ring
        _ = 0 := by rw [hsum0, zero_mul]
      linarith [hb a2 p.2.1 hp1.2.2.1 hp1.2.2.2.1, hb c2 p.2.1 hp1.2.2.1 hp1.2.2.2.1,
                hb a3 p.2.2 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1, hb c3 p.2.2 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1]
    · have hsum0 : sgn a2 + sgn c2 = 0 := by cases a2 <;> cases c2 <;> simp_all [sgn]
      have hc : sgn a2 * p.2.1 + sgn c2 * p.2.1 = 0 := by calc _ = (sgn a2 + sgn c2) * p.2.1 := by ring
        _ = 0 := by rw [hsum0, zero_mul]
      linarith [hb a1 p.1 hp1.1 hp1.2.1, hb c1 p.1 hp1.1 hp1.2.1,
                hb a3 p.2.2 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1, hb c3 p.2.2 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1]
    · have hsum0 : sgn a3 + sgn c3 = 0 := by cases a3 <;> cases c3 <;> simp_all [sgn]
      have hc : sgn a3 * p.2.2 + sgn c3 * p.2.2 = 0 := by calc _ = (sgn a3 + sgn c3) * p.2.2 := by ring
        _ = 0 := by rw [hsum0, zero_mul]
      linarith [hb a1 p.1 hp1.1 hp1.2.1, hb c1 p.1 hp1.1 hp1.2.1,
                hb a2 p.2.1 hp1.2.2.1 hp1.2.2.2.1, hb c2 p.2.1 hp1.2.2.1 hp1.2.2.2.1]
  let U : Set (ℝ × ℝ × ℝ) := ⋃ b ∈ (Finset.univ : Finset (Bool × Bool × Bool)), corner b
  have hmeas_U : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun b _ => hmeas_corner b
  have hvol_U : volume U = ENNReal.ofReal (4 / 3) := by
    rw [measure_biUnion_finset hdisj_corners (fun b _ => hmeas_corner b)]
    simp_rw [hvol_corner]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (Bool × Bool × Bool) = 8 := by decide
    rw [hcard, nsmul_eq_mul]
    rw [show ((8 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hvol_C : volume C = ENNReal.ofReal 8 := by
    simp only [C, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hsub_C : (toProd '' CO) ∪ U ⊆ C := by
    rintro ⟨a, b, c⟩ h
    rcases h with ⟨x, hx, heq⟩ | hU
    · have ha : |x 0| ≤ 1 := mem_CO_coord_abs_le_one hx 0
      have hb : |x 1| ≤ 1 := mem_CO_coord_abs_le_one hx 1
      have hc : |x 2| ≤ 1 := mem_CO_coord_abs_le_one hx 2
      have h0' : x 0 = a := congr_arg Prod.fst heq
      have h1' : x 1 = b := congr_arg (Prod.fst ∘ Prod.snd) heq
      have h2' : x 2 = c := congr_arg (Prod.snd ∘ Prod.snd) heq
      rw [h0'] at ha; rw [h1'] at hb; rw [h2'] at hc
      exact ⟨abs_le.mp ha, abs_le.mp hb, abs_le.mp hc⟩
    · simp only [U, Set.mem_iUnion] at hU
      rcases hU with ⟨b', _, hb'⟩
      exact ⟨⟨hb'.1.le, hb'.2.1.le⟩, ⟨hb'.2.2.1.le, hb'.2.2.2.1.le⟩, ⟨hb'.2.2.2.2.1.le, hb'.2.2.2.2.2.1.le⟩⟩
  have hdisj_CO_U : Disjoint (toProd '' CO) U := by
    rw [Set.disjoint_left]
    rintro ⟨a, b, c⟩ ⟨x, hx, heq⟩ hU
    have h0' : x 0 = a := congr_arg Prod.fst heq
    have h1' : x 1 = b := congr_arg (Prod.fst ∘ Prod.snd) heq
    have h2' : x 2 = c := congr_arg (Prod.snd ∘ Prod.snd) heq
    have hl1 : |a| + |b| + |c| ≤ 2 := by
      have := mem_CO_l1_le_two hx
      rwa [h0', h1', h2'] at this
    simp only [U, Set.mem_iUnion] at hU
    rcases hU with ⟨b', _, hb'⟩
    have hle : ∀ (q : Bool) (t : ℝ), sgn q * t ≤ |t| := by
      intro q t; cases q <;> simp [sgn]
      · exact neg_le_abs t
      · exact le_abs_self t
    linarith [hb'.2.2.2.2.2.2, hle b'.1 a, hle b'.2.1 b, hle b'.2.2 c]
  have hvol_CO_eq : volume CO = volume (toProd '' CO) := by
    have hpre : toProd ⁻¹' (toProd '' CO) = CO := Set.preimage_image_eq CO hbij.1
    have hmeas_img : MeasurableSet (toProd '' CO) := by
      have hCO_eq : CO = HPoly := Set.Subset.antisymm CO_subset_HPoly HPoly_subset_CO
      have hCO_closed : IsClosed CO := by
        rw [hCO_eq]
        have p0 : Continuous (fun x : E => |x 0|) := (PiLp.continuous_apply 2 _ 0).abs
        have p1 : Continuous (fun x : E => |x 1|) := (PiLp.continuous_apply 2 _ 1).abs
        have p2 : Continuous (fun x : E => |x 2|) := (PiLp.continuous_apply 2 _ 2).abs
        have ps : Continuous (fun x : E => |x 0| + |x 1| + |x 2|) := (p0.add p1).add p2
        have : HPoly = {x : E | |x 0| ≤ 1} ∩ ({x | |x 1| ≤ 1} ∩ ({x | |x 2| ≤ 1} ∩ {x | |x 0| + |x 1| + |x 2| ≤ 2})) := by
          ext x; simp [HPoly]
        rw [this]
        exact (isClosed_le p0 continuous_const).inter
          ((isClosed_le p1 continuous_const).inter
            ((isClosed_le p2 continuous_const).inter (isClosed_le ps continuous_const)))
      let hHomeo : Homeomorph E (ℝ × ℝ × ℝ) :=
        { toFun := toProd
          invFun := fun p => !₂[p.1, p.2.1, p.2.2]
          left_inv := fun x => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨a, b, c⟩ => rfl
          continuous_toFun := by
            have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
            have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
            have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
            exact p0.prodMk (p1.prodMk p2)
          continuous_invFun := by
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
            refine continuous_pi fun i => ?_
            fin_cases i
            · exact continuous_fst
            · exact continuous_fst.comp continuous_snd
            · exact continuous_snd.comp continuous_snd }
      change MeasurableSet (hHomeo '' CO); exact (hHomeo.isClosed_image.mpr hCO_closed).measurableSet
    rw [← hmp.measure_preimage hmeas_img.nullMeasurableSet, hpre]
  have hsum_le : volume (toProd '' CO) + volume U ≤ volume C := by
    rw [← measure_union hdisj_CO_U hmeas_U]
    exact measure_mono hsub_C
  rw [← hvol_CO_eq, hvol_U, hvol_C] at hsum_le
  have h8 : ENNReal.ofReal 8 = ENNReal.ofReal (20 / 3) + ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [h8] at hsum_le
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le

end Cuboctahedron
