import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The tiling predicate adapts Erdos634.Triangle.IsCongruentTriangleTileable
from Formal Conjectures (commit 9bc65daced6ad17f08f3fada894af359ce75c38b),
via the frozen nineteen-tile and side-120 targets.
-/

private abbrev E634Triangle := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

private def E634SideLengths (triangle : E634Triangle) : Multiset ℝ :=
  {dist (triangle.points 0) (triangle.points 1),
   dist (triangle.points 1) (triangle.points 2),
   dist (triangle.points 2) (triangle.points 0)}

private def E634EquilateralTileable (n : ℕ) : Prop :=
  ∃ (side : ℝ) (outer : E634Triangle) (tiles : Finset E634Triangle),
    0 < side ∧
    E634SideLengths outer = ({side, side, side} : Multiset ℝ) ∧
    tiles.card = n ∧
    (∀ tile ∈ tiles, E634SideLengths tile = ({5, 8, 7} : Multiset ℝ)) ∧
    (∀ first ∈ tiles, ∀ second ∈ tiles,
      first ≠ second → first.interior ∩ second.interior = ∅) ∧
    (⋃ tile ∈ tiles, tile.closedInterior) = outer.closedInterior

/-- Yan X Zhang's minimum conjecture in the example after Theorem 5, arXiv:2512.22696v4, p. 7. -/
def wishpool_target_prop : Prop :=
  IsLeast {n : ℕ | E634EquilateralTileable n} 1440
