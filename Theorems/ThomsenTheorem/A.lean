import Mathlib

/-!
# Thomsen's theorem — statement A (Noether)

Setting: a real affine plane (`V` a 2-dimensional real vector space, `P` an affine space over it).
Only parallels and intersections are used, so no metric is assumed.
-/

namespace TuriMath.ThomsenTheorem.A

/-- **Thomsen's theorem.** Mapping of the source quote to the Lean:

* "an arbitrary triangle ABC" — `A B C : P` with `AffineIndependent ℝ ![A, B, C]` (not collinear),
  in a real affine plane (`Module.finrank ℝ V = 2`).
* "a point P₁ on its edge BC" — `P₁ ∈ affineSegment ℝ B C` (Mathlib's closed segment in an affine space).
* "the parallel line to AC through P₁" — `AffineSubspace.mk' P₁ (line[ℝ, A, C]).direction`.
* "intersects AB in P₂" — `P₂ ∈ line[ℝ, A, B]` and `P₂` on that parallel.
* "the parallel line to BC through P₂ intersects AC in P₃" — `P₃ ∈ line[ℝ, A, C]`,
  `P₃ ∈ mk' P₂ (line[ℝ, B, C]).direction`.
* "the parallel line to AB through P₃ intersects BC in P₄" — `P₄ ∈ line[ℝ, B, C]`,
  `P₄ ∈ mk' P₃ (line[ℝ, A, B]).direction`.
* "the parallel line to AC through P₄ intersects AB in P₅" — `P₅ ∈ line[ℝ, A, B]`,
  `P₅ ∈ mk' P₄ (line[ℝ, A, C]).direction`.
* "the parallel line to BC through P₅ intersects AC in P₆" — `P₆ ∈ line[ℝ, A, C]`,
  `P₆ ∈ mk' P₅ (line[ℝ, B, C]).direction`.
* "the parallel line to AB through P₆ intersects BC in P₇" — `P₇ ∈ line[ℝ, B, C]`,
  `P₇ ∈ mk' P₆ (line[ℝ, A, B]).direction`.
* "P₇ is identical to P₁" — conclusion `P₇ = P₁`.

Choices:
* Each Pᵢ is given by the two lines it lies on. In a plane a line parallel to one side of a
  non-degenerate triangle meets each other side line in exactly one point, so these hypotheses
  determine P₂, …, P₇ uniquely; this is the construction, not a weakening.
* "AB", "BC", "AC" in "intersects AB" are read as the side *lines* (`line[ℝ, _, _]`). The
  intersection points automatically lie on the closed edges, so reading them as segments would
  give an equivalent statement.
* "The closed path P₁…P₆P₁" is a restatement of `P₇ = P₁` and adds nothing to formalize. -/
def Statement : Prop :=
  ∀ (V P : Type) [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
    Module.finrank ℝ V = 2 →
    ∀ (A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ : P),
      AffineIndependent ℝ ![A, B, C] →
      P₁ ∈ affineSegment ℝ B C →
      P₂ ∈ line[ℝ, A, B] → P₂ ∈ AffineSubspace.mk' P₁ (line[ℝ, A, C]).direction →
      P₃ ∈ line[ℝ, A, C] → P₃ ∈ AffineSubspace.mk' P₂ (line[ℝ, B, C]).direction →
      P₄ ∈ line[ℝ, B, C] → P₄ ∈ AffineSubspace.mk' P₃ (line[ℝ, A, B]).direction →
      P₅ ∈ line[ℝ, A, B] → P₅ ∈ AffineSubspace.mk' P₄ (line[ℝ, A, C]).direction →
      P₆ ∈ line[ℝ, A, C] → P₆ ∈ AffineSubspace.mk' P₅ (line[ℝ, B, C]).direction →
      P₇ ∈ line[ℝ, B, C] → P₇ ∈ AffineSubspace.mk' P₆ (line[ℝ, A, B]).direction →
      P₇ = P₁

/-! ## Sanity section

All hypotheses hold at once. In `ℝ²` (as `Fin 2 → ℝ`) take `A = 0`, `B = e₀`, `C = e₁`.
Starting from `P₁ = B`, the construction runs through the vertices:
`P₂ = B, P₃ = C, P₄ = C, P₅ = A, P₆ = A, P₇ = B`. -/

section Sanity

open AffineSubspace

/-- All hypotheses of `Statement` hold together: `V = P = ℝ²`, `A = 0`, `B = e₀`, `C = e₁`,
and the vertex path `P₁ = B, P₂ = B, P₃ = C, P₄ = C, P₅ = A, P₆ = A, P₇ = B`. -/
example :
    let A : Fin 2 → ℝ := 0
    let B : Fin 2 → ℝ := Pi.single 0 1
    let C : Fin 2 → ℝ := Pi.single 1 1
    Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      AffineIndependent ℝ ![A, B, C] ∧
      B ∈ affineSegment ℝ B C ∧
      B ∈ line[ℝ, A, B] ∧ B ∈ mk' B (line[ℝ, A, C]).direction ∧
      C ∈ line[ℝ, A, C] ∧ C ∈ mk' B (line[ℝ, B, C]).direction ∧
      C ∈ line[ℝ, B, C] ∧ C ∈ mk' C (line[ℝ, A, B]).direction ∧
      A ∈ line[ℝ, A, B] ∧ A ∈ mk' C (line[ℝ, A, C]).direction ∧
      A ∈ line[ℝ, A, C] ∧ A ∈ mk' A (line[ℝ, B, C]).direction ∧
      B ∈ line[ℝ, B, C] ∧ B ∈ mk' A (line[ℝ, A, B]).direction := by
  intro A B C
  refine ⟨Module.finrank_fin_fun ℝ, ?_, left_mem_affineSegment ℝ B C,
    right_mem_affineSpan_pair ℝ A B, self_mem_mk' _ _,
    right_mem_affineSpan_pair ℝ A C, ?_, right_mem_affineSpan_pair ℝ B C, self_mem_mk' _ _,
    left_mem_affineSpan_pair ℝ A B, ?_, left_mem_affineSpan_pair ℝ A C, self_mem_mk' _ _,
    left_mem_affineSpan_pair ℝ B C, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
    have h1 := congrFun hs 0
    have h2 := congrFun hs 1
    simp [A, B, C, Fin.sum_univ_three] at hw h1 h2
    intro i
    fin_cases i <;> simp <;> linarith
  · rw [mem_mk']
    exact vsub_mem_direction (right_mem_affineSpan_pair ℝ B C) (left_mem_affineSpan_pair ℝ B C)
  · rw [mem_mk']
    exact vsub_mem_direction (left_mem_affineSpan_pair ℝ A C) (right_mem_affineSpan_pair ℝ A C)
  · rw [mem_mk']
    exact vsub_mem_direction (right_mem_affineSpan_pair ℝ A B) (left_mem_affineSpan_pair ℝ A B)

end Sanity

end TuriMath.ThomsenTheorem.A
