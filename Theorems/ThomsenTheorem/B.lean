import Mathlib

/-!
# Thomsen's theorem — statement B (Gauss, Formalizer B)

Elementary phrasing in coordinates: points are pairs `(x, y) : ℝ × ℝ`, lines are written
parametrically, and "parallel to XY" means "differs by a real multiple of `Y - X`".

Mapping from the source quote (issue TuriMath/thomsen-theorem#1) to the Lean below:

* "an arbitrary triangle ABC" ↦ `A B C : ℝ × ℝ` with `NonCollinear A B C`
  (the 2×2 determinant of `B - A`, `C - A` is nonzero).
* "a point P₁ on its edge BC" ↦ `P₁ = B + u • (C - B)` for some `0 ≤ u ≤ 1` (closed segment).
* "The parallel line to AC through P₁ intersects AB in P₂"
  ↦ `OnLine A B P₂ ∧ ParallelStep A C P₁ P₂`.
* "the parallel line to BC through P₂ intersects AC in P₃"
  ↦ `OnLine A C P₃ ∧ ParallelStep B C P₂ P₃`.
* "the parallel line to AB through P₃ intersects BC in P₄"
  ↦ `OnLine B C P₄ ∧ ParallelStep A B P₃ P₄`.
* "the parallel line to AC through P₄ intersects AB in P₅"
  ↦ `OnLine A B P₅ ∧ ParallelStep A C P₄ P₅`.
* "the parallel line to BC through P₅ intersects AC in P₆"
  ↦ `OnLine A C P₆ ∧ ParallelStep B C P₅ P₆`.
* "the parallel line to AB through P₆ intersects BC in P₇"
  ↦ `OnLine B C P₇ ∧ ParallelStep A B P₆ P₇`.
* "P₇ is identical to P₁" ↦ conclusion `P₇ = P₁`.

Each intersection is a single point (the parallel through `Pᵢ` is never parallel to the side it
meets, since the triangle is non-degenerate), so quantifying over all `P₂, …, P₇` satisfying the
conditions is the same as talking about "the" points of the construction.
-/

namespace TuriMath.ThomsenTheorem.B

/-- `A`, `B`, `C` are not collinear: `det (B - A, C - A) ≠ 0`. -/
def NonCollinear (A B C : ℝ × ℝ) : Prop :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0

/-- `P` lies on the (infinite) line through `X` and `Y`. -/
def OnLine (X Y P : ℝ × ℝ) : Prop :=
  ∃ s : ℝ, P = X + s • (Y - X)

/-- `Q` lies on the line through `P` parallel to `XY`. -/
def ParallelStep (X Y P Q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, Q = P + t • (Y - X)

/-- **Thomsen's theorem.** Starting from `P₁` on edge `BC` and drawing in turn parallels to
`AC, BC, AB, AC, BC, AB`, meeting `AB, AC, BC, AB, AC, BC`, the seventh point is `P₁` again. -/
def Statement : Prop :=
  ∀ A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ : ℝ × ℝ,
    NonCollinear A B C →
    (∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ P₁ = B + u • (C - B)) →
    OnLine A B P₂ → ParallelStep A C P₁ P₂ →
    OnLine A C P₃ → ParallelStep B C P₂ P₃ →
    OnLine B C P₄ → ParallelStep A B P₃ P₄ →
    OnLine A B P₅ → ParallelStep A C P₄ P₅ →
    OnLine A C P₆ → ParallelStep B C P₅ P₆ →
    OnLine B C P₇ → ParallelStep A B P₆ P₇ →
    P₇ = P₁

/-! ## Sanity section

Worked example 1: `A = (0,0)`, `B = (4,0)`, `C = (0,4)`, `P₁ = (3,1)` (that is `u = 1/4`).
The construction gives `P₂ = (3,0)`, `P₃ = (0,3)`, `P₄ = (1,3)`, `P₅ = (1,0)`, `P₆ = (0,1)`,
`P₇ = (3,1) = P₁`.

Worked example 2 (not a right triangle): `A = (0,0)`, `B = (6,0)`, `C = (3,6)`, `P₁ = (5,2)`
(`u = 1/3`). Then `P₂ = (4,0)`, `P₃ = (2,4)`, `P₄ = (4,4)`, `P₅ = (2,0)`, `P₆ = (1,2)`,
`P₇ = (5,2) = P₁`.
-/

section Sanity

/-- Example 1: every hypothesis holds at once, and the conclusion holds. -/
example :
    let A : ℝ × ℝ := (0, 0); let B : ℝ × ℝ := (4, 0); let C : ℝ × ℝ := (0, 4)
    let P₁ : ℝ × ℝ := (3, 1); let P₂ : ℝ × ℝ := (3, 0); let P₃ : ℝ × ℝ := (0, 3)
    let P₄ : ℝ × ℝ := (1, 3); let P₅ : ℝ × ℝ := (1, 0); let P₆ : ℝ × ℝ := (0, 1)
    let P₇ : ℝ × ℝ := (3, 1)
    NonCollinear A B C ∧
    (∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ P₁ = B + u • (C - B)) ∧
    OnLine A B P₂ ∧ ParallelStep A C P₁ P₂ ∧
    OnLine A C P₃ ∧ ParallelStep B C P₂ P₃ ∧
    OnLine B C P₄ ∧ ParallelStep A B P₃ P₄ ∧
    OnLine A B P₅ ∧ ParallelStep A C P₄ P₅ ∧
    OnLine A C P₆ ∧ ParallelStep B C P₅ P₆ ∧
    OnLine B C P₇ ∧ ParallelStep A B P₆ P₇ ∧
    P₇ = P₁ := by
  intro A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇
  refine ⟨by simp [NonCollinear, A, B, C], ⟨1/4, by norm_num, by norm_num, ?_⟩,
    ⟨3/4, ?_⟩, ⟨-1/4, ?_⟩, ⟨3/4, ?_⟩, ⟨3/4, ?_⟩, ⟨3/4, ?_⟩, ⟨1/4, ?_⟩,
    ⟨1/4, ?_⟩, ⟨-3/4, ?_⟩, ⟨1/4, ?_⟩, ⟨1/4, ?_⟩, ⟨1/4, ?_⟩, ⟨3/4, ?_⟩, rfl⟩ <;>
  simp only [A, B, C, P₁, P₂, P₃, P₄, P₅, P₆, P₇, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> norm_num

/-- Example 2 (scalene, non-right triangle): every hypothesis holds at once, and `P₇ = P₁`. -/
example :
    let A : ℝ × ℝ := (0, 0); let B : ℝ × ℝ := (6, 0); let C : ℝ × ℝ := (3, 6)
    let P₁ : ℝ × ℝ := (5, 2); let P₂ : ℝ × ℝ := (4, 0); let P₃ : ℝ × ℝ := (2, 4)
    let P₄ : ℝ × ℝ := (4, 4); let P₅ : ℝ × ℝ := (2, 0); let P₆ : ℝ × ℝ := (1, 2)
    let P₇ : ℝ × ℝ := (5, 2)
    NonCollinear A B C ∧
    (∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ P₁ = B + u • (C - B)) ∧
    OnLine A B P₂ ∧ ParallelStep A C P₁ P₂ ∧
    OnLine A C P₃ ∧ ParallelStep B C P₂ P₃ ∧
    OnLine B C P₄ ∧ ParallelStep A B P₃ P₄ ∧
    OnLine A B P₅ ∧ ParallelStep A C P₄ P₅ ∧
    OnLine A C P₆ ∧ ParallelStep B C P₅ P₆ ∧
    OnLine B C P₇ ∧ ParallelStep A B P₆ P₇ ∧
    P₇ = P₁ := by
  intro A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇
  refine ⟨by simp [NonCollinear, A, B, C], ⟨1/3, by norm_num, by norm_num, ?_⟩,
    ⟨2/3, ?_⟩, ⟨-1/3, ?_⟩, ⟨2/3, ?_⟩, ⟨2/3, ?_⟩, ⟨2/3, ?_⟩, ⟨1/3, ?_⟩,
    ⟨1/3, ?_⟩, ⟨-2/3, ?_⟩, ⟨1/3, ?_⟩, ⟨1/3, ?_⟩, ⟨1/3, ?_⟩, ⟨2/3, ?_⟩, rfl⟩ <;>
  simp only [A, B, C, P₁, P₂, P₃, P₄, P₅, P₆, P₇, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> norm_num

/-- The step conditions pin points down: in example 1, the only `P₂` on `AB` with `P₂ - P₁`
parallel to `AC` is `(3,0)`. (So the hypotheses really describe the construction.) -/
example (P₂ : ℝ × ℝ) (h₁ : OnLine (0, 0) (4, 0) P₂) (h₂ : ParallelStep (0, 0) (0, 4) (3, 1) P₂) :
    P₂ = (3, 0) := by
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  rw [hs, Prod.ext_iff] at ht
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at ht
  obtain ⟨hx, hy⟩ := ht
  rw [hs, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  constructor <;> nlinarith

/-- A wrong point is rejected: `(2,0)` is on `AB` but not on the parallel to `AC` through `(3,1)`. -/
example : ¬ ParallelStep (0, 0) (0, 4) (3, 1) ((2, 0) : ℝ × ℝ) := by
  rintro ⟨t, ht⟩
  simp only [Prod.ext_iff, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at ht
  norm_num at ht

/-- Degenerate "triangles" are excluded: `(0,0), (1,1), (2,2)` are collinear. -/
example : ¬ NonCollinear (0, 0) (1, 1) (2, 2) := by
  simp [NonCollinear]

end Sanity

end TuriMath.ThomsenTheorem.B
