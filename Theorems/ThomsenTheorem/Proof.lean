import Mathlib
import Theorems.ThomsenTheorem.A
import Theorems.ThomsenTheorem.Equiv

/-!
# Thomsen's theorem: proof of statement A (Euler)

Write `b = B - A`, `c = C - A` (linearly independent) and `qᵢ = Pᵢ - A`. Each step of the
construction is an equation in `b, c`; linear independence gives the coefficients, and one finds
`q₁ = (1-u) b + u c`, `q₂ = (1-u) b`, `q₃ = (1-u) c`, `q₄ = u b + (1-u) c`, `q₅ = u b`,
`q₆ = u c`, `q₇ = (1-u) b + u c`.
-/

namespace TuriMath.ThomsenTheorem

open AffineSubspace

section
variable {V P : Type} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

lemma line_vec {A X Y Q : P} (h : Q ∈ line[ℝ, X, Y]) :
    ∃ s : ℝ, (Q -ᵥ A) - (X -ᵥ A) = s • ((Y -ᵥ A) - (X -ᵥ A)) := by
  obtain ⟨s, hs⟩ := (mem_line_iff X Y Q).1 h
  exact ⟨s, by rwa [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right]⟩

lemma step_vec {A X Y P' Q : P} (h : Q ∈ AffineSubspace.mk' P' (line[ℝ, X, Y]).direction) :
    ∃ t : ℝ, (Q -ᵥ A) - (P' -ᵥ A) = t • ((Y -ᵥ A) - (X -ᵥ A)) := by
  obtain ⟨s, hs⟩ := (mem_mk'_iff X Y P' Q).1 h
  exact ⟨s, by rwa [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right]⟩

end

lemma lc {V : Type} [AddCommGroup V] {u v w : V} (h : u = v) (hw : w = u - v) : w = 0 := by
  rw [hw, h, sub_self]

/-- **Thomsen's theorem.** -/
theorem main : A.Statement := by
  intro V P _ _ _ hV A B C P₁ P₂ P₃ P₄ P₅ P₆ P₇ hind hseg h2a h2b h3a h3b h4a h4b h5a h5b
    h6a h6b h7a h7b
  suffices hgoal : P₇ -ᵥ A = P₁ -ᵥ A from vsub_left_cancel hgoal
  have hli := lin_indep_of_affine hind
  rw [LinearIndependent.pair_iff] at hli
  set b := B -ᵥ A with hb
  set c := C -ᵥ A with hc
  have key : ∀ α β : ℝ, α • b + β • c = 0 → α = 0 ∧ β = 0 := hli
  obtain ⟨u, -, hu⟩ := hseg
  have q1 : P₁ -ᵥ A = b + u • (c - b) := by
    rw [← hu, AffineMap.lineMap_apply, vadd_vsub_assoc, hb, hc, vsub_sub_vsub_cancel_right]
    rw [add_comm]
  obtain ⟨s2, e2a⟩ := line_vec (A := A) h2a
  obtain ⟨t2, e2b⟩ := step_vec (A := A) h2b
  obtain ⟨s3, e3a⟩ := line_vec (A := A) h3a
  obtain ⟨t3, e3b⟩ := step_vec (A := A) h3b
  obtain ⟨s4, e4a⟩ := line_vec (A := A) h4a
  obtain ⟨t4, e4b⟩ := step_vec (A := A) h4b
  obtain ⟨s5, e5a⟩ := line_vec (A := A) h5a
  obtain ⟨t5, e5b⟩ := step_vec (A := A) h5b
  obtain ⟨s6, e6a⟩ := line_vec (A := A) h6a
  obtain ⟨t6, e6b⟩ := step_vec (A := A) h6b
  obtain ⟨s7, e7a⟩ := line_vec (A := A) h7a
  obtain ⟨t7, e7b⟩ := step_vec (A := A) h7b
  simp only [vsub_self, sub_zero] at e2a e2b e3a e3b e4a e4b e5a e5b e6a e6b e7a e7b
  rw [← hb, ← hc] at *
  generalize P₁ -ᵥ A = x1 at *
  generalize P₂ -ᵥ A = x2 at *
  generalize P₃ -ᵥ A = x3 at *
  generalize P₄ -ᵥ A = x4 at *
  generalize P₅ -ᵥ A = x5 at *
  generalize P₆ -ᵥ A = x6 at *
  generalize P₇ -ᵥ A = x7 at *
  have hx4 := sub_eq_iff_eq_add'.1 e4a
  have hx7 := sub_eq_iff_eq_add'.1 e7a
  subst q1 e2a e3a e5a e6a hx4 hx7
  obtain ⟨k1, k2⟩ := key (s2 - 1 + u) (-u - t2) (lc e2b (by module))
  obtain ⟨k3, k4⟩ := key (t3 - s2) (s3 - t3) (lc e3b (by module))
  obtain ⟨k5, k6⟩ := key (1 - s4 - t4) (s4 - s3) (lc e4b (by module))
  obtain ⟨k7, k8⟩ := key (s5 - 1 + s4) (-s4 - t5) (lc e5b (by module))
  obtain ⟨k9, k10⟩ := key (t6 - s5) (s6 - t6) (lc e6b (by module))
  obtain ⟨k11, k12⟩ := key (1 - s7 - t7) (s7 - s6) (lc e7b (by module))
  have : s7 = u := by linarith
  rw [this]
