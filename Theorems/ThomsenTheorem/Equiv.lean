import Mathlib
import Theorems.ThomsenTheorem.A
import Theorems.ThomsenTheorem.B

/-!
# Thomsen's theorem: statements A and B are equivalent (Euler)

Both directions use the other statement as a hypothesis and translate hypotheses and conclusion.
* A → B: instantiate A at `V = P = ℝ × ℝ`, translating `OnLine`/`ParallelStep`/segment/non-collinear.
* B → A: choose a linear injection `g : V → ℝ × ℝ` sending `B - A ↦ (1,0)`, `C - A ↦ (0,1)`,
  apply B to the images `g (Pᵢ - A)` of the points under the triangle `(0,0),(1,0),(0,1)`, and
  pull the conclusion back by injectivity.
-/

namespace TuriMath.ThomsenTheorem

open AffineSubspace

section Generic
variable {V P : Type} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

lemma mem_line_iff (X Y Q : P) : Q ∈ line[ℝ, X, Y] ↔ ∃ s : ℝ, Q -ᵥ X = s • (Y -ᵥ X) := by
  rw [← vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ X Y) Q,
    direction_affineSpan, mem_vectorSpan_pair_rev]
  exact exists_congr fun s => eq_comm

lemma mem_mk'_iff (X Y P' Q : P) :
    Q ∈ AffineSubspace.mk' P' (line[ℝ, X, Y]).direction ↔ ∃ t : ℝ, Q -ᵥ P' = t • (Y -ᵥ X) := by
  rw [AffineSubspace.mem_mk', direction_affineSpan, mem_vectorSpan_pair_rev]
  exact exists_congr fun s => eq_comm

lemma lin_indep_of_affine {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [affineIndependent_iff_of_fintype] at h
  have hw : ∑ i, (![-(s+t), s, t] : Fin 3 → ℝ) i = 0 := by simp [Fin.sum_univ_three]
  have := h ![-(s+t), s, t] hw (by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw A,
      Finset.weightedVSubOfPoint_apply]
    simpa [Fin.sum_univ_three] using hst)
  exact ⟨by simpa using this 1, by simpa using this 2⟩

lemma exists_coord (hV : Module.finrank ℝ V = 2) {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    ∃ g : V →ₗ[ℝ] ℝ × ℝ, Function.Injective g ∧ g u = (1, 0) ∧ g v = (0, 1) := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank h (by simp [hV])
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  refine ⟨(b.coord 0).prod (b.coord 1), ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : b.coord 0 x = 0 := congrArg Prod.fst hx
    have h1 : b.coord 1 x = 0 := congrArg Prod.snd hx
    rw [← b.sum_repr x, Fin.sum_univ_two]
    simp at h0 h1
    simp [h0, h1]
  · rw [← hb0]; ext <;> simp
  · rw [← hb1]; ext <;> simp

lemma line_to (g : V →ₗ[ℝ] ℝ × ℝ) {A X Y Q : P} {x y : ℝ × ℝ} (hx : g (X -ᵥ A) = x)
    (hy : g (Y -ᵥ A) = y) (h : Q ∈ line[ℝ, X, Y]) : B.OnLine x y (g (Q -ᵥ A)) := by
  obtain ⟨s, hs⟩ := (mem_line_iff X Y Q).1 h
  refine ⟨s, ?_⟩
  have : Q -ᵥ A = (X -ᵥ A) + s • ((Y -ᵥ A) - (X -ᵥ A)) := by
    rw [vsub_sub_vsub_cancel_right Y X A, ← hs]; rw [add_comm, vsub_add_vsub_cancel]
  rw [this, map_add, map_smul, map_sub, hx, hy]

lemma step_to (g : V →ₗ[ℝ] ℝ × ℝ) {A X Y P' Q : P} {x y : ℝ × ℝ} (hx : g (X -ᵥ A) = x)
    (hy : g (Y -ᵥ A) = y) (h : Q ∈ AffineSubspace.mk' P' (line[ℝ, X, Y]).direction) :
    B.ParallelStep x y (g (P' -ᵥ A)) (g (Q -ᵥ A)) := by
  obtain ⟨t, ht⟩ := (mem_mk'_iff X Y P' Q).1 h
  refine ⟨t, ?_⟩
  have : Q -ᵥ A = (P' -ᵥ A) + t • ((Y -ᵥ A) - (X -ᵥ A)) := by
    rw [vsub_sub_vsub_cancel_right Y X A, ← ht]; rw [add_comm, vsub_add_vsub_cancel]
  rw [this, map_add, map_smul, map_sub, hx, hy]

end Generic

section Plane
variable (X Y Q P' : ℝ × ℝ)

lemma onLine_iff : B.OnLine X Y Q ↔ Q ∈ line[ℝ, X, Y] := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [hs]; simp⟩
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [vsub_eq_sub, vsub_eq_sub] at hs; rw [← hs]; simp⟩

lemma step_iff : B.ParallelStep X Y P' Q ↔ Q ∈ AffineSubspace.mk' P' (line[ℝ, X, Y]).direction := by
  rw [mem_mk'_iff]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [hs]; simp⟩
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [vsub_eq_sub, vsub_eq_sub] at hs; rw [← hs]; simp⟩

lemma affineIndependent_of_nonCollinear {A B' C : ℝ × ℝ} (h : B.NonCollinear A B' C) :
    AffineIndependent ℝ ![A, B', C] := by
  by_contra hc
  rw [affineIndependent_iff_not_collinear_set, not_not, collinear_iff_of_mem
    (p₀ := A) (by simp)] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨r, hr⟩ := hv B' (by simp)
  obtain ⟨r', hr'⟩ := hv C (by simp)
  apply h
  have e1 : B'.1 - A.1 = r * v.1 := by rw [hr]; simp
  have e2 : B'.2 - A.2 = r * v.2 := by rw [hr]; simp
  have e3 : C.1 - A.1 = r' * v.1 := by rw [hr']; simp
  have e4 : C.2 - A.2 = r' * v.2 := by rw [hr']; simp
  rw [e1, e2, e3, e4]; ring

end Plane

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA Aa Bb Cc P₁ P₂ P₃ P₄ P₅ P₆ P₇ hnc hseg h2a h2b h3a h3b h4a h4b h5a h5b h6a h6b
      h7a h7b
    obtain ⟨u, hu0, hu1, hu⟩ := hseg
    refine hA (ℝ × ℝ) (ℝ × ℝ) (by simp) Aa Bb Cc P₁ P₂ P₃ P₄ P₅ P₆ P₇
      (affineIndependent_of_nonCollinear hnc) ⟨u, ⟨hu0, hu1⟩, ?_⟩
      ((onLine_iff _ _ _).1 h2a) ((step_iff _ _ _ _).1 h2b)
      ((onLine_iff _ _ _).1 h3a) ((step_iff _ _ _ _).1 h3b)
      ((onLine_iff _ _ _).1 h4a) ((step_iff _ _ _ _).1 h4b)
      ((onLine_iff _ _ _).1 h5a) ((step_iff _ _ _ _).1 h5b)
      ((onLine_iff _ _ _).1 h6a) ((step_iff _ _ _ _).1 h6b)
      ((onLine_iff _ _ _).1 h7a) ((step_iff _ _ _ _).1 h7b)
    rw [hu, AffineMap.lineMap_apply]; simp [add_comm]
  · intro hB V P _ _ _ hV Aa Bb Cc P₁ P₂ P₃ P₄ P₅ P₆ P₇ hind hseg h2a h2b h3a h3b h4a h4b h5a h5b
      h6a h6b h7a h7b
    obtain ⟨g, hginj, hgB, hgC⟩ := exists_coord hV (lin_indep_of_affine hind)
    have hA0 : g (Aa -ᵥ Aa) = (0, 0) := by simp; rfl
    obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hseg
    have key := hB (0, 0) (1, 0) (0, 1) (g (P₁ -ᵥ Aa)) (g (P₂ -ᵥ Aa)) (g (P₃ -ᵥ Aa))
      (g (P₄ -ᵥ Aa)) (g (P₅ -ᵥ Aa)) (g (P₆ -ᵥ Aa)) (g (P₇ -ᵥ Aa))
      (by simp [B.NonCollinear])
      ⟨u, hu0, hu1, ?_⟩
      (line_to g hA0 hgB h2a) (step_to g hA0 hgC h2b)
      (line_to g hA0 hgC h3a) (step_to g hgB hgC h3b)
      (line_to g hgB hgC h4a) (step_to g hA0 hgB h4b)
      (line_to g hA0 hgB h5a) (step_to g hA0 hgC h5b)
      (line_to g hA0 hgC h6a) (step_to g hgB hgC h6b)
      (line_to g hgB hgC h7a) (step_to g hA0 hgB h7b)
    · exact (vsub_left_cancel (hginj key))
    · rw [← hu, AffineMap.lineMap_apply, vadd_vsub_assoc, map_add, map_smul,
        ← vsub_sub_vsub_cancel_right Cc Bb Aa, map_sub, hgB, hgC]
      simp [add_comm]

end TuriMath.ThomsenTheorem
