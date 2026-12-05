# Thomsen's theorem

Take a triangle ABC (A, B, C not collinear) in a real affine plane, and a point P₁ on the edge BC. Draw the parallel to AC through P₁ meeting AB in P₂, the parallel to BC through P₂ meeting AC in P₃, the parallel to AB through P₃ meeting BC in P₄, the parallel to AC through P₄ meeting AB in P₅, the parallel to BC through P₅ meeting AC in P₆, and the parallel to AB through P₆ meeting BC in P₇. Then P₇ = P₁, so the path P₁P₂P₃P₄P₅P₆P₁ is closed.

**Source:** Wikipedia, "Thomsen's theorem"; *Schülerduden – Mathematik II* (2004), pp. 358–359.
**Status:** verified, Tier 3; proof in TuriMath/thomsen-theorem#3.

## What is checked

`Theorems/ThomsenTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Work in the frame b = B − A, c = C − A, which is linearly independent. Each of the six parallel-line steps gives two coefficient equations by linear independence. With P₁ = A + (1 − u)b + uc, the points come out as P₂ = A + (1 − u)b, P₃ = A + (1 − u)c, P₄ = A + ub + (1 − u)c, P₅ = A + ub, P₆ = A + uc and P₇ = P₁. The proof is direct, in a general real affine plane.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
