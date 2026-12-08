# mt-garch-lean

Lean 4 / mathlib formalization of a Gaussian identity.

## What is proved

For every real `a`, with `φ` the standard normal density and `Φ` its cdf:

```lean
theorem integral_Ioi_sq_mul_phi (a : ℝ) :
    ∫ x in Set.Ioi a, x ^ 2 * phi x = a * phi a + (1 - Phi a)
```

Here `phi = ProbabilityTheory.gaussianPDFReal 0 1` and `Phi a = ∫ t in Set.Iic a, phi t`.
The proof is in `MtGarchLean.lean`, with no `sorry` and no new axioms.

This is the identity behind the latent likelihood in my `mtgarch` package.

## Maths plan

1. `φ' x = -x * φ x`.
2. Integrate by parts on `Ioi a`, with `u = x` and `dv = x φ x dx`. Then
   `∫ x² φ = [-x φ]_a^∞ + ∫ φ = a φ(a) + (1 - Φ a)`.
3. Needed facts: `φ`, `x φ` and `x² φ` are integrable on `Ioi a`; `x φ x → 0` as
   `x → ∞`; `∫ φ = 1` over ℝ, so `∫ over Ioi a = 1 - Φ a`.

## How to check

```
lake exe cache get
lake build
```

`#print axioms MtGarchLean.integral_Ioi_sq_mul_phi` shows only `propext`, `Classical.choice`
and `Quot.sound`.
