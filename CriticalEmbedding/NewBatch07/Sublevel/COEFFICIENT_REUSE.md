# From a mixed radial coefficient to a Hessian reading

The manuscript uses the coefficient of `α^(n-2) * (α′)^2` in the actual
polynomial obtained by substituting `k₀ + α • (c₁ • u) + α′ • (c₂ • u′)`
in `p_z`. Its claimed value is

\[
  c_1^{n-2}c_2^2\,D^2p_z(u)[u',u']/2 .
\]

The identity belongs to the original Q02.04 construction. This note records
reusable declarations and the remaining proof obligations. The mixed
coefficient identity for the geometric `p_z` has not been formalized here.
The manuscript revision is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
lines 2856–2871. All Mathlib declarations below are from
`56a005855ea17e0b0958f73ec801ae140b0a1679`, with Lean 4.35.0.

## Extract the degree-`n` term without the translation

Assume `2 ≤ n`. Give the vertical variable `α′` index 0, the horizontal
variable `α` index 1, and a homogenizing variable `λ` index 2. Once the
actual homogeneous polynomial representing `p_z` is available, form
`Q(α′,α,λ) = p_z(λ • k₀ + α • (c₁ • u) + α′ • (c₂ • u′))`.
The following are the pinned Mathlib types, with the ambient variables
implicit as in the indicated namespaces. For substitution take commutative
semirings `R,S` with `[Algebra R S]`. The application uses `R = S = ℝ`.

```lean
MvPolynomial.IsHomogeneous.aeval
    (hφ : φ.IsHomogeneous m) (g : σ → MvPolynomial τ S)
    (hg : ∀ i, (g i).IsHomogeneous n) :
    (MvPolynomial.aeval g φ).IsHomogeneous (n * m)

MvPolynomial.IsHomogeneous.finSuccEquiv_coeff_isHomogeneous
    {φ : MvPolynomial (Fin (N + 1)) R} (hφ : φ.IsHomogeneous n)
    (i j : ℕ) (h : i + j = n) :
    ((MvPolynomial.finSuccEquiv R N φ).coeff i).IsHomogeneous j

MvPolynomial.finSuccEquiv_coeff_coeff (m : Fin N →₀ ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) (i : ℕ) :
    ((MvPolynomial.finSuccEquiv R N f).coeff i).coeff m = f.coeff (m.cons i)
```

Use linear coordinate forms as the substitutions in `IsHomogeneous.aeval`.
Taking the coefficient of `(α′)^2` leaves degree `n-2` in `α,λ`.
Taking the coefficient of `α^(n-2)` leaves a polynomial `r` in `λ` of
homogeneous degree zero. In this last step the applicable equivalences are

```lean
MvPolynomial.totalDegree_zero_iff_isHomogeneous :
    r.totalDegree = 0 ↔ r.IsHomogeneous 0

MvPolynomial.totalDegree_eq_zero_iff_eq_C :
    r.totalDegree = 0 ↔ r = MvPolynomial.C (r.coeff 0)
```

Thus the selected coefficient has the same value at `λ = 1` and `λ = 0`.
For the actual pullback the producer must still identify the two
specializations and show that specialization commutes with the coefficient
extractions. `Polynomial.coeff_map` gives `(b.map h).coeff i = h (b.coeff i)`
for a ring homomorphism `h`. This also fixes the coefficient ordering used by
the nested polynomial in C3. Sources are
`Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`,
`Mathlib/Algebra/MvPolynomial/Degrees.lean`,
`Mathlib/Algebra/MvPolynomial/Equiv.lean`, and
`Mathlib/Algebra/Polynomial/Eval/Coeff.lean`.

## Read the quadratic line coefficient

Let `q` be the unscaled two-variable homogeneous pullback and let `g` be
the univariate polynomial on `u + s • u′`. The following declarations
require `[CommSemiring R]`.

```lean
Polynomial.homogenize_eq_of_isHomogeneous
    {p : Polynomial R} {n : ℕ} {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n)
    (hpq : MvPolynomial.aeval ![Polynomial.X, 1] q = p) :
    p.homogenize n = q

Polynomial.coeff_homogenize
    (p : Polynomial R) (n : ℕ) (m : Fin 2 →₀ ℕ) :
    (p.homogenize n).coeff m = if m 0 + m 1 = n then p.coeff (m 0) else 0
```

With `m 0 = 2` and `m 1 = n-2`, the sum of the two exponents is `n`.
The unscaled mixed coefficient therefore equals `g.coeff 2` after the
dehomogenization identity `hpq` is proved. Scaling either variable can
then be handled in its corresponding univariate polynomial layer by

```lean
Polynomial.comp_C_mul_X_coeff {r : R} {n : ℕ} :
    (p.comp (Polynomial.C r * Polynomial.X)).coeff n = p.coeff n * r ^ n
```

The scaling theorem holds for `[Semiring R]` and allows zero scalars.
Its two applications account for the real factors `c₂^2` and `c₁^(n-2)`.
The source modules are `Mathlib/Algebra/Polynomial/Homogenize.lean` and
`Mathlib/Algebra/Polynomial/Eval/Degree.lean`.

For the second derivative, Mathlib supplies the formal coefficient and
analytic evaluation rules

```lean
Polynomial.coeff_iterate_derivative {k : ℕ} (p : Polynomial R) (m : ℕ) :
    (Polynomial.derivative^[k] p).coeff m =
      (m + k).descFactorial k • p.coeff (m + k)

Polynomial.coeff_zero_eq_eval_zero (p : Polynomial R) : p.coeff 0 = p.eval 0

Polynomial.deriv (p : Polynomial 𝕜) {x : 𝕜} :
    deriv (fun t => p.eval t) x = p.derivative.eval x
```

The first two rules apply to a semiring and the third to a nontrivially
normed field. At `k = 2, m = 0` over the reals these identify
`2 * g.coeff 2` with the second derivative at zero of the actual line
polynomial. In `CriticalEmbedding.NewBatch07.Sublevel` the published
`iteratedDeriv_affineLine_eq_diagonal` has the interface

```lean
(hf : AnalyticAt ℝ f x) (a : ℕ) (e : E) :
  iteratedDeriv a (fun t : ℝ => f (x + t • e)) 0 =
    iteratedFDeriv ℝ a f x (fun _ => e)
```

Here `E` is a real normed space and `f : E → ℝ`. The geometry producer
must identify `g.eval s` with the actual `p_z(u + s • u′)` and supply
analyticity at `u`, or use the published open-host `ContDiffOn ℝ 2`
variant. The formal derivative source is
`Mathlib/Algebra/Polynomial/Derivative.lean` and the analytic evaluation
source is `Mathlib/Analysis/Calculus/Deriv/Polynomial.lean`.

## Derive C3's two degree bounds from a total-degree bound

Suppose the actual two-variable polynomial is `F : MvPolynomial (Fin 2) ℝ`
and `F.totalDegree ≤ n`. Write `T = MvPolynomial.finSuccEquiv ℝ 1 F`.
The following three Mathlib declarations also hold over any commutative
semiring.

```lean
MvPolynomial.natDegree_finSuccEquiv (f : MvPolynomial (Fin (N + 1)) R) :
    (MvPolynomial.finSuccEquiv R N f).natDegree = f.degreeOf 0

MvPolynomial.degreeOf_le_totalDegree (f : MvPolynomial σ R) (i : σ) :
    f.degreeOf i ≤ f.totalDegree

MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le
    (f : MvPolynomial (Fin (N + 1)) R) (i : ℕ)
    (hi : (MvPolynomial.finSuccEquiv R N f).coeff i ≠ 0) :
    ((MvPolynomial.finSuccEquiv R N f).coeff i).totalDegree + i ≤ f.totalDegree
```

For the outer bound, the first two declarations give `T.natDegree ≤ n`.
For the inner bound, put `H = T.coeff j`. When `H ≠ 0` the third
declaration gives the stronger `H.totalDegree + j ≤ n`. When `H = 0`
its image is the zero polynomial, whose `natDegree` is zero, including
when `j > n`.

One explicit conversion to `Polynomial (Polynomial ℝ)` takes
`MvPolynomial.finSuccEquiv ℝ 0` on each `H`, then maps its coefficients
through `MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)`. These two maps compose
to a ring homomorphism `θ : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ`.
Put `B = T.map θ`. By `Polynomial.coeff_map`, `B.coeff j = θ H`.
By `Polynomial.natDegree_map_le`, followed by the first two declarations
above for `H`, one has `(θ H).natDegree ≤ H.totalDegree`. Applying
`natDegree_map_le` to `B` proves the outer degree bound as well. This
constructs both C3 degree hypotheses from the same `F`, provided its
evaluation equals the geometric affine pullback. The exact evaluation
rule to use at either extraction is

```lean
MvPolynomial.eval_eq_eval_mv_eval' (s : Fin N → R) (y : R)
    (f : MvPolynomial (Fin (N + 1)) R) :
    MvPolynomial.eval (Fin.cons y s) f =
      Polynomial.eval y
        (Polynomial.map (MvPolynomial.eval s) (MvPolynomial.finSuccEquiv R N f))
```

The C3 area theorem still needs a positive floor for the chosen coefficient.
Identifying the determinant polynomial, proving the geometric Hessian floor
on the relevant angular event, and converting the area estimate to the
paper's mixed-event probability remain with Q02.04.
