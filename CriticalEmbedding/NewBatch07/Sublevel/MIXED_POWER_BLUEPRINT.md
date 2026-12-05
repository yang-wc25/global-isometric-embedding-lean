# Follow-up graph: the common exponent for the same two-label event

Frozen before code on 2026-12-05 after reviewing all 318 Issue 1 comments
through `7444020744` and synchronizing main
`078f11997b6a2493f372d446d44d1f9b1c704a0b`. Its 67 foreign changes do not
intersect the pending 63-module project import closure. No existing Lean
source, shared root, Lake pin or own source changed upstream.

Only `MixedSublevelPower.lean` is a new production file, implemented by the
existing proof agent. The existing definitions agent reviews reuse and
coercion boundaries; the existing independent auditor owns
`ChecksMixedPower.lean` and `MIXED_POWER_AUDIT.md`. All files stay under
`CriticalEmbedding/NewBatch07/Sublevel/`. This node is excluded from the
queued 129- and 133-declaration scopes.

## C11: fixed broad-box constants and the actual pushforward

The only public declaration is `two_strata_event_le_rpow`, in namespace
`CriticalEmbedding.NewBatch07.Sublevel`. Its complete mathematical type is:

```lean
theorem two_strata_event_le_rpow
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (μ' : Measure C) (ν' : Measure D)
    [SFinite ν] [SFinite μ'] [SFinite ν']
    (law₁ : Measure (A × B)) (law₂ : Measure (C × D))
    {n : ℕ} {s η q h K L W H D₁ D₂ : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hη : 0 ≤ η) (hh : 0 < h) (hh1 : h ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hdom₁ : law₁ ≤ ENNReal.ofReal (D₁ * h ^ (-q)) • (μ.prod ν))
    (hdom₂ : law₂ ≤ ENNReal.ofReal (D₂ * h ^ (-q)) • (μ'.prod ν'))
    {U N : Set (A × C)} {R : Set (B × D)}
    {E : Set ((A × C) × (B × D))}
    (hE : MeasurableSet E) (hsupp : E ⊆ U ×ˢ R)
    (hU : (μ.prod μ') U ≤ ENNReal.ofReal W)
    (hR : (ν.prod ν') R ≤ ENNReal.ofReal H)
    (hN : (μ.prod μ') N ≤ ENNReal.ofReal (K * (h ^ (η / 2)) ^ s))
    (hsec : ∀ y ∈ U \ N, (ν.prod ν') (Prod.mk y ⁻¹' E) ≤
      ENNReal.ofReal (L * h ^ (η / (4 * (n : ℝ))))) :
    (Measure.map
      (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      (law₁.prod law₂)) E ≤
      ENNReal.ofReal
        (D₁ * D₂ * (K * H + W * L) *
          h ^ (min (s / 2) (min ((4 * (n : ℝ))⁻¹) 1) * η - 2 * q))
```

## Exact dependency chain

Use C10 `two_strata_event_le_of_exception_sections` for these same measures,
labels, event, support and regrouping. Specialize its NNReal density factors
to `(Dᵢ*h^(-q)).toNNReal`; `ENNReal.ofNNReal_toNNReal` identifies the given
actual domination. No density, marginal or sampling law is chosen afresh.

Let c=min(s/2,min((4n)^(-1),1)) and e=c*η. Positivity of s,n gives c>0.
The two minimum bounds and η≥0 give e≤(η/2)*s and e≤η/(4n).
Mathlib `Real.rpow_mul` and `Real.rpow_le_rpow_of_exponent_ge'` compare the
two bad-set powers to h^e, retaining the h=1 and η=0 cases. This consumes
the explicit positive-parameter hypotheses without adding a public wrapper.

Use the actual broad-box mass bounds W,H in C10, then the existing
`ENNReal.ofReal_mul` and `ENNReal.ofReal_add` identities to return to one
finite real expression. Two applications of `Real.rpow_add` combine
h^(-q) h^(-q) h^e into h^(e-2q). The coefficient is explicitly
D₁ D₂ (K H+W L) and contains no explicit h. This declaration is a pointwise
estimate for the supplied data. A bound uniform as h tends to zero requires
the caller to supply the same six constants for the entire chosen h-family;
pointwise choices of constants do not justify exchanging an existential
quantifier with the h-quantifier. All six constants may be zero. q is any
real number; no division by a density or bad-set coefficient is permitted.

## Scope and audit

The exponent may be nonpositive; this is still a valid upper bound. Claiming
positive-power decay additionally requires c*η>2q, which is a later parameter
margin and is not inferred here. In the paper q=d_v*σ. No new proof of the
original quartic-return exponents, local lemma, full sample independence,
actual determinant/Hessian floor or geometric stratum law is attempted.

The output is the same regrouped full-label product law. The reference box
sets U,N,R need not be measurable; E is measurable, and its actual sections
are the ones in hsec. Finite real mass bounds already guarantee finite broad
box masses, without assuming globally finite reference measures. Independent
checks should retain η=0, h=1, zero constants and arbitrary sign of q, and
should not interpret the bound as decay without the strict exponent margin.

## Lexical implementation correction

The first C10 strict run rejected identifiers beginning with the reserved
Lean token `λ`. The two measure binders are spelled `law₁` and `law₂` in
Lean code. This is only alpha-renaming: types, order, hypotheses, actual
measures, regrouping and conclusions are unchanged. The initial C10 source
and complete failure output remain archived. C11 was renamed before its
first compiler invocation and is not recorded as a compiler failure.
