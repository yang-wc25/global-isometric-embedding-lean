# TB10.N02: actual integer carrier derivatives — phase one

Claim: [Issue #1, comment 7461656685](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461656685).
This is one local refinement of Q03.01, also supporting Q02.04. It extends this window's existing BLUEPRINT/subgraph and does not replace the shared DAG or any owner's ledger. The global DAG remains unfrozen. The manuscript's Theorem 1 remains OPEN.

## Frozen scope and roles

The only proposed public declaration is `CriticalEmbedding.ThirdBatch10.normalized_carrier_fderiv_and_jet_bound`, in `IntegerCarrierJets.lean`. `IntegerCarrierChecks.lean` will contain two anonymous applications. No public structure, axiom, opaque assumed field, duplicate inverse estimate, or new dependency pin is introduced. Existing `SubmersionSlicing.lean` and `Checks.lean` remain byte-for-byte unchanged.

The original three direct roles remain: proof develops only the producer, reuse develops its anonymous consumers and checks existing APIs, and independent audit reviews the full formulas, type, source closure and actual axiom queries. There are no descendants, extra teams, branches, schedules or automated wake-ups. Root alone publishes, using the actual latest main as parent/expected SHA with force=false, followed by complete content readback. The exact producer and consumer headers below were reviewed by all three roles before any proof body was written. Implementation starts only after this phase-one packet is published and fully read back.

## Exact producer interface

The raw header is `interfaces/N02.lean.txt`: 899 bytes, SHA-256 `5159417f201e27f03753554136441cb7ea7d0275f88501ec59d60ca22f6ba23e`. The displayed statement has no proof body and is not an asserted Lean axiom.

```lean
theorem normalized_carrier_fderiv_and_jet_bound
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w : ℝ} (hw : 0 < w)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (k : ℕ) (x : E)
    (hφ : ∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x) :
    let a : E → ℂ := fun y => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun y =>
      (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    κ x = Complex.ofRealCLM.comp
        (∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x) ∧
      ‖iteratedFDeriv ℝ k κ x‖ ≤
        ∑ l ∈ m.support, |(m l : ℝ)| * (w / wavelength l) *
          ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖
```

The hypotheses are local and finite-order: only surviving integer labels require positive wavelengths and C^(k+1) phase regularity at the observation point. The real normed model space need not be finite-dimensional or complete. The entire actual complex carrier and its real Fréchet derivative occur in the conclusion. The first output identifies the actual normalized field with a real covector sum; the second bounds each jet by the weighted jets of those same phase functions.

## Fine dependency graph

| Node | Obligation | Required inputs |
| --- | --- | --- |
| J1 | Positive surviving wavelengths; common neighborhood of finite-order phase regularity | w>0, w≤w_l, finite support, ContDiffAt.eventually |
| J2 | On that neighborhood compute the actual exponential derivative and cancel its nonzero value, obtaining κ=D(ofReal∘S) | J1; S=Σm_l(w/w_l)φ_l; HasFDerivAt.cexp; exp_ne_zero |
| J3 | Evaluate the same identity at x and expose the real CLM coefficient sum | J2; real-linear chain rule and finite sums |
| J4 | Transfer the true k-th field derivative through germ equality and derivative/embedding isometries | J2; EventuallyEq.iteratedFDeriv; norm_iteratedFDeriv_fderiv; ofRealLI |
| J5 | Bound the (k+1)-jet of S by the exact weighted finite sum | J1, J4; finite-sum and constant-smul iterated derivatives; triangle inequality |
| J6a | Identify the literal signed-integer product with the complete exponential function | Complex.exp_int_mul, Complex.exp_sum, real-to-complex ring map |
| J6b | For that same literal product, derive the 4H bound from actual phase jets and ℓ¹ net weight≤4 | J3, J5, J6a, H≥0, 0<w/w_l≤1 |
| J7 | Native producer and consumer builds, full polymorphic type and transitive axioms, independent replay | J3, J5, J6a, J6b; fixed dependencies; only standard Lean axioms |

The mathematical plan and the exact existing API signatures are preserved in `reviews/carrier-proof-plan.md` and `reviews/carrier-api.md`. Private helpers may split J1–J5 within the one producer source. The public signature is not weakened if an implementation step proves difficult.

## Exact anonymous consumers

The complete no-body specification is `interfaces/N02Consumers.lean.txt`: 1225 bytes, SHA-256 `8f85522ab58de64bb14161597baba0251797f7838994f6cecd65e8b4525b692f`. Its plain import is a statement specification; production module syntax may follow the pinned Lean module system without changing the two types.

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

example {ι E : Type*} (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ) :
    (fun y : E => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)) =
    (fun y : E => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ)))

example {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w : ℝ} (hw : 0 < w) (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (k : ℕ) (x : E)
    (hφ : ∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x)
    {H : ℝ} (hH : 0 ≤ H) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hjet : ∀ l ∈ m.support, ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖ ≤ H) :
    let a : E → ℂ := fun y => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    ‖iteratedFDeriv ℝ k
      (fun y => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y) x‖ ≤ 4 * H

end CriticalEmbedding.ThirdBatch10
```

The first equality is global as a function, so the second consumer can rewrite the same actual derivative and all its iterates. Integer powers retain signs and multiplicities; they are not residue classes of a finite cyclic group. H≥0 is necessary for the empty support case of the uniform 4H conclusion. The scalar product equality itself holds even when an unused algebraic wavelength is zero, since Lean's division is total. The analytic consumer has positive wavelength on every surviving label.

## Reuse and ownership boundary

Use fixed Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, Lean 4.35.0 and the existing manifest. Suggested explicit imports are `Mathlib.Analysis.SpecialFunctions.ExpDeriv`, `Mathlib.Analysis.Calculus.ContDiff.Operations` and `Mathlib.Data.Finsupp.Defs`; their public dependency closure supplies the real-to-complex linear isometry. The phase-one work does not change lakefile or dependency pins. Unlike the N01 legacy project import chain, this producer needs only Mathlib and may use the current module syntax.

Reuse review checked the existing actual inverse weighted-jet producer and its sampled variant, the actual free-Gram right inverse, single-phase fast-jet bounds, special two-phase signed jets, the genuine chart Hessian formula, and Mathlib's scalar-source logDeriv. None is duplicated. B03's two integer-carrier audit documents were read in full: Git blobs `992c534500bd2c6bd1f9061c3692299e76dc2798` and `27e611a779e77c3c08b9370200de5f232506adcf`. They handle exact zero-label averaging and collisions between nonzero labels; they contain no new Lean declaration supplying this general normalized field and all fixed-order jets. The full search and review are in `reviews/carrier-reuse.md` and `reviews/carrier-phase1-independent.md`.

The fixed source is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 2801–2812, 2832–2844, 2853–2867, 2896–2909, 2929–2966 and 3132–3154. Original #8 retains the actual physical labels, same chosen samples, same full phase/chirp across charts, common buffers, quantitative chart jets, realized symbols/determinant guards and mixed inverse. Third-batch #2 reference/primitive work and #7 terminal quadratic work remain their own. Instantiating φ_l with phase_l∘χ_l keeps the entire composite jet, including Dphase_l·D²χ_l at k=1; this lemma does not pay that geometric derivative budget automatically.

## Validation status and historical evidence

At this phase-one checkpoint N02 has zero production Lean sources, zero native compilations and zero axiom queries. The approved headers and mathematical/API review are specifications, not compiled proofs. Empty support, negative multiplicities, k=0, zero-dimensional source, irrelevant zero wavelengths and nonaffine chart pullbacks were explicitly reviewed.

This packet also archives completed N01 publication evidence: all 38 first-packet files were fully read back at immutable commit `0c08d07afe618e7f0112f546e8eca9f77c6ccef5`, with a separate independent readback of six files. The later actual build at `4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f` ran two commands 17:22:46–17:23:01 UTC on 2026-12-06, both exit0, with 21 unchanged inputs and ten clean pinned dependencies. Its actual 6040-byte deferred-validation script is archived separately from the earlier script. These receipts do not claim N02 validation or proof of Theorem 1.

`MANIFEST.json` remains the unmodified historical first-source-packet manifest, interpreted at immutable commit 0c08d07a; its old README/BLUEPRINT/subgraph hashes do not describe this later directory state. `CARRIER_PHASE1_MANIFEST.json` enumerates only the additions/changes in this phase-one packet and excludes itself. All older raw logs and source proofs remain unchanged.
