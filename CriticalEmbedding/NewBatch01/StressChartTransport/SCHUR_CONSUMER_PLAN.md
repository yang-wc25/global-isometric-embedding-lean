# AH39 A3: one anonymous material-derivative consumer

## Scope and status at this freeze

This supplements the existing AH39 subtree. The only proposed additional check path is `CriticalEmbedding/NewBatch01/StressChartTransport/SchurConsumer.lean`. It adds **zero public declarations**. AH39's producer, first AH30 consumer and A2 native consumer retain their frozen statements and candidate bytes. All other windows retain their ownership.

The full header below is a contract, not an elaborated Lean result. It has 2721 UTF-8 bytes, 42 lines and one trailing LF; SHA-256 `a050428923e68e4844eaba31f9cfae8606185f93502a28d6113c51770a3ea224`; immutable header blob `2e3117ea8a9796e2b2f9427f88d65bd709ff8e06`. At the phase-one freeze there is no proof body, no canonical A3 source, no new Lean process and no new axiom query. The existing producer is itself still an explicitly uncompiled draft.

The checked production-source basis is main `2d06e071983c8bce106f1a2df065f7a408610197`. Subsequent main `a9c53cc219e56cebbb87f84850ff4e60dc6b23f0` adds only six B10 documentation/draft records; both root and independent audit checked every immutable content and the complete preservation of the 10848 old blobs. This is remote source validation, not local synchronization or an object/build check.

## Concrete verification need

The first AH39 consumer exercises the literal fixed row and true moving right kernel through AH30. A2 exercises the dependent AH38 ordinary-family result. Neither consumes AH39's fifth output, the center derivative
```text
dBfix[v] q = dB[v] q - B0 (dJ[v] q).
```

AH32's existing result already gives a joint material/angle Schur derivative for one chart and pencil family. Its material term is `dL`, not `dBfix`. Merely returning the two formulas side by side would not connect these different types. A3 tests the missing composition: it uses the original coordinate-pencil derivative reading on that same AH32 chart, differentiates the same local Riesz representation, and reads the fifth output through the actual row coefficient.

The final scalar identity retains its negative sign and is asserted only on a true central physical right-null covector. It reads the unprojected material part on any vector in the same center kernel K. The preceding conjunct separately preserves the entire AH32 normal-block formula including the angle term. No normal-surjectivity result, elected physical family, quantitative jet bound or global embedding is obtained from this identity.

## Fixed inputs, witnesses and output

The outer type has five type parameters and twelve caller-supplied structure instances. D and P are arbitrary real normed spaces. S is a finite-dimensional real inner-product space; V is finite-dimensional and normed. Y is an inner-product space. A local instance of finite dimensionality for Y is derived inside the statement from the already supplied central surjection B(p0). It is not an additional caller premise. No complete-space hypothesis on Y or the parameter spaces is added.

Use the literal relative equivalence E(p)=j(p0)^{-1}j(p), its continuous linear map J, Bfix(p)=B(p)E(p)^{-1}, and K=ker Bfix(p0). The center row equality remains an output. One AH32 call chooses c and L **before** all angle charts e and centers theta0. Its open domain, center inclusion, fixed projection, smoothness, central Riesz pencil and exact frame expression are retained. The right-kernel output is transported to the original moving stress coordinates for every point and covector, without selecting another frame.

The Riesz map on S defines the metric row coefficient. The Riesz map on K converts the coordinate pencil to L. These are distinct maps with distinct domains. The finite-dimensional Y instance must occur in the declaration head, before the type of `metricRowCoefficient` is formed.

## Frozen full anonymous head

```lean
example :
    ∀ {D S V Y P : Type*}
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y)
      (p₀ : D) {O : Set D} (_hO : IsOpen O) (_hp₀ : p₀ ∈ O)
      (_hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)),
    letI : FiniteDimensional ℝ Y := FiniteDimensional.of_surjective (B p₀).toLinearMap honto
    let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (E p).toContinuousLinearMap
    let Bfix := fun p : D => (B p).comp (E p).symm.toContinuousLinearMap
    let K := (Bfix p₀).ker
    ContDiffOn ℝ ∞ J O →
      Bfix p₀ = B p₀ ∧
      ∃ (c : KernelAtlasChart Bfix K p₀)
        (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] K),
        c.domain ⊆ O ∧ c.inclusion p₀ = K.subtypeL ∧
        c.coordinates = K.orthogonalProjectionOnto ∧ ContDiffOn ℝ ∞ L c.domain ∧
        L p₀ = mixedStressRieszPencil (j p₀) (Bfix p₀) ∧
        (∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
          L p ξ = (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (coordinatePencilOperator (j p₀) ξ (c.inclusion p)) ∧
          (L p ξ).ker = (normedMixedStressPencil (j p) (B p) ξ).ker) ∧
        ∀ (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (θ₀ : P),
          let ξ₀ := e (1, θ₀)
          let M := fun w : D × P => L w.1 (e (1, w.2))
          let M₀ := M (p₀, θ₀)
          let Ω : Set (D × P) := (c.domain ×ˢ (Set.univ : Set P)) ∩
            M ⁻¹' {C | (rankQBlockA M₀ C).IsInvertible}
          let R := fun w : D × P => rankQSchur M₀ (M w)
          IsOpen Ω ∧ (p₀, θ₀) ∈ Ω ∧ ContDiffOn ℝ ∞ R Ω ∧
            (∀ (δp : D) (δθ : P), fderiv ℝ R (p₀, θ₀) (δp, δθ) =
              rankQNormalBlock M₀ (((fderiv ℝ L p₀) δp) ξ₀ + L p₀ (e (0, δθ)))) ∧
            ∀ (δp : D) (b : StrongDual ℝ V),
              b ∈ (normedMixedStressPencil (j p₀) (B p₀) ξ₀).ker →
              ∀ u : K, -(inner ℝ ((((fderiv ℝ L p₀) δp) ξ₀) b) u) =
                metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
                  (B p₀) (mixedStressCovector (j p₀) ξ₀ b)
                  (((fderiv ℝ B p₀) δp) (u : S) - B p₀ (((fderiv ℝ J p₀) δp) (u : S)))
```

The intended source context is `noncomputable section`, namespace `CriticalEmbedding.NewBatch01`, `open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 Set`, and the `ContDiff` scope. Filter/topology notation may be opened in the proof without modifying the contract.

## Fine dependency graph

| Step | Input and checked obligation | Output |
|---|---|---|
| SC0 | Read latest main and claims; inspect existing AH39/AH30/AH32 and original/B06 ownership; freeze this head and graph | One anonymous check reservation, no new public mathematical node |
| SC1 | Call AH39 once on the exact j, B, p0, O and smooth relative chart | Same Bfix, center equality, smoothness, true all-covector kernels, and the full center derivative |
| SC2 | Feed that Bfix to AH32 once, transporting central surjectivity by the center row equality | One c,L and the complete original joint Schur output |
| SC3 | Use the original kernel comparison and AH39's actual family equality | Moving physical right kernels, and the central coordinate-pencil right-null condition on the same b |
| SC4 | On the open c.domain, apply K-Riesz pairing to the same frame formula for L; differentiate the resulting eventual equality using fixed continuous linear evaluations | The scalar material derivative of that L equals the derivative of that coordinate pencil |
| SC5 | Apply the existing coordinatePencil_derivative_reading to this c, the same b, v and u; use S-Riesz positivity | The negative scalar derivative is read through the actual Bfix row derivative |
| SC6 | Substitute AH39's fifth output, the same center inclusion and the same center row equality | The final dB-B0*dJ scalar identity alongside all unchanged AH32 outputs |
| SC7 | After original executor recovery: actual strict compilation, independent check and canonical gates | Accepted evidence, or preserved concrete failures to repair |

Edges: SC0->SC1->SC2; SC1+SC2->SC3; SC2->SC4; SC1+SC2+SC3->SC5; SC1+SC4+SC5->SC6->SC7. No second AH30/AH32/AH38 call may select replacement witnesses. SC4 uses neighborhood equality on the actual open domain; equality only at the center cannot replace it.

## Reuse and ownership

The two planned imports are exactly:

- `CriticalEmbedding.NewBatch01.StressChartTransport.Fixed`.
- `CriticalEmbedding.NewBatch01.MovingSchur.Transport`.

The second already imports AH30 and the original `CriticalEmbedding.Foundations.Phase1.CoordinatePencil`. Its `KernelAtlasChart.coordinatePencil_derivative_reading` is the producer to reuse, not reprove. The pinned derivative APIs, finite-dimensional quotient instance and Riesz identities are already in this closure.

| Existing asset | Fixed Git blob | Role |
|---|---|---|
| AH39 archived Fixed.lean.txt | 5295966ce89bf35fefe20db70a5f74b89358af8f | Uncompiled candidate only; fifth output to be checked |
| NewBatch01/MovingSchur/Transport.lean | bff9fc7e556cd813e5d49913442c70f8398b6e60 | AH32 same-chart joint Schur derivative |
| NewBatch01/MovingPencil/Family.lean | c2d91bb78703993d043bb0a6fa49e3595757a9ca | AH30 kernel chart and local Riesz representation |
| Foundations/Phase1/CoordinatePencil.lean | 8ffd33470106d253cfb7f9b9bbbc8385c2cda119 | Original actual material row reading |
| Foundations/Phase1/CovectorReading.lean | 6f5d00a3c394b6027aa49473654f7ea372383875 | The row coefficient and its finite-dimensional Y requirement |
| NewBatch06/MixedStressLeftReading.lean | 11e511468d21b8ce929d383ec3f74ab3cf31975d | Existing fixed-operator scalar reading; no material derivative family |
| NewBatch06/PHYSICAL_MATERIAL_SYMBOL_REUSE.md | 3b76bf6cab255cb571503e6e7f22d875d1a51bfa | Original physical material obligations remain with their owners |
| Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean | 5a31310be11d1f1248eb1f8aa9f0959f1ba4e9de | of_surjective |
| Mathlib/Analysis/InnerProductSpace/Dual.lean | cd302fa7a3761508b300b74c960e386a852019cb | toDual_apply_apply and toDual_symm_apply |
| Mathlib/Analysis/Calculus/FDeriv/Congr.lean | c12096bdcf965e1e87796b566289cc6447cf8927 | Filter.EventuallyEq.fderiv_eq |
| Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean | 6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0 | Fixed continuous linear evaluation and composition differentiation |

The shared local-critical, parallelization, globalEmbedding, Mathlib and Sphere Eversion inventories remain those already fixed in AH39's graph and the repository dependency documents. This supplement does not change a package, Lake configuration, pin, existing public theorem, physical election or any other owner's file. It does not duplicate B08's relative-chart/cutoff jet work or B06's fixed-operator reading.

Toolchain remains Lean 4.35.0 / `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Theorem 1 remains open.

## Work after registration and verification gates

The three existing direct agents retain their roles. No descendant or new team is started. Only after this stage-one contract is registered and published may the proof role prepare a complete candidate text and the reuse/audit roles inspect that exact candidate. While the original executor is offline, such text must remain a visibly marked UNCOMPILED `.lean.txt` archive under this owned directory. No canonical `.lean`, accepted theorem count, build claim or axiom result may be created from static review.

Recovery uses the same original executor. Inspect existing sessions/logs, disk and pinned inputs, then synchronize immutable current-main deltas. First elaborate the unchanged original AH39 producer and its existing consumers; retain every actual failed source/output before any minimal repair. Compile A3 against the exact accepted producer and AH32 source, with warnings treated as errors, under the existing shared single-worker lock. A different accepted producer body requires its own recorded evidence and consumer recheck.

Use an independent verified prefix for the new source. Before a proof publication, run the explicit owned All/Checks targets, default lake build, and a fresh unelided type/#print axioms query on the actual public producer and imported public dependencies. An anonymous consumer contributes no public theorem name; importing it must still elaborate its complete proof. Only standard Lean axioms are allowed. Check exact input hashes before and after the run. No source scan, reference to an older build or remote hash check substitutes for these gates.

Publication uses the newly read current main, expected_sha and force=false, with complete immutable file and tree readback. The coordinator alone writes GitHub. This documentation and the eventual draft archive do not close AH39, the original geometric producers or Theorem 1.
