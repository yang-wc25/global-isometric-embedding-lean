# Plan for the four physical reading matrices

H25 fixes the material point and evaluates the actual readings on the lifted right and left frames. H27 is a separate design candidate for a moving material point in a specified joint trivialization. This document freezes the proposed signatures for review. At this plan stage neither source has been implemented, and H27 has no production claim. The public dependency tree inspected at `50c28530118568bcde126f9ff333e96c4bf8db12` had 7,141 entries and was untruncated. Neither proposed source path was present. [Pinned public tree](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/50c28530118568bcde126f9ff333e96c4bf8db12/CriticalEmbedding) · [Fixed-material reuse and evidence](PHYSICAL_FAMILY_REUSE_ADDENDUM.md)

## H25 · Fixed material

Proposed source `CriticalEmbedding/NewBatch06/FixedMaterialReadings.lean`, namespace `CriticalEmbedding.NewBatch06`. The signature is the one recorded in the fixed-material addendum.

```lean
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem eventually_contDiffAt_fixed_material_readings
    {P V S N ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (ξ : P → StrongDual ℝ V) (r : P → Fin 2 → StrongDual ℝ V)
    (left : P → Fin 2 → StrongDual ℝ Bhat.ker) (p₀ : P)
    (hjoint : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ ξ p ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) p) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) p) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (p : P) (h : Fin 2) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm (left p h) : Bhat.ker)
    let X (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (e.coord i) (A (r p ν) (Q p h))
    let F (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => metricRowCoefficient Hmetric Bhat (mixedStressCovector j (ξ p) (r p ν))
        (Dshape (e i) (Q p h))
    ∀ᶠ p in 𝓝 p₀, ∀ ν : Fin 2, ContDiffAt ℝ ∞ (fun y => X y ν) p ∧
      ContDiffAt ℝ ∞ (fun y => F y ν) p
```

Here `left p h` acts on the fixed physical stress kernel `Bhat.ker`. Its inverse Riesz representative, included in the stress model `S`, gives the actual `Q p h`. For a physical instance at the material point $m$, supply `Bhat = Bfamily m` and `Dshape = fderiv ℝ Bfamily m` in the same material chart. Both are constant with respect to the opening parameters. The canonical coefficient is `mixedStressCovector j (ξ p) (r p ν)` composed with the fixed `metricRowRightInverse Hmetric Bhat`. Its evaluation on `Dshape (e i) (Q p h)` gives the covector entry. Each position entry evaluates the fixed coordinate `(e.coord i).toContinuousLinearMap` on the contracted stress.

Use `contractionKernelCovectorOperator` as a continuous-linear-map-valued continuous linear map, unfold `mixedStressCovector` and `metricRowCoefficient`, and combine the input smoothness with `ContDiffAt.clm_apply`, `ContDiffAt.clm_comp` and the two finite matrix indices. The material regularity, the row's surjectivity and the metric's positivity enter when identifying this formula with the physical derivative. The fixed-operator smoothness statement itself makes sense for every displayed `Bhat` and `Dshape`. [WeightedPhysicalReading.lean](../Foundations/Phase1/WeightedPhysicalReading.lean) · [CovectorReading.lean](../Foundations/Phase1/CovectorReading.lean)

## H27 · Moving material in one joint chart

Proposed source `CriticalEmbedding/NewBatch06/MovingMaterialReadings.lean`, namespace `CriticalEmbedding.NewBatch06`. Let $p\in O$ be the independent parameter, $m(p)$ the evaluation point in a real material chart, and $B(p,x)$ the underlying shape family in that chart. The stress and row spaces are fixed normed vector-space models. `Hmetric p` is the prescribed stress metric pulled back along $(p,m(p))$. `Q p h` is an ambient stress in that same stress model. This choice permits the domain or dimension of the actual kernel to be handled by geometric data outside the regularity theorem.

```lean
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem contDiffOn_moving_material_readings
    {P V S N ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (e : Basis ι ℝ V)
    (O : Set P) (hO : IsOpen O) (m : P → V)
    (B : P × V → S →L[ℝ] N) (Hmetric : P → S ≃L[ℝ] StrongDual ℝ S)
    (ξ : P → StrongDual ℝ V) (r : P → Fin 2 → StrongDual ℝ V)
    (Q : P → Fin 2 → S)
    (hm : ContDiffOn ℝ ∞ m O)
    (hB : ∀ p ∈ O, ContDiffAt ℝ ∞ B (p, m p))
    (hH : ContDiffOn ℝ ∞ (fun p => (Hmetric p).toContinuousLinearMap) O)
    (hpos : ∀ p ∈ O, ∀ v : S, v ≠ 0 → 0 < Hmetric p v v)
    (hsurj : ∀ p ∈ O, Function.Surjective (B (p, m p)))
    (hξ : ContDiffOn ℝ ∞ ξ O)
    (hr : ∀ ν, ContDiffOn ℝ ∞ (fun p => r p ν) O)
    (hQ : ∀ h, ContDiffOn ℝ ∞ (fun p => Q p h) O) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let B₀ (p : P) := B (p, m p)
    let Dmaterial (p : P) := fderiv ℝ (fun x : V => B (p, x)) (m p)
    let X (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (e.coord i) (A (r p ν) (Q p h))
    let F (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (metricRowCoefficient (Hmetric p) (B₀ p)
        (mixedStressCovector j (ξ p) (r p ν))) (Dmaterial p (e i) (Q p h))
    ∀ ν : Fin 2, ContDiffOn ℝ ∞ (fun p => X p ν) O ∧
      ContDiffOn ℝ ∞ (fun p => F p ν) O
```

1. At $p\in O$, openness gives ambient `ContDiffAt` for `m` and the supplied parameter fields. Compose the joint raw shape with `fun p => (p, m p)` to get the smooth row `B₀`. Obtain the smooth family `Dmaterial` independently by `ContDiffAt.fderiv` with `f := fun p x => B (p,x)`, `g := m` and both orders equal to $∞$. At a finite output order $n$ this particular step requires joint shape regularity of order $n+1$. The derivative step freezes $p$ and differentiates in the material variable $x$. Differentiating `B₀` in $p$ would also differentiate the parameter and the mark.
2. Apply `CriticalEmbedding.Phase1.contMDiffOn_metricRowRightInverse` with `I := 𝓘(ℝ, P)`, `K := O`, `A := Hmetric` and the row `B₀`. The theorem takes `ContMDiffOn` of the metric as a continuous linear map, `ContMDiffOn` of the row, positivity and surjectivity at each point of the host. Use `ContDiffOn.contMDiffOn` and `ContMDiffOn.contDiffOn` for the identity model. The finite-dimensional real stress model supplies `CompleteSpace S`. No completeness or finite-dimensionality assumption on $P$ is needed here. [KernelUniform.lean](../Foundations/Phase1/KernelUniform.lean#L84)
3. Compose the smooth mixed functional with that same smooth right inverse, evaluate the resulting coefficient on `Dmaterial p (e i) (Q p h)`, and assemble entries into both matrices. This proof uses only the supplied primitive fields. It takes no hypothesis on the resulting four matrices or on a family of chosen normal coefficients.

## Geometric data for the actual physical interpretation

The regularity conclusions identify operations in a fixed model. To apply them to the opening, the same angular chart, right vectors and elected left rows must give the supplied $\xi,r_\nu,Q_h$. The true stresses satisfy `B₀ p (Q p h) = 0`, and the right vectors belong to the right kernel of `normedMixedStressPencil j (B₀ p) (ξ p)`. The stress metric must be the one used for the physical row coefficient. An independently chosen coefficient at each point provides no regularity certificate.

A common `KernelAtlasChart B Wframe i` on the joint domain can supply the ambient stresses. Its domain must contain $(p,m(p))$ for every $p$ under consideration. If the same lifted left rows have smooth coordinates `q p h : Wframe`, set `Q p h := c.inclusion (p,m p) (q p h)`. The fields `smooth_inclusion`, `inclusion_eq` and `fiberEquiv` give smoothness and membership in the literal kernel. To certify the covector entry, apply `KernelAtlasChart.coordinatePencil_derivative_reading` at $(p,m(p))$ to the actual right-null vector, the fixed value `q p h` and the joint-domain direction `(0, e i)`, with the Hilbert realizations required by that theorem. The chain rule for `fun x => (p,x)` identifies this with `Dmaterial p (e i)`. The fixed representation `j` and basis `e` require a common material and stress trivialization. A changing trivialization needs its coordinate transition and derivative identities. [KernelAtlas.lean](../Foundations/Phase1/KernelAtlas.lean#L28) · [CoordinatePencil.lean](../Foundations/Phase1/CoordinatePencil.lean#L101)

An empty open host satisfies H27 vacuously. The basis permits an empty material index in dimension zero, and both signatures allow zero-dimensional stress or row spaces whenever their stated inputs exist. H27 requires positivity and surjectivity only on $O$. Neither signature requires independent frames or a positive Gram, which enter the later spectral application. The actual Schur opening, its transverse differential, the elected rank and sign, and the correspondence of the reference tables to that same opening retain their existing owners and proofs.

