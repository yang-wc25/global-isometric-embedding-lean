# Public interface for the fixed-data nonzero cubic witness incidence

One named theorem supplies an importable constructible incidence for a fixed basis, observation, label scores, right readings and mask. Its spectrum-valued point uses the coordinates of the supplied rows and the entries of the same witness. The theorem gives both constructibility and the exact condition on those pairs. An independent module imports the producer and applies its name to reconstruct the entire contract. This is a phase-one proposal. Both implementations and all native checks are pending.

## Producer

Proposed file `CriticalEmbedding/ThirdBatch06/CubicNonzeroIncidence.lean`. Public name `CriticalEmbedding.ThirdBatch06.cubicWitness_nonzero_incidence`. The block has 1,120 UTF-8 bytes, SHA-256 `2b0585eb913aa4baf39905ee7650e5e0cef0283afc66d071ad7c0d8fcbdccbfc`, including its final LF.

```lean
import CriticalEmbedding.ThirdBatch06.CubicPolynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

namespace CriticalEmbedding.ThirdBatch06

theorem cubicWitness_nonzero_incidence {K S Y ρ β ν J : Type*} [Field K]
    [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]
    [Fintype ρ] [Fintype β] [Fintype ν] [Fintype J]
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) :
    let P := cubicWitnessPolynomial ρ b F q e m
    let V : (ρ × (ρ × ν)) → MvPolynomial ((ρ × β) ⊕ (ρ × (ρ × ν))) K :=
      fun i => MvPolynomial.X (Sum.inr i)
    let Z := PrimeSpectrum.zeroLocus (Set.range P) \ PrimeSpectrum.zeroLocus (Set.range V)
    Topology.IsConstructible Z ∧
      ∀ (A : ρ → S) (Λ : Matrix ρ (ρ × ν) K),
        MvPolynomial.pointToPoint (k := K)
          (Sum.elim (fun ak : ρ × β => b.repr (A ak.1) ak.2) (Function.uncurry Λ)) ∈ Z ↔
          Λ ≠ 0 ∧ ∀ j, frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j = 0
```

## Independent reader

Proposed file `CriticalEmbedding/ThirdBatch06/CubicNonzeroIncidenceChecks.lean`. Its only import is the proposed producer. Its anonymous statement uses the same namespace and spells out both zero loci and both conclusions independently. The block has 995 UTF-8 bytes, SHA-256 `9d251ee99949726f3a71afc08fd7b49fbf5bec19532fb8eed8efe76827e8bba0`, including its final LF.

```lean
import CriticalEmbedding.ThirdBatch06.CubicNonzeroIncidence

namespace CriticalEmbedding.ThirdBatch06

example {K S Y ρ β ν J : Type*} [Field K]
    [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]
    [Fintype ρ] [Fintype β] [Fintype ν] [Fintype J]
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) :
    let P := cubicWitnessPolynomial ρ b F q e m
    let V : (ρ × (ρ × ν)) → MvPolynomial ((ρ × β) ⊕ (ρ × (ρ × ν))) K :=
      fun i => MvPolynomial.X (Sum.inr i)
    let Z := PrimeSpectrum.zeroLocus (Set.range P) \ PrimeSpectrum.zeroLocus (Set.range V)
    Topology.IsConstructible Z ∧
      ∀ (A : ρ → S) (Λ : Matrix ρ (ρ × ν) K),
        MvPolynomial.pointToPoint (k := K)
          (Sum.elim (fun ak : ρ × β => b.repr (A ak.1) ak.2) (Function.uncurry Λ)) ∈ Z ↔
          Λ ≠ 0 ∧ ∀ j, frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j = 0
```

The earlier reviewed block in `CubicZeroLocusReuse.md` has 1,089 bytes and SHA-256 `c3b8d8d0cd65934df19e4daf34ba424c6f902b14b2aef3d33e19d03268692301`. The public block changes its command label to `theorem cubicWitness_nonzero_incidence`. The reader replaces its import list with the producer module. The suffix from `{K S Y ρ β ν J : Type*}` through the terminal LF is byte-identical in all three blocks (884 bytes, SHA-256 `23e75ff994e27b94031a9347e26da271c41a9e84f2bd77d23200e7a520af0885`).

## Dependency graph and source inputs

| Proposed node | Input | Result and consumer |
| --- | --- | --- |
| T306.NI1 | T306.CP1 supplies `cubicWitnessPolynomial`. T306.CP2 identifies its evaluation with the same actual frozen witness. Mathlib supplies finite spectral zero loci, constructibility, and the prime at a field-valued point. | The single public theorem above. Original SignedPencils P01.04.c can consume the fixed-data off-zero relation before varying right pairs or projecting. |
| T306.NI-AUDIT | T306.NI1 through the sole project import in the reader block. | One anonymous reader directly applies the producer. A fresh checker prints the public full type and axioms. |

At fixed rows, `cubicWitness_kernel_finrank_and_span_iff` (T306.CT3) then equates failure of column spanning with the existence of a nonzero witness satisfying these equations. The transpose identity is `cubicWitness_eq_transpose_mulVec` (T306.CT2), with entry order `(a,(c,t))` and ordinary transpose. These are upstream results available through the existing CP module. The producer proof itself needs the evaluated polynomial identity from T306.CP2. The degree bound in T306.CP3 and the projective normalization in T306.PJ1 are separate interfaces. [Fixed source, lines 1605–1617](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605-L1617)

## Pinned proof route

1. Each of `Set.range P` and `Set.range V` is finite by `Set.finite_range`. For either family `s`, `PrimeSpectrum.isClosed_zeroLocus s` gives its closed spectral locus. `PrimeSpectrum.isRetrocompact_zeroLocus_compl` gives retrocompactness of the open complement. Combine these as in `PrimeSpectrum.ConstructibleSetData.isConstructible_toSet`, then use `Topology.isConstructible_compl` and `Topology.IsConstructible.sdiff`. The result is `Topology.IsConstructible Z` for the Zariski topology of `PrimeSpectrum (MvPolynomial _ K)`. [Prime/Topology.lean, lines 1126–1143](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L1126-L1143) · [ConstructibleSet.lean, lines 105–114](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/ConstructibleSet.lean#L105-L114) · [Topology/Constructible.lean, lines 190–196](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Constructible.lean#L190-L196)
2. At `MvPolynomial.pointToPoint (k := K) x` the prime ideal is definitionally `MvPolynomial.vanishingIdeal K {x}`. `PrimeSpectrum.mem_zeroLocus` followed by `MvPolynomial.mem_vanishingIdeal_singleton_iff` identifies each generator condition with `aeval x p = 0`. For `P j` use the same CP evaluation above. For `V i` use `MvPolynomial.aeval_X` to get `Function.uncurry Λ i = 0`. These vanish for all `i` iff `Λ = 0` by matrix extensionality. This calculation yields both directions of membership. `pointToPoint_zeroLocus_le` by itself supplies only an inclusion. The construction allows empty index types, zero mask entries and zero polynomials. [Prime/Basic.lean, lines 137–146](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/Basic.lean#L137-L146) · [Nullstellensatz.lean, lines 99–146](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Nullstellensatz.lean#L99-L146)

The closed cone of all cubic equations is separately available as `MvPolynomial.zeroLocus K (Ideal.span (Set.range P))` by `MvPolynomial.zeroLocus_span` and CP2, even when `J` is infinite. NI1 uses finite label and witness-coordinate families for the spectral difference. The basis supplies the coordinates of `S`; `Y` needs only its algebraic module structure. A zero mask, zero score, empty label family, or empty witness index set is allowed. SignedPencils retains the moving families, projective dimension payment, projection, fiber-dimension strata and real election. [Nullstellensatz.lean, lines 95–102](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Nullstellensatz.lean#L95-L102)

## Native acceptance

The later reader should use `cubicWitness_nonzero_incidence b F q e m` for the original anonymous contract, with the implicit row index `ρ` inferred from its expected type or supplied as `(ρ := ρ)`. Record a strict producer run and a build of the named reader target `lake build CriticalEmbedding.ThirdBatch06.CubicNonzeroIncidenceChecks`. Strictly elaborate the reader against the resulting producer import. In a fresh importing check run `#check @CriticalEmbedding.ThirdBatch06.cubicWitness_nonzero_incidence` with full printing and `#print axioms CriticalEmbedding.ThirdBatch06.cubicWitness_nonzero_incidence`. Retain actual command output, exit status and hashes of the exact input sources before and after. Verify the observed axioms against the project's standard axiom policy. An ordinary default build is a separate scope check. This draft records zero native invocations, zero new canonical Lean sources, and no remote claim.


## Registration and execution boundary

The coordinator registered T306.NI1 and T306.NI-AUDIT in Issue #1 comment 7464723785 after reading the claim ledger through 847 comments, ending at 7464682843, and checking main 370099103b6161810073936d43088248d60fd0d3. Comment 7464726053 corrects a prose typo in that registration: this is a theorem to prove, with no additional axiom or gap assumption. The exact two headers above are unchanged.

The preceding 9,258-byte plan is preserved verbatim from the reviewed intake proposal (SHA-256 ddc0dfefd50cd7f4f19628f3606dd763beb8a6f3da9de7a85a4d242635735e59). The historical anonymous proposal and its two reviews remain source-level records. The public producer name and the importing reader are the registered implementation choice. This publication contains neither canonical Lean file nor a proof body. Bodies may be written only after the phase-one commit has been fully read back by the coordinator and the original independent reviewer.

The producer has six bounded proof steps: form the two fixed polynomial families; derive constructibility of their finite spectral zero loci and difference; identify the evaluation point's singleton vanishing ideal; identify the P equations with the actual CP2 values; identify simultaneous V equations with the same matrix being zero; combine both directions. The separate reader reconstructs the full statement and consumes the public theorem by name. No projected or moving incidence is claimed by these steps.

Native execution remains after the original ten-source batch, the three PJ1/WP1/SQ1 consumers, and the separate SM1 batch. This ordering does not add SM1 as a mathematical premise. The eventual NI batch must bind its exact canonical sources and record a strict producer run, an explicit reader Lake target, a fresh strict reader with full public type and actual named axiom output, and a default Lake build. No native command, source promotion, acceptance count or shared configuration changes with this phase-one registration.
