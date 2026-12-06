# K2. Closedness of parameters with two or singular zeros on compact marks

**Phase one.** This addendum specifies one proposed declaration in `CriticalEmbedding/ThirdBatch05/CompactDifferentialRootExceptions.lean`. It contains zero new Lean proof bodies. Its source is line 1513 of `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. [Fixed manuscript, lines 1497–1513][source]

## Proposed Lean declaration

The public name is `CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_parameters`. The singular-root disjunct appears first to match the existing compact-mark theorem. The following is the complete declaration head.

```lean
namespace CriticalEmbedding.ThirdBatch05

theorem isClosed_two_or_singular_marked_zero_parameters
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (hf : ∀ (p : P) (z : K), ContDiffAt ℝ 1 f (p, (z : E))) :
    IsClosed {p : P |
      (∃ z : K, f (p, (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f (p, (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f (p, (a : E)) = 0 ∧ f (p, (b : E)) = 0}

end CriticalEmbedding.ThirdBatch05
```

The finite-dimensional hypothesis applies to the mark space $E$. The parameter and target may have arbitrary dimension. The regularity assumption uses the ambient derivative of $f$ at the points of $P\times K$. Consequently the mark derivative tests all directions in $E$, including at isolated or boundary points of $K$. If $K$ is empty the exceptional set is empty. If $K$ is a singleton only its singular root can contribute. If $E$ has dimension zero there are no exceptional parameters. These statements require neither a manifold structure on $K$ nor completeness of $P$ or $F$.

## Dependencies and construction

Use the compact-mark theorem `CriticalEmbedding.ThirdBatch05.isClosed_root_exception_parameters` and the finite-dimensional chord estimate owned by ThirdBatch01 under TB01.C1. The exact public name and module of TB01.C1 await confirmation from its owner. Import that producer directly after publication and check its signature during integration. The dependency is one-way from the existing ThirdBatch05 U1 to TB01.C1, then from TB01.C1 to K2. K2 uses a neighborhood estimate without a sequence or filter collision theorem. [U1](UniformMarkSeparation.lean) · [Compact-mark theorem](CompactRootExceptions.lean)

| Step | Inputs | Output used downstream |
| --- | --- | --- |
| K2.1 | $hK$ and the subtype inclusion | `CompactSpace K` by `isCompact_iff_compactSpace.mp hK`, and the continuous map $j(p,z)=(p,\uparrow z)$ from $P\times K$ to $P\times E$. |
| K2.2 | K2.1 and $h_f$ at each marked point | The restricted value $f\circ j$ and the field $A(w)=(Df)(j(w))\circ\mathrm{inr}$ are continuous. Use `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, and `Continuous.clm_comp_const`. |
| K2.3 | K2.2, finite dimension of $E$, and `ContinuousLinearMap.isOpen_injective` | The root relation $R=\{w:f(j(w))=0\}$ is closed in $P\times K$. The singular-root relation $S=R\cap\{w:A(w)\text{ is noninjective}\}$ is closed there as well. |
| K2.4 | $w=(p,z)\in R\setminus S$, $h_f$ at $j(w)$, and TB01.C1 | A positive lower bound for mark chords throughout a common parameter and ambient-mark neighborhood. Choose open subsets via `mem_nhds_iff`, then pull the mark neighborhood back along `Subtype.val`. Two zeros at the same parameter in this rectangle have ambient distance zero, hence coincide in $K$ by `Subtype.ext`. |
| K2.5 | K2.1, K2.3, K2.4, and `isClosed_root_exception_parameters` | Apply the compact-mark theorem once to $R,S$ on the whole subtype $K$ and unfold the two relations to obtain the stated parameter set. |

The compact mark set here lies in one normed space and $f$ has one fixed target $F$. At the manuscript's moving projective and torus marks, the original Stress construction must still supply the bundle charts, identify the root and derivative tests on overlaps, and handle the low-rank coefficient locus. Those steps remain with the original `BadCover` owner. [Integration review](INTEGRATION_REVIEW.md)

## Review and implementation gate

The proof and audit roles reviewed the declaration head and its empty, singleton and zero-dimensional cases. This is a static signature review. The planned implementation follows claim registration, publication and readback of the addendum, and availability of the TB01.C1 producer. A later strict elaboration and axiom query of the actual theorem supply its native verification.

[source]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1497-L1513
