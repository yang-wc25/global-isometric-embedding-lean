# From one elected Schur opening to the physical spectral window

The outstanding inputs to H15 are the actual position and covector readings on the lifted frames, their joint smoothness, and their central values in the original material coordinates. The plane election already supplies the central compatibility, positive Gram and spectral crossing once those readings agree. This handoff concerns manuscript lines 1927–1941 and 1952–1957. [Manuscript at the fixed revision](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1927)

## Source status

The complete public tree at `b74fc0943d1597a7ea45ca996b894b68a3b8a6b0` had 5,977 entries. A second check at `b07dac267928fd39705a253f0706a4cfd34c16da` had 6,052 entries. Both tree responses were untruncated. The seven original-window modules in the table below were present in the original team's working tree and absent from both public trees. Their directory is `CriticalEmbedding/SignedPencils/P04/` and their namespace is `CriticalEmbedding.SignedPencils.P04`. The second public tree also predates the B06 modules `PhysicalRootSlice.lean` (H14) and `PhysicalRootWindow.lean` (H15). [Public tree inspected](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/b07dac267928fd39705a253f0706a4cfd34c16da/CriticalEmbedding)

| Original working-tree file | Declaration | Output relevant to assembly |
| --- | --- | --- |
| `CrossingOpeningFamily.lean` | `exists_elected_opening_family` | A prescribed Schur block with the fixed right plane, moving left plane and smooth matrix entries |
| `ElectedOrdinaryOpening.lean` | `exists_elected_ordinary_opening` | A lift through the given analytic transverse Schur map, the elected kernels and nonzero opening velocity |
| `MarkedSchurFrame.lean` | `schur_frame_lifts_at_reference`, `lift_marked_schur_frames` | The exact central graph and reduction maps, and smooth right and left frame lifts |
| `OperatorOpeningFrames.lean` | `electedSchurRows`, `lift_elected_operator_frames` | Explicit full-operator lifts of the two elected rows and two right vectors |
| `ElectedOperatorOpening.lean` | `exists_elected_full_operator_opening` | One parameter map together with the actual full-operator frame lifts and ordinary-double conclusions |
| `OpenedCompatibility.lean` | `exists_smooth_root_through_opening` | Given smooth contraction tables and a central zero germ, a continued root and its central zero germ |
| `OpenedRightFrame.lean` | `realImagRightPair_coordinates`, `realImagRightPair_frame` | Coordinates, independence and preservation of the original right span under the continued change of frame |

Public APIs already include `exists_smooth_schur_family_lift` for a prescribed matrix family, `exists_nearby_smooth_compatibility_root` for smooth contraction tables, and `existsUnique_physicalNormalLift` and `physicalDerivative_of_kernel` for the actual derivative at a mark. The last two require the shape, kernel and reading hypotheses at that mark. [SchurFamilyLift.lean](../SignedPencils/P04/SchurFamilyLift.lean) · [CompatibilityNeighborhood.lean](../SignedPencils/P04/CompatibilityNeighborhood.lean) · [PhysicalDerivative.lean](../SignedPencils/P04/PhysicalDerivative.lean)

## Preserve the election certificate

The public `exists_positive_crossing_frame` takes three bilinear readings $A$, a continuous bilinear form $S$, a positive subspace of dimension at least five and one independent three-row evaluation. One invocation returns $a,c_0,c_1$, independence at $a$, $S(a,a)>0$, $S(c_0,c_0)>0$, $S(a,c_0)=0$, and all three readings on the **whole** line. For every real $s$, the readings of $a,c_0+s c_1$ are $0,0,s$ in that order. This is the same-frame certificate needed by the original opening. [HermitianCrossing.lean](../SignedPencils/P04/HermitianCrossing.lean#L17)

B06 E1 obtains exactly these witnesses and proofs at lines 53–55 and passes them to `planeSpectralRatio_quadratic_center` at lines 64–68. Its public conclusion retains the discriminant and interval conclusions. The positivity, orthogonality and whole-line hypotheses used by the opening remain local to the proof. E2 retains the ordered right pair including the conjugation sign, and the actual chart data for every point of the elected interval. Its conclusion likewise omits the full election certificate. [PhysicalPlaneElection.lean](PhysicalPlaneElection.lean#L53) · [PhysicalRightElection.lean](PhysicalRightElection.lean#L19) · [SpectralCenter.lean](SpectralCenter.lean#L52)

For assembly, fix the physical sign and identify left-coordinate vectors with elements of the dual of the reference cokernel complement using the chosen target basis. Eliminate the original frame existential once. Pass its same $a,c_0,c_1$ and proofs to both `exists_elected_full_operator_opening` and `planeSpectralRatio_quadratic_center`. Use the same ordered $b_1,d$, where $d=b_2$ or $d=-b_2$, to form both complex tables. Separate existential choices do not provide an equality identifying their frames.

## Read the actual lifted columns

In `ElectedOperatorOpening.lean`, the reference operator is $B:S\to W$, the varying operator is $C(x)$, and $C(0)=B$. It requires joint smoothness of $C$ near zero, analyticity of the Schur matrix there, and a surjective differential in the supplied kernel and cokernel bases. Its remaining frame inputs include independence of the right pair, symmetry of the real form, alternation of the third reading and the positivity, orthogonality and whole-line readings above. The theorem returns one `ψ : ℝ × ℝ → E` with `ψ (0,t) = 0`. Near each $(0,t_0)$, it gives joint smoothness of these specific lifted frames for $p=(u,t)$.

```lean
right p ν := rankQKernelGraph B (C (ψ p)) (b ν)
left p j := (electedSchurRows a c₀ c₁ p.2 j).comp
  (schurTargetReduction B (C (ψ p)))
```

The lifted right vectors lie in the actual kernel and project to $b_\nu$. Each lifted left row kills the actual range and restricts to the elected row on the fixed complement. For $u\ne0$, the full operator has kernel dimension two and the angular velocity is nonzero. On $u=0$, `schur_frame_lifts_at_reference` identifies the right lift with the kernel inclusion and the left reduction with orthogonal projection onto the cokernel complement.

To pass these frames to H15, evaluate the position and covector in the **same material chart**. Let $Q_j(p)$ be the physical stress represented by the lifted left row, $r_\nu(p)$ the lifted right vector, and $e_{p,\nu}$ the physical normal solving the reading equation for that vector and direction. In material basis direction $k_i$, the four real matrix evaluations needed by H15 have entries

$$
 X_\nu(p)_{ij}=(Q_j(p)\,r_\nu(p))_i,
 \qquad
 F_\nu(p)_{ij}
 =\langle e_{p,\nu},(D_{k_i}\widehat B)_p Q_j(p)\rangle .
$$

Here $\widehat B$ is the complete divided shape from the physical derivative formula. The full-operator opening supplies smooth lifted rows and vectors. To deduce smoothness of these four evaluations one still needs their physical identifications and the joint regularity of the readings on those rows and vectors. Smooth continuous-linear evaluations compose by `ContDiffAt.clm_apply`, and entrywise smoothness gives matrix smoothness. A pointwise unique normal or smoothness of the Schur block alone supplies insufficient data for this step.

For the central match, use `ψ (0,s) = 0` and the reference lift formulas. In the original material basis, the two readings at the reference operator must give the same large tables $X_0,F_0$ used in the sign election. Real linearity in the left row and `physicalRightColumns_restrictPhysicalLeftPair` then give $X_0 C_s,F_0 C_s$, with `C s := realPairColumns a (c₀ + s • c₁)`. This establishes the required two-sided germ at the interior time $t_0$. With the certificate retained from the single original frame election, call `planeSpectralRatio_quadratic_center` on that frame to obtain its target, derivative floor and block data. Use `phaseRowGram_realPair_eq_block`, `phaseCompatibilityMatrix_realPair_eq_zero_iff` and `physicalCompatibility_simple_root` with the actual column restrictions to obtain the same frame’s positive Gram, imaginary $(0,1)$ entry equal to $t_0>0$ and zero-only chart. E2 demonstrates this assembly. A separate call to its existential conclusion would select a frame without an identification with the opening. [PhysicalLeftRestriction.lean](PhysicalLeftRestriction.lean#L25) · [PhysicalRightElection.lean](PhysicalRightElection.lean#L19)

If physical readings are supplied only on the actual right plane, H15 can use `W := Fin 2 → ℝ` as the coefficient space of this ordered frame. For each of the two physical matrix families $M_\nu(p)$ use `Fintype.linearCombination ℝ (fun ν => M ν p)` and the fixed vectors `Pi.single ν 1`. Mathlib's `Fintype.linearCombination_apply_single` recovers each actual evaluation. The remaining producer is the geometric identification and regularity of the four readings above. The original team owns the opening and frame constructions. A later B06 consumer can use their published declarations once the representation inputs are available.
