# B02 continuation: existing-library immersion API adapters

This graph was fixed before writing the continuation proofs. It adds only
the missing adapters between existing, pinned constructions. Original
Reference L30–L35 retains its finite-corrugation construction. No public DAG,
root import, Lake configuration, or original claimed path is changed here.

## Interfaces and ownership

| Node | Exact interface | Dependencies | Exclusive implementation |
| --- | --- | --- | --- |
| B02.HB1 | Given `A : ∀ x, TangentSpace I x →L[ℝ] F` with smooth total evaluation `fun z : TangentBundle I M => A z.proj z.2`, construct `ContMDiffSection I (E →L[ℝ] F) ∞ (fun x => TangentSpace I x →L[ℝ] F)` whose function is exactly `A`. | Phase1.contMDiffAt_bundleHom_of_frame_evaluations; Phase1.contMDiffAt_inverse_frame_vector; trivial target bundle | TangentHomSection.lean / reuse_bridge |
| B02.HB2a | Define `fullInjectiveJetRelation : RelMfld I M 𝓘(ℝ,F) F` by `Function.Injective σ.2`; prove it is open. | Existing OneJetBundle charts; ContinuousLinearMap.isOpen_injective | FullImmersionRelation.lean / proof |
| B02.HB2b | Prove that same relation is ample when `Module.finrank ℝ E < Module.finrank ℝ F`. | DualPair.injective_update_iff; framedPartial_kernelImage_codim; AmpleSet.of_one_lt_codim | FullImmersionRelation.lean / proof |
| B02.HB3a | For the same smooth `A` with every fiber injective, construct an actual `FormalSol` from `smoothHom_zeroJet`; its derivative component is that same `A` through the existing target tangent identification. | HB1; HB2; GlobalEmbedding.Paper.smoothHom_zeroJet | ImmersionAdapter.lean / root |
| B02.HB3b | Apply `openAmpleMap_exists_smooth_solution` to return `∃ u : M → F, ContMDiff I 𝓘(ℝ,F) ∞ u ∧ ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,F) u x)`. | HB3a; HB2; pinned export's genuine open-ample maps theorem | ImmersionAdapter.lean / root |
| B02.HB4 | Connect the existing B02 normal-fields consumer without changing its missing inputs. Obtain an actual horizontal immersion and its actual scaled short map for any independently supplied positive metric. | HB1–HB3; NormalImmersionCancellation; Reference.exists_scaled_short_immersion | NormalImmersionAdapter.lean; Checks/ImmersionAdapterAxioms.lean; adapter audit / independent_audit |
| B02.HB5 | Given the same smooth tangent monomorphism into `E (2*n-1)`, derive the exact existing strictly-short critical embedding conclusion for any given `Reference.Draft.Metric`, including its quarter-metric reserve and both actual height margins. | HB3; Reference.exists_strictly_short_critical_embedding_of_horizontalStart | CriticalSeedAdapter.lean / proof |

HB1 uses a finite-dimensional real source model `E`, an arbitrary real
normed target `F`, a smooth source manifold, and an arbitrary real model with
corners `I`. It requires neither compactness nor a Hausdorff instance,
boundarylessness, a finite-dimensional target, an inner product, a global
frame, connectedness, orientation, or nonemptiness.

HB2 adds a finite-dimensional target for ampleness. HB3 uses the actual
existing provider assumptions: a boundaryless finite-dimensional source
model, a smooth Hausdorff sigma-compact source manifold, and a
finite-dimensional normed target. For the compact sources in the manuscript,
sigma-compactness is obtained from compactness; no geometric input is added.

## Reuse and semantic boundary

The exported `FramedPartialImmersionFormal` contains `smoothHom_zeroJet` and
`contMDiff_zeroJet_of_smoothHom`, which do not require a global frame. Its
separate `framedPartial_exists_of_smoothCoframe` does require one and cannot
be used to trivialize an arbitrary tangent bundle. The linear lemma
`framedPartial_kernelImage_codim` has no frame assumption despite its name.

All relations and jets use the single vendored
`GlobalEmbedding.External.SphereEversion` types already in the fixed export.
The unadapted upstream `SphereEversion.Global.Immersion` is a reuse reference,
not a new dependency or an extra copy of the h-principle proof.

The endpoint guarantees an actual immersion. It does **not** guarantee that
its differential equals the initial nonholonomic field or retains that
field's Gram form. The sufficient open-ample dimension condition is `n<a`;
at `a=2n−1` this follows from `2≤n`. The manuscript's own finite-corrugation
argument uses `a−n≥2`, hence `3≤n` at the same target dimension. This adapter
does not change that argument's statement or claim it has been formalized.

The two global actual normal fields consumed by the preceding B02 chain
remain unproved inputs. The prescribed metric theorem and all later
reference/installation/correction obligations remain open.

HB5 is a direct consumer of the already published reference seed. Its
dimension gate `7≤n` comes from that seed's coordinate inventory. It is not
an asserted threshold for Theorem 1. The height map is the independent one
constructed inside the existing reference theorem. The supplied tangent
monomorphism is not required to have the prescribed metric's Gram form;
the actual resulting immersion is scaled by the reference construction.

## Validation plan

Every new source is compiled under its full imports with
`-j1 -DwarningAsError=true`; the root alone owns the shared compile lock.
The independent audit lists actual public declarations for `#print axioms`.
No producer is counted complete before actual exit-zero receipts and
standard-axiom closure are recorded. The eight already verified OD sources
are frozen for the first publication; this continuation is a separate batch.
