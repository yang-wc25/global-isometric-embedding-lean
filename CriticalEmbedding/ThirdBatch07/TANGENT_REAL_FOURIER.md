# Encoding the two real covariant primitives in the R10 input

Fix one signed Fourier character on the original terminal table. In its chart let Φ(y)=c+s y, θ(y)=angle+φ(Φ(y))/s, and k(y)=Dφ(Φ(y)). NativePhaseJets.fderiv_nativePhase gives Dθ(y)=k(y), including when the fixed character is already an integer multiple of another character. Use that actual lifted φ as the R10 phase and use frequency one in the four-mode input. There is no division by the size of the material differential. Let L_z(ξ)=dualTangentLift (DF_old(z)) ξ be the real lift computed from the very same previous immersion, and let m be the actual mask (use m=1 if the covectors below already include it). Write a⊙b=(a⊗b+b⊗a)/2 as in TeX 25.

## Real signed data

Given real material covectors c₀,d₀, the desired fast linear strain is

    m [ (k⊙c₀) cos θ + (k⊙d₀) sin θ ].

Put the tangent packet in R10 with model fibre equal to the ambient real Euclidean target and T the identity. The u pair contains **accelerations**, not position coefficients. For each physical point z take the following Fin 2 table.

| physical slot | u.1 (cosine acceleration) | u.2 (sine acceleration) |
| --- | --- | --- |
| index 0, angular frequency 1 | +L_z(d₀(z))/2 | −L_z(c₀(z))/2 |
| index 1, angular frequency 2 | 0 | 0 |

FourierMeanDebit.harmonicPrimitive uses minus the acceleration divided by the frequency squared in both slots. Its harmonicPrimitiveVelocity uses minus the sine acceleration divided by the frequency in the cosine slot and plus the cosine acceleration divided by the frequency in the sine slot. Fin.sum_univ_two therefore gives, before the mask,

    Y    = [sin θ · L(c₀) − cos θ · L(d₀)] / 2
    Y'θ  = [cos θ · L(c₀) + sin θ · L(d₀)] / 2.

Here Y'θ denotes differentiation with the material point frozen. harmonicPrimitive_hasDerivAt supplies that angular derivative. The R10 rank-one fast operator is v ↦ m k(v) Y'θ. At z=Φ(y), fderiv_nativePosition identifies DP(y) with DF_old(z). dualTangentLift_pair or TangentPrimitive.coefficient_pair then gives ⟨DP(y)v,L_z(ξ)⟩ = ξ(v), using the actual first-jet lower reserve or injectivity. The two ordered products evaluate to

    m/2 [ (k(w)c₀(v)+k(v)c₀(w)) cos θ
         + (k(w)d₀(v)+k(v)d₀(w)) sin θ ].

This equals the desired form, on both off-diagonal and diagonal pairs. As simple sign tests, at θ=0 the angular velocity is +L(c₀)/2; at θ=π/2 it is +L(d₀)/2. If this mode cancels an existing debit, insert its already chosen signed covectors (negate both slots when the desired signed tensor is negated). For native increment μ²mY, divide the mixed linear strain by μ² exactly once. Under a physical-to-native position conversion the physical increment is s μ²(mY) in pulled-back variables and a recentering constant may be present; differentiating eliminates the constant. No residual μ or s multiplies the resulting displayed fast strain.

## Complex coefficient convention

Let v₊=a+i b denote the coefficient on the oriented positive mode, with a,b real covectors. The *entire signed conjugate pair* for the target form is

    (k⊙v₊) exp(iθ) + conjugate((k⊙v₊) exp(iθ))
      = (k⊙2a) cos θ + (k⊙(−2b)) sin θ.

Taking c₀=2a, d₀=−2b gives accelerations A₁=−L(b), B₁=−L(a), and Y=L(a)sin θ+L(b)cos θ. Indeed v₊exp(iθ)/(2i) plus its conjugate equals a sin θ+b cos θ before the real lift. If both characters carry their own signed differential, k₋=−k, the representative v₋=−conjugate(v₊) yields (k₋⊙v₋)=conjugate(k⊙v₊) and the negative primitive equals the conjugate of the positive one. This specifies a compatible representation; if the chosen negative-mode data come from a larger decomposition, check that they realize those tensor and covector identities. A convention that takes the real part of only the positive complex mode gives half of this real pair; in that convention c₀=a, d₀=−b, with the explicit 1/2 in the first table. Use exactly one convention after coinciding signed contributions have been combined. trigWave_eq_coefficient_sum combines duplicate labels of an already-real cosine/sine table; it does not choose the reality convention of an external complex table. No further public converter was found or is needed for this two-slot substitution.

## Physical width and regularity

Use Installation.TangentLift’s actual theorem exists_dualTangentLift_field_jet_bound (declared in namespace CriticalEmbedding.Installation). At input grade J+1 its quantifiers are: choose B,a,M,W, with a>0 and M,W nonnegative, then a nonnegative price exists before the open physical domain, actual first-frame/covector fields, and positive physical width ℓ. The theorem requires C∞ of the first-frame and covector fields on this open domain, inclusion of every first frame in firstJets B a there, and bounds ℓ^j‖D^jDF_old‖≤M and ℓ^j‖D^jξ‖≤W at every point of that domain for each j≤J+1. For DF_old this uses old-position derivatives through J+2, with the weight ℓ^j on the j-th first-frame derivative. This is stronger than the grade-J old differential budget used later in the final pairing. Raw previous-width prices may be bought at distinct r_D,r_c,r_d; choose ℓ=min(r_D,r_c,r_d), shrink the three weights by monotonicity, and apply the existing theorem to each covector field separately. The resulting two vector budgets produce the four-slot u by fixed linear inclusions and the factors ±1/2; a conservative coefficient bound is half the sum of the two lifted prices. The two zero slots introduce no cost. The mask retains its separate r_m. A constant identity transport has norm at most one (also for zero-dimensional fibres) and vanishing positive jets, so it may use ℓ as r_T. Then s/ℓ is the largest of the three source ratios. At a chosen target t ≥ 0, s ≤ tℓ bounds all three ratios by t; s ≤ ℓ by itself only bounds them by one. The independently priced mask also requires s/r_m ≤ t.

The old theorem prices all points of its chosen open physical window. A bound restricted to Φ(S) with no open buffer cannot be used as its whole-domain hypothesis. If only a smaller open buffer is controlled, apply the old theorem there and prove the regularity on Φ(O) that R10 separately requires; equality of the true masked tangent packet, phase and moving old dual lift must hold on O, or in neighborhoods of S together with O regularity. This distinction also applies to coefficients supported on elected good-copy buffers. All choices of actual field, signed table, μ² amplitude and chart remain with the original Installation and coefficient owners. This calculation concerns the independently specified R9 tangent, not its μ-scaled weak main packet.

Verified definitions and exact paths

| Source | Git blob |
| --- | --- |
| `CriticalEmbedding/Installation/FourierMeanDebit.lean` | `9fd1edcd504823fe47f61255fdf2e71530e31ff2` |
| `CriticalEmbedding/Installation/TangentLift.lean` | `432ad3fee4c30cb785c4eb317ce86c9f479ec823` |
| `CriticalEmbedding/Installation/TangentPrimitive.lean` | `feb7ca3ae510fea9316c65e2463a248034b3bc3d` |
| `CriticalEmbedding/Installation/NativePhaseJets.lean` | `f9d7c0c2965e8ea583ce806c849d056e0f6725d0` |
| `CriticalEmbedding/Installation/NativeResidual.lean` | `780e21b19e9b278da7e7bb15555e6c6503db21dd` |

TeX 25 defines the averaged symmetric product; TeX 2099–2107 gives the complex covariant primitive. Source blob c823daa54a9eac94ac2c2fc5926082c84ab415ab at manuscript commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d.

## Price of the two lifted real covectors in the R10 four-slot table

Let g=J+1, physical width ℓ>0, and let U_c and U_d be the lifts of the two material covectors through the same actual DF_old. The old lift estimate gives C∞ on an open physical buffer Ω and ℓ^j‖D^j U_c‖≤C_c, ℓ^j‖D^j U_d‖≤C_d there for j≤g. Take S_phys=Φ(S)⊆Ω or any smaller observation set. The R10 tuple admits the sharper price max(C_c,C_d)/2, and hence the previously quoted (C_c+C_d)/2 as well.

1. Define q = LinearIsometry.single ℝ (fun _ : Fin 2 => V) (0 : Fin 2). Its value at index 0 is its input; its value at index 1 is zero. It is an isometry for the ordinary sup norm on Fin 2 → V, including when V is trivial. The plain finite-function space in R10 is crucial here. This is not the Euclidean sum norm on the four coefficient slots.
2. Form the true fields X_d = q ∘ ((1/2 : ℝ) • U_d) and X_c = q ∘ ((−1/2 : ℝ) • U_c). JetBudget.const_smul uses |±1/2|, giving the component prices C_d/2 and C_c/2 at the same ℓ. For each x∈S_phys and j≤g use LinearIsometry.norm_iteratedFDeriv_comp_left on the smooth scaled field at x; the norm of its j-th derivative is exactly preserved by q. Regularity of the injected fields follows from the continuous linear map underlying q. Off-Ω control is unnecessary.
3. Set u(x)=(X_d(x),X_c(x)). ContDiffOn.prodMk gives joint regularity; iteratedFDeriv_prodMk and ContinuousMultilinearMap.opNorm_prod give the exact formula ‖D^j u(x)‖=max(‖D^j X_d(x)‖,‖D^j X_c(x)‖). Since ℓ^j≥0, mul_max_of_nonneg gives ℓ^j‖D^j u(x)‖≤max(C_d/2,C_c/2). This covers j=0 as well. Neither the number of slots nor Leibniz factors enter. The ordinary zero fillers already belong to the fixed isometry, so this construction introduces no extra input.
4. This is the actual u.1 = (L(d)/2,0) and u.2 = (−L(c)/2,0) acceleration table used in the preceding Fourier calculation. Its max bound is an upper budget, not necessarily the attained supremum on the observation set. To use separate previous widths for the first frame and covectors, first buy the two distinct old lifts at their common ℓ as in the companion note. Restrict those whole-buffer budgets only after the old theorem has been applied. The packing step is independent of center, phase, unit directions, μ and the later observation window.

No project-level conversion theorem is required. The input JetBudget is just the pair of a ContDiffOn assertion and WeightedJetBound. The pinned public ingredients and source line numbers follow.

| Source | Lines | Declarations | Git blob |
| --- | --- | --- | --- |
| `CriticalEmbedding/Installation/NativeAccelerationJets.lean` | 27, 86 | JetBudget; JetBudget.const_smul | `ee71b7160c7c263dea1551c6d3897382b15b3701` |
| `Mathlib/Analysis/Normed/Operator/NormedSpace.lean` | 388, 392 | LinearIsometry.single; ContinuousLinearMap.norm_single_le_one | `19553ae88106a7cc5dc04bed119a3704f01239ef` |
| `Mathlib/Analysis/Calculus/ContDiff/Basic.lean` | 298, 556, 580 | LinearIsometry.norm_iteratedFDeriv_comp_left; ContDiffOn.prodMk; iteratedFDeriv_prodMk | `45aa7155c8026f4898151b11e63f2a6c368d2155` |
| `Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean` | 541 | ContinuousMultilinearMap.opNorm_prod | `c72a086cfbd5a468c945c872de837040e5e6e4ae` |
| `Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean` | 448 | mul_max_of_nonneg | `0153dae3553339164b3c0cfbee1fcea9eb0580d6` |
| `Mathlib/Analysis/Normed/Group/Constructions.lean` | 237, 477 | Prod.norm_def; Pi.norm_single | `c235ae0a140a13bced3ce44a75290bebf3c251f7` |
| `CriticalEmbedding/Installation/TangentLift.lean` | 108 | exists_dualTangentLift_field_jet_bound | `432ad3fee4c30cb785c4eb317ce86c9f479ec823` |

Project dependency pins are mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and Lean 4.35.0. This is a source-level assembly of existing statements.
