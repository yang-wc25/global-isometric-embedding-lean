# R9’s two old-map strains and the original Installation inputs

Use P = old, p = pos, q = packetPosition L b Vd, and Y = tangent from R9. Let B(P,W) be NewBatch09.normalMixedTensor P W. Evaluating both curried forms at v,w gives ⟨DP v,DW w⟩ + ⟨DW v,DP w⟩. The two R9 toSesqForm.comp terms agree with this full form by extensionality, orderedGram_apply and real inner-product symmetry. On the open buffer, differentiability and linearity of the derivative on sums and constant multiples give

    (μ²)⁻¹ • oldMixed = μ⁻¹ • B(P,p) + (2*C)⁻¹ • (μ⁻¹ • B(P,q)) + B(P,Y).

The μ and C of R9 are positive. This uses one and the same derivative DP, and allows the constant from centering a physical position. R9 assumes differentiability of P and orthogonality between the two moving packets on overlapping supports. Interpreting a normal shape requires its own orthogonality to range DP.

## Normal part

NewBatch09.normalMixedTensor_eqOn_hessian gives B(P,N) = −2⟨N,D²P⟩ on O from open O, P of class C² there, differentiability of N there and N(y) orthogonal to range DP(y) throughout O. The projected version gives the same full form with nativeSecondFormArray P. For frames that are normal only on a buffered mask, prove that the actual masked vector is normal throughout O by its zero value away from the mask. Apply the theorem to the sum and expand its Hessian contraction linearly. Invoking finite_normal_strain_eqOn directly requires its displayed columns normal throughout its O. The tangent summand in the total Z generally prevents using a single normal-field identity on Z.

For a genuine finite normal frame and coefficients, finite_normal_strain_eqOn identifies μ⁻¹ B(P,∑ cᵢ Uᵢ) with −2∑ cᵢ rowᵢ; normalizedNormalShapeRow μ P U is the full projected shape row divided by μ. The whole-window finite_normal_strain_weightedJetBound costs 2^(J+1) ∑ CᵢRᵢ and requires both input budgets on all of O. For budgets supplied on S ⊆ O use finite_normal_strain_weighted_jet_le at each x ∈ S, or the open-set identity and JetBudget.smul/finite sum on S. The raw normalMixedTensor_jet_le requires P through k+2 and N through max(1,k). With already normalized row inputs finite_normal_strain_jet_le uses only old C², differentiable columns, coefficients through max(1,k), and normalized rows through k.

The divided strong term is −(1/C)∑ bⱼ rowⱼ. On the actual full-strength donor buffer, write rowⱼ = C dφⱼ ⊗ dφⱼ + Eⱼ. The modeled charge is −∑ bⱼ dφⱼ ⊗ dφⱼ and the error is −(1/C)∑ bⱼ Eⱼ. normalizedNormalShapeRow_apply_eq_dividedRowError gives the zero-model evaluation. The nonzero model follows by unfolding DonorJets.dividedRowError. physicalCharge_eq/physicalCharge_weightedJets implement the same algebra for the strong packet, adding the model charge and subtracting its quadratic Gram before division by μ². The weighted theorem needs old C^(J+2), C^J donor coefficients and columns, C^(J+1) phases, their indicated differentiability, neighborhood normality, scalar budgets for each coefficient and for rowError through J. In particular physicalCharge_weightedJets requires each bare donor column Uⱼ to be normal at every y ∈ O for every retained j, before masking. If the actual good-copy pieces supply that only near their supports, use the genuinely normal masked sum and the local model-row products on those neighborhoods, or furnish a normal extension with its derivative prices across O. Varying v,w with one common unit-slot bound and C^J of the full form on O allows NativeCircleTensor.norm_jet_of_unit_slots at nativeScale.

The useful geometric input is a C^J estimate for the preceding actual normalized second-form table minus its transported model on those same rows, of size O_C(e_old). This is the previous-stage input in TeX 2188–2206. The same estimate against the actual retained weak/master model treats the main charge. A receiving master’s modeled old-row interaction can be nonzero (TeX 2113–2120). A size bound on all of D²P cannot identify that leading interaction. Use the signed b’s with all coinciding Fourier coefficients already combined and the actual full-strength copy buffers.

## Tangent part

Installation.ParameterizedTangent.position_mixed_strain gives the two ordered terms of B(P,Yₐ) for the actual Yₐ = position P ξₐ Hₐ θₐ. Its angular contribution is (∂θHₐ)(dθₐ(v) ξₐ(w) + dθₐ(w) ξₐ(v)), plus the defined slowStrain. It requires old C², injective DP, differentiability of the true covector and phase, and differentiability of the joint profile at (y,θₐ(y)). TangentPrimitive.sinePosition_mixed_strain specializes to a sine profile. NewBatch08.tangentCovectorStrain_product gives the symmetrized tensor reading with a factor 1/2; tangentCovectorStrain_cutoff includes the actual cutoff derivative. Use the unaveraged pair when realizing the TeX covariant primitive.

NativeTangentConnection.slowStrain_of_divided_position estimates the sine slow term at derivative order zero in two unit slots from first-jet ellipticity, raw old-Hessian control and raw covector derivative. TangentProfileBudget.exists_physical_sine_gram_budget pays position and its higher quadratic interaction with the accumulated displacement. The finite Fourier table still needs matching angular derivatives, signed coefficients, and a C^J slow estimate from the actual material covector, masks, phase and old tangential Hessian/connection at their previous widths. A J+1 size bound on an abstract tangent does not prove the modeled cancellation or extract the small slow derivative. For plain B(P,Y) one can also estimate the full product DP,DY directly through J from C^(J+1) data, without obtaining that smallness.

## Consuming the result on one physical map

There is no independent same-old/full-Z theorem required. A local anonymous consumer can perform the extensional conversion, elementary fderiv splitting on O, and the μ,C field algebra above. The actual irreducible bridge is a geometric identification: the same chart representative of F_old up to constant translation, the same jointly transported weak/donor fields, and equality of the tangent with the sum of real covariant primitives lifted by DP itself (equality of derivative germs also suffices). Frame normality and signed identities must hold locally throughout the relevant buffer; equality only on S yields values, while jet transfer requires equality on O or neighborhoods of S and the requisite O regularity. A same-old statement built solely from R9 hypotheses would lack these data.

The positive sign of the tangent term and the donor minus sign matter in the signed Fourier payment. The original #3 incidence and #4 coefficient owners supply the elected signed identities and good-copy splitting. Original #7 Installation supplies these identifications on the fixed physical map, the prior model error, actual transport and uniform reserve. The constant for the pure C⁻² first-quadratic charge uses an unscaled donor coefficient budget chosen uniformly before C. The O_C(e_old) constants and other allowed C-dependent prices may be specialized after C. Any later free center/width still needs uniformity across the claimed buffer and earlier-stage hierarchy. Existing normal tensor theorems accept their input prices at a fixed μ, chart and fields; they do not choose such prices uniformly over future geometric data. No extra public node is needed for the algebra once the owners supply that evidence.

## Pinned declarations

Paths below start at the repository root. Each blob was recomputed from the full local file and matched against the original tree.

| Exact path | Git blob | Public declarations |
| --- | --- | --- |
| `CriticalEmbedding/NewBatch09/GramOperators.lean` | `451a84118134958ab7d790fb54b216c3888a8750` | orderedGram, orderedGram_apply, gram_prefix_expansion |
| `CriticalEmbedding/NewBatch09/Normal/NormalStrainJets.lean` | `1106f2defa6686c345c45b940c43181e6475993d` | normalMixedTensor, normalMixedTensor_eqOn_hessian, normalMixedTensor_jet_le, normalMixedTensor_weighted_jet_le |
| `CriticalEmbedding/NewBatch09/Normal/ProjectedNormalStrain.lean` | `c62c1a162f53cfa2207a78343de50d0b2cea523e` | normalMixedTensor_eqOn_projectedHessian, normalMixedTensor_projected_weighted_jet_le |
| `CriticalEmbedding/NewBatch09/Normal/FrameNormalStrain.lean` | `d3dbeb0ca4059845c0bba5f468bc47bb8c6b3f22` | finite_normal_strain_eqOn, finite_normal_strain_jet_le |
| `CriticalEmbedding/NewBatch09/Normal/FrameShapeRows.lean` | `965db55c6b1d37acd26812c3250e58b44fdaa566` | normalizedNormalShapeRow, normalizedNormalShapeRow_apply_eq_dividedRowError |
| `CriticalEmbedding/NewBatch09/Normal/WeightedFrameStrain.lean` | `c0dab67270ddc7f361f298c92a2a0ca477bcc320` | finite_normal_strain_weighted_jet_le, finite_normal_strain_weightedJetBound |
| `CriticalEmbedding/Installation/NormalStrain.lean` | `2eb28d55251017c8916909a13f93a99f0f0e5f41` | mixed_terms_hessian, metric_increment_finite_normal_sum |
| `CriticalEmbedding/Installation/DonorJets.lean` | `29e668e52f224b8ad4033e212ef099b828656be4` | rowError, dividedRowError, physicalCharge_eq, physicalCharge_weightedJets |
| `CriticalEmbedding/Installation/ParameterizedTangent.lean` | `730d0c0af75d3cfe9edf91e891741baa7d70b88d` | position_mixed_strain |
| `CriticalEmbedding/Installation/TangentPrimitive.lean` | `feb7ca3ae510fea9316c65e2463a248034b3bc3d` | sinePosition_mixed_strain |
| `CriticalEmbedding/Installation/NativeTangentConnection.lean` | `0ed5a2ce764793b252a3a63f2a09837cc3845b9c` | slowStrain_of_divided_position |
| `CriticalEmbedding/Installation/TangentProfileBudget.lean` | `75ffe4ac0d871e8872c637825c54df84a9f222fe` | exists_physical_sine_gram_budget |
| `CriticalEmbedding/Installation/NativeCircleTensor.lean` | `03ca5344b957f4e5020dc15469576db74f39078f` | norm_jet_of_unit_slots |
| `CriticalEmbedding/NewBatch08/TangentCovectorCutoff.lean` | `07839c63b51b54998bab61be6a883dbeeb2d26a5` | tangentCovectorStrain_product, tangentCovectorStrain_cutoff |
