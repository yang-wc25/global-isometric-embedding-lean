# Independent checks for the original material kernel comparison

The planned reader covers the comparison in TeX 1538–1546 up to the identification of the moving kernel with the pullback of the material kernel at one fixed pulse and one fixed angle. Its scope is four production modules, twelve public declarations and three independent consumer theorems. The first five published packets account for 146 earlier native axiom queries.

## Production declarations

All names in this table have prefix `CriticalEmbedding.NewBatch05.`. A declaration in the table enters the verified count only after a strict producer success and an independent native import. The first three modules already have successful producer receipts. At the planning checkpoint UT24 attempts 01 and 02 both exited 1. The public name and contract for UT24 are fixed here.

| Node and module | Public names | Producer evidence at planning |
|---|---|---|
| UT21, `IteratedMaterialKernelPullback` | `iteratedMaterialKernelPullback_param_contMDiff_iff`, `iteratedMaterialKernelPullbackDiffeomorph`, `iteratedMaterialKernelPullbackDiffeomorph_apply`, `iteratedMaterialKernelPullbackDiffeomorph_symm_apply` | Source SHA-256 `5ab31824971661c13d0efbe64c86ff26d957e60a7097e3336d0ad683d0e86364`, producer and import in `IteratedMaterialKernelPullback-receipt-01.json` |
| UT22, `FixedMaterialKernelComparison` | `exists_fixed_material_kernel_comparison` | Source SHA-256 `6a93cc3acdea687e4a643a2453c3a5c0df5e68f4459801486e13063f593dc460`, producer and import in `FixedMaterialKernelComparison-receipt-04.json` |
| UT23, `MaterialOrderTransport` | `materialOrderAmbientDiffeomorph`, `materialOrderAmbientDiffeomorph_apply`, `materialOrderAmbientDiffeomorph_symm_apply`, `materialOrderKernelDiffeomorph`, `materialOrderKernelDiffeomorph_apply`, `materialOrderKernelDiffeomorph_symm_apply` | Source SHA-256 `062aaba023d67487a757bbe8711e82b8eb374e4f6537c64a2cff6c9471cbc488`, `material-order-06.json` |
| UT24, `OriginalMaterialKernelComparison` | `exists_original_material_kernel_comparison` | Collect the first strict success, accurate source hash and native axiom closure when available |

## Consumer contracts

The three planned public names have prefix `CriticalEmbedding.NewBatch05.ChecksMaterialComparison.`. A kernel element carries its actual ambient vector and a proof that its row vanishes. The finite-dimensional kernel model in each total space is `EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))`. Each native kernel uses its Euclidean-model prebundle topology. Each pullback uses the topology induced by the indicated smooth map.

### 1. `iterated_material_kernel_curve_iff_ambient`

Take UT21's general smooth maps $s:B\to X$ and $p:X\to M$, its smooth fiberwise onto row $L_m:V_m\to W$, and the actual smooth vector bundle $V\to M$. Write $N_x=\ker L_{p(x)}$ for the native Euclidean-model kernel of the row on $p^*V$. Given a charted parameter space $Y$ with model $J$ and an arbitrary map $u:Y\to\operatorname{Tot}(s^*N)$, put $b_y=\operatorname{proj}(u(y))$. Let $v_y$ be the underlying vector of $u(y)$ in $V_{p(s(b_y))}$. Prove the equivalence

$$
u\text{ is smooth}
\quad\Longleftrightarrow\quad
(y\mapsto b_y)\text{ is smooth and }(y\mapsto(p(s(b_y)),v_y))\text{ is smooth into }\operatorname{Tot}(V).
$$

The proof uses the UT21 test with target $(p\circ s)^*(\ker L)$, then `contMDiff_into_pullback_iff` for $p\circ s$, then `euclideanKernel_param_contMDiff_iff` for $L$ over $M$. Each transition retains the same vector $v_y$. The reverse implication checks that the two observable smooth maps suffice, including the base motion through $B$. The contract allows arbitrary nonconstant $p,s,u$.

### 2. `material_order_commutes_with_kernel_inclusion`

Use UT23's independently charted $M,D,\Theta$, their independent corner models, actual smooth bundle $V$, and smooth onto row $H_{((m,d),\theta)}$. Set $Z=(M\times D)\times\Theta$, $B=(M\times\Theta)\times D$ and $\sigma((m,d),\theta)=((m,\theta),d)$. Write $i_Z$ and $i_B$ for the maps that forget the kernel membership proof into their respective ambient total spaces. The latter ambient is the twice-pulled $s^*(p^*V)$, where $s:B\to M\times\Theta$ and $p:M\times\Theta\to M$ are the first projections. Write $T_K$ and $T_V$ for UT23's kernel and ambient diffeomorphisms. Prove both typed equalities

$$
i_B(T_K u)=T_V(i_Z u),\qquad i_Z(T_K^{-1}v)=T_V^{-1}(i_B v)
$$

for all source points $u$ and target points $v$. The first equality is between actual ambient points over $\sigma(\operatorname{proj}u)$. The second is over $\sigma^{-1}(\operatorname{proj}v)$. Both sides carry the original ambient vector after subtype coercion. Compose the forward and inverse application formulas of both public maps. The two independently quantified pulse and angle models allow a cornered pulse and a boundaryless angle.

### 3. `original_material_curves_and_reading`

Take UT24's original-parameter data. The base $M$ and angular space $\Theta$ are compact Hausdorff smooth manifolds modeled on finite-dimensional boundaryless $G_M,G_\Theta$. The pulse is the actual closed unit interval with model `𝓡∂ 1`. Let $V\to M$ have the given finite-dimensional inner-product model $F$, smooth vector-bundle atlas and independently supplied smooth metric $g$. The row $H_{((m,d),\theta)}:V_m\to\mathbb R^q$ is smooth in the original Hom total space and onto in every fiber. Fix the **same** $d_0,\theta_0$ throughout. Assume the producer's strict bound $\dim G_M+\dim G_\Theta<\dim F-q$. Set $K_z=\ker H_z$, $K^0_m=\ker H_{((m,d_0),\theta_0)}$ and $p_Z((m,d),\theta)=m$.

From one invocation of UT24 choose $S_z:K_z\simeq_L K^0_{p_Z(z)}$ and $\Psi:\operatorname{Tot}(K)\simeq_{C^\infty}\operatorname{Tot}(p_Z^*K^0)$ **before** quantifying over curves or readings. Keep both pointwise equations for these witnesses. For all real-parameter curves $c(t)=(z(t),v(t))$ smooth into the original moving kernel and $a(t)=(z'(t),w(t))$ smooth into $p_Z^*K^0$, prove the following conclusions.

- The curve $t\mapsto(z(t),S_{z(t)}v(t))$ is smooth into $p_Z^*K^0$, with value $\Psi(c(t))$ for each $t$.
- The curve $t\mapsto(z'(t),S_{z'(t)}^{-1}w(t))$ is smooth into the original kernel, with value $\Psi^{-1}(a(t))$ for each $t$.
- For every given smooth scalar observable $r:\operatorname{Tot}(K^0)\to\mathbb R$, the material reading $t\mapsto r(p_Z(z(t)),S_{z(t)}v(t))$ is smooth. Its pointwise value equals $r(\operatorname{Pullback.lift}_{p_Z}(\Psi(c(t))))$. Applying the same reading after the inverse and forward transports of $a(t)$ returns $r(p_Z(z'(t)),w(t))$.

The proof uses the two evaluation equations, composition with the forward and inverse smooth maps, the material pullback lift smoothness criterion, and $S_z(S_z^{-1}w)=w$. The observable may be any smooth scalar function, including zero. One selection of $S,\Psi$ serves both curves and all observables.

## Dependencies and verification order

| Output | Immediate mathematical inputs |
|---|---|
| UT21 | UT20 material-kernel pullback test, the two pullback base maps and the pullback total-space smoothness test |
| UT22 | UT17 fixed-mark and moving rows, UT19's one smoothed comparison, UT21's change from the intermediate native kernel to the material target |
| UT23 | UT17 moving row, UT20 pullback composition, smooth change of base order and actual kernel inclusion criteria |
| UT24 | UT22 once on the reordered cylinder, UT23 on the moving kernel and fixed material ambient, UT20 to flatten the fixed ambient pullback |
| Consumers 1, 2, 3 | UT21 plus the original ambient criterion; both halves of UT23; UT24 plus smoothness of the material pullback lift, respectively |

At $q=0$, the original comparison still asks for its declared strict dimension bound. A material point is never selected from an empty $M$. The original comparison does take an angular mark as input. Separate smooth models for $D,\Theta$ in consumer 2 and the actual interval corner model in consumer 3 must survive elaboration. The two changes of base order keep the physical vector; the intervening selected map $S_z$ can change it. Smooth dependence is used through the stated total-space diffeomorphism.

After all four producers have succeeded, compile the single independent reader with warnings as errors. Pin the four sources, their four compiled objects and the reader before and after the process. Record the native `#print axioms` results for exactly these twelve producer names and the three consumer names. Accept the empty closure or a subset of `propext`, `Classical.choice`, `Quot.sound`, storing each actual list. Keep each failed strict attempt with its raw diagnostic and exact source when the reader is implemented. The root agent owns the separate integration build and publication.

The manuscript still requires a smooth fiberwise surjection $W_{00}\to E$ and subsequent geometric and approximation steps. This packet isolates the comparison needed before those steps. The separate Hom-evaluation work and the global embedding theorem have no queries in this reader.
