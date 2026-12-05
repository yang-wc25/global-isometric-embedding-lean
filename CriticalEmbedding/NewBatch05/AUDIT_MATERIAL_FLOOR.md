# Independent audit of the extended material row and its uniform floor

The approved contract is `MATERIAL_FLOOR_PACKET_PLAN.md`, SHA-256 `e707a068c79a9c7919ead8eaad420985c37e9c63cf3c24e053709209541ff8e6`. The independent reader imports exactly three production modules and queries UT30 and one new consumer. These two queries bring the local independent total across nine packets to 177. Integration and publication are recorded separately by the coordinator.

## Which choices the theorem makes

| Choice | Data available when it is made | Conclusion |
|---|---|---|
| Material comparison $S$ and its total-space diffeomorphism $\Psi$ | The given held row $H$, its smoothness and surjectivity, both fixed marks $d_0,\theta_0$, the prescribed source metric $g$, and UT26's original rank inequality | A single $S_z$ and its inverse have smooth Hom sections. Both actions of the same $\Psi$ are identified pointwise with these fiber maps. This choice precedes every material row $R$. |
| Extension $A$ | $S_z$, the prescribed metric projection $P_z$ and a given material row $R$ | $T_z=R_{p(z)}\circ S_z$ and $A_z=T_z\circ P_z$ are literal definitions. The source metric fixes $P_z$ before $R$ is introduced. Both $T$ and $A$ are defined before the independent target metric $g_E$ is given. |
| Restricted adjoint $D$ | $H,A$, the pullback of $g$ and the given $g_E$ | One $D$ is selected on all fibers. It satisfies the physical pairing everywhere, before introducing regularity or surjectivity assumptions on $R$. |
| Single lower bound $\kappa>0$ | Smoothness and fiberwise surjectivity of the given $R$ | The same $A$ has a smooth ambient Hom section. On the actual kernel, $A_z(w)=R_{p(z)}(S_z w)$. The same $D$ satisfies the quantitative estimate for all $z\in (M\times I)\times\Theta$ and all target vectors. |

The source of the global floor is UT30 applied with compact parameter space $M\times I$ and compact mark space $\Theta$. Its held map is the original $H$ at the actual current pulse and angle. Its ambient map is the specifically defined $A$. The proof consumes the neighborhood-independent conclusion in the two given bilinear forms and retains the same $D$ and the same $\kappa$ throughout the public estimate.

## Physical fibers, metric and smoothness

Write $p((m,d),\theta)=m$. The fixed material row is $L_0(m)=H((m,d_0),\theta_0)$. The moving domain is the actual subtype $\ker H_z$, the fixed family is the actual subtype $\ker (L_0)_m$, and the target of $S$ is the latter family's native pullback. Both kernel total spaces use the original kernel prebundles re-expressed in their Euclidean models. Their vector-bundle smoothness instances follow locally from those prebundles. They introduce no theorem hypotheses. The pulse uses its closed-interval corners model.

The domain bundle keeps its original real normed fibers. Its pullback $V_Z$ and the target $E_Z$ keep their canonical pullback topologies and vector-bundle structures. The source metric $g_Z$ is the pullback of $g$ along $p$. Its bilinear evaluation at $z$ is definitionally the value of $g$ at $p(z)$ on the same physical fiber vectors. The actual underlying vector of $D_z y$ or a kernel element $w$ is selected with its subtype value. Thus the public pairing and lower bound evaluate the given $g$, with no identification with an older quotient norm. The target has finite-dimensional normed **model** $G$ as required by UT30; its fibers carry their given topological real-module structures. There is no independently supplied target fiber norm or target smooth-bundle hypothesis.

For a smooth onto $R$ the original `contMDiff_pullback_bundle_row` transports its Hom section to the fixed kernel and target pullbacks. `contMDiff_bundle_comp` composes that section with the Hom section of the already selected $S$. UT29 uses precisely the codomain restriction of `bundleMetricProjection gZ W H z` and supplies the smooth extension, the operator identity on the original kernel, and its restricted surjectivity. These facts discharge UT30's two continuous-Hom and pointwise double-surjectivity hypotheses. The theorem supplies conditional conclusions for each given $R$. Constructing the manuscript's reference epimorphism, exhibiting the held row with the assumed properties, and proving the global embedding remain separate requirements.

## Reproducible strict check

All three attempts used the pinned Lean 4.35 executable, one thread, warnings as errors and the common build lock. Each retained its exact input and complete combined output. The successful native run verified the seven input hashes before and after compilation.

| Verified input | Source SHA-256 | Imported object SHA-256 |
|---|---|---|
| OriginalMaterialKernelHom (UT26) | `98dcdabcdfd19e82e68bc1bf053abcf3cd194750564eed396e0f0eda7badff12` | `fad46d279f54255586817a794ac9a914033ed48d370feb27b0b682bd50c1c0ea` |
| MetricKernelExtension (UT29) | `4e596f4a01d7fa123b241e7279ae7c514ab854af49ab52693d3f7a662084f26c` | `230dce621493b919d580600e3703ad9273eb6d17a7846b2d6d8e896d66023a5f` |
| CompactMetricFloor (UT30) | `6fc72d3b399e1f6431d41bb52a19b786c38bccc219cad97455239499176c7148` | `66f4fcf3cf64b5c26d9c2fa918b4491c4e0e7b688e7626d16372c072165a3321` |
| Independent reader | `1e102f095a3564ec4ea8790df13f151a162e812763a6e96e5135a2eef058818d` | Produced object `33d60c89b6fdd22af77aaa6440c544dc7bfe05bfa3270960c92928ee3a4f1a56` |

| Attempt | Exit and elapsed seconds | Result |
|---|---|---|
| 01 | 1 in 30.071376 s | The expected-type coercion from the actual kernel subtype to the pullback fiber did not elaborate. The next attempt used the literal subtype value and gave the fixed projection a complete local type. |
| 02 | 1 in 40.046876 s | The Hom composition could not infer the moving kernel's smooth bundle structure. The proof already derived the native structures from their prebundles. The next attempt explicitly typed these two local instances at the moving and fixed kernel aliases. |
| 03 | 0 in 39.118858 s | Both exact public native queries passed on the whole reader. Each printed `propext`, `Classical.choice` and `Quot.sound`. |

The two native names are `CriticalEmbedding.NewBatch05.exists_compact_prescribed_metric_kernel_adjoint_floor` and `CriticalEmbedding.NewBatch05.ChecksMaterialFloor.original_material_extension_with_uniform_floor`. The successful raw output hash is `22a0344cc5e8e1ac831691d08125e6a1e55bbb1b355e793a9f7d6a7f5be7afaf`. The successful receipt hash is `117c47d7cddb17f404e6e4d8d2d8cbb7b429c965e79dd969dc4153c6f5eba162`.

| Attempt | Exact source snapshot | Complete raw output | Receipt |
|---|---|---|---|
| 01 | `verification/attempt-sources/ChecksMaterialFloor-01.lean` | `verification/checks-material-floor-independent-01.log` | `verification/checks-material-floor-independent-01.json` |
| 02 | `verification/attempt-sources/ChecksMaterialFloor-02.lean` | `verification/checks-material-floor-independent-02.log` | `verification/checks-material-floor-independent-02.json` |
| 03 | `verification/attempt-sources/ChecksMaterialFloor-03.lean` | `verification/checks-material-floor-independent-03.log` | `verification/checks-material-floor-independent-03.json` |
