# Build report for physical tensor placement and residual germs

At main `68ef0ec26210aa910fc44cb3f0dc6615144e8c1d`, Lean 4.35.0 completed the requested Lake build of `CriticalEmbedding.NewBatch09.Normal.PhysicalTensorChecks` and `CriticalEmbedding` in 3,229 jobs. Five fresh Lean invocations with `-j 1 -DwarningAsError=true` then passed. The resulting five public theorems place a full forcing tensor on the physical manifold and identify the exact exterior residual germ of a physical update. [Successful receipt](../Logs/physical-tensor-third/receipts.json) · [Independent audit](../PHYSICAL_TENSOR_AUDIT.md)

## Physical tensor and endpoint statements

| Public theorem | Verified result |
|---|---|
| [`chartSourceTensor_support_and_coordinates`](../Normal/PhysicalTensorSupport.lean) | In a maximal chart, reconstruct the material forcing in both actual tangent slots on the source and put the zero bilinear form in each exterior fiber. The nonzero carrier equals `a.symm '' (a.target ∩ Function.support W)`. Both the continuous Hom-bundle coordinates and the original bilinear correction interface read back the full form `W` on the true target. |
| [`chartSourceTensor_contMDiff_of_support_buffer`](../Normal/PhysicalTensorExtension.lean) | Suppose `W` is smooth on the chart target, `tsupport W ⊆ Q`, and `closure (a.symm '' Q) ⊆ a.source` in the physical space. The reconstructed section is globally smooth as a map into the bundle total space. Its closed carrier lies inside that physical closure and the source. The original correction interface still reads back `W` on the whole target. |
| [`originalResidual_eventuallyEq_of_physical_germ`](../Normal/PhysicalResidualGerms.lean) | If two physical maps agree near a point, the residual from the given metric minus the induced metric agrees in the actual tangent fibers near the same point. |
| [`chartHistoryTensor_eventuallyEq_of_physical_germ`](../Normal/PhysicalResidualGerms.lean) | A physical map germ gives equality of the full normalized residual coordinate germs at a true target point in any observing chart. Every real amplitude is allowed. |
| [`chartHistoryTensor_update_jets_off_tsupport`](../Normal/SupportedPhysicalResidual.lean) | At an observing-chart point whose physical preimage lies outside the topological support of the displacement, the actual endpoint `F + μ • N` and `F` have equal physical residual germs, equal coordinate residual germs, and equal iterated coordinate derivatives at every order. |

Forcing regularity is required only on the true material target. The physical closure hypothesis suffices for the zero extension. It does not require compactness of `Q`. Exterior residual equality uses the closed support of the actual increment, permits a different observing chart, and requires neither a smoothness hypothesis on the endpoint maps nor maximal-atlas membership of the observing chart. The relation between the incoming forcing and the incoming deficit, numerical error inside the support, and the iteration establishing Theorem 1 require further results. [Registered plan](../PHYSICAL_TENSOR_PLAN.md) · [Mathematical audit](../PHYSICAL_TENSOR_AUDIT.md)

## Build attempts and source repairs

The coordinator’s precommand helper archived all five source files before each runner’s first command, giving fifteen source copies and three runner snapshots across three attempts. The three runner copies have the same SHA-256, `fed398032144a7105c0ea37f04174c0957b120be4f8ff2f795dea3506449688f`. Each of eight process records checked the frozen 29 project inputs and three build controls before and after the command, with `source_unchanged = true`. The input baseline and each round's source revisions are identified below. [First runner](../Logs/physical-tensor-first/runner.py) · [Second runner](../Logs/physical-tensor-second/runner.py) · [Third runner](../Logs/physical-tensor-third/runner.py)

1. The first Lake process exited 1 in 30.18 seconds. The only errors came from `PhysicalTensorExtension.lean:32:18` and `:52:33`, where Lean parsed `IM.prod` as a qualified identifier. Parenthesizing the notation as `(IM).prod` supplied the intended product model. One token-level public-head repair affects the section smoothness conclusion. The four other registered theorem heads remain exact, and the product model, section, hypotheses and conclusion in the repaired head retain their specified mathematics. The support module also built with two deprecation warnings for `if_pos` and `if_neg`. Its two proof terms and one related term in the extension module now use `ite_eq_left` or `ite_eq_right`. The residual-germ modules built in this attempt. The checking target failed before any fresh strict process. [First raw log](../Logs/physical-tensor-first/lake.log) · [Registered syntax repair](../PHYSICAL_TENSOR_SYNTAX_REPAIR.md) · [Recorded substitutions](../Logs/physical-tensor-syntax-repair.json)

2. The second Lake process exited 1 in 28.85 seconds. The first anonymous regression in `PhysicalTensorChecks.lean:23:37` left the scalar field for `PiLp.proj` unspecified, so Lean could not synthesize subtraction on the two nested continuous linear maps. The repair gave the projection family its concrete type `Fin 2 → E 2 →L[ℝ] ℝ`. Two linter findings in the second regression were fixed by using `simp at hd` for the derivative contradiction and removing the unused `Real.inner_apply` simplification argument. All four producer files stayed byte-identical from the second to the third attempt. No fresh strict process ran in the second round. [Second raw log](../Logs/physical-tensor-second/lake.log) · [Earlier checks](../Logs/physical-tensor-second/sources/PhysicalTensorChecks.lean.txt) · [Final checks](../Normal/PhysicalTensorChecks.lean)

3. The third Lake process exited zero in 22.12 seconds. Separate strict processes accepted all four producer modules and the check module. All five strict logs are free of warnings. The four producer logs are empty, and the checks log records the five declaration types and ten kernel dependency queries. [Third raw Lake log](../Logs/physical-tensor-third/lake.log) · [Strict type and axiom output](../Logs/physical-tensor-third/strict-PhysicalTensorChecks.log)

Start times are UTC on 2026-12-05. Each receipt records the full executable and argument list.

| Attempt | Command | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---|---:|---:|---|
| first | [lake](../Logs/physical-tensor-first/lake.log) | 22:55:11.299 | 30.18 | 1 | `f6a987ab7020c2a3a491c1ef49ba331a7f741db7785e24729d19ceb6a47ab623` |
| second | [lake](../Logs/physical-tensor-second/lake.log) | 22:58:58.719 | 28.85 | 1 | `16337d945ad4cd355fe38d5bdbfdfed668c8f69e9c2d64647582101d4ee0e95a` |
| third | [lake](../Logs/physical-tensor-third/lake.log) | 23:01:30.650 | 22.12 | 0 | `46532a03bdd847af31b209af186c063335fd701acfcaf5b0565a0965c572be50` |
| third | [strict-PhysicalTensorSupport](../Logs/physical-tensor-third/strict-PhysicalTensorSupport.log) | 23:02:03.269 | 13.35 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-PhysicalTensorExtension](../Logs/physical-tensor-third/strict-PhysicalTensorExtension.log) | 23:02:16.622 | 9.97 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-PhysicalResidualGerms](../Logs/physical-tensor-third/strict-PhysicalResidualGerms.log) | 23:02:26.592 | 4.72 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-SupportedPhysicalResidual](../Logs/physical-tensor-third/strict-SupportedPhysicalResidual.log) | 23:02:31.317 | 4.25 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-PhysicalTensorChecks](../Logs/physical-tensor-third/strict-PhysicalTensorChecks.log) | 23:02:35.566 | 3.05 | 0 | `944653fe761791da042884421df27dc6903d2e1e02f860b5b19662f592be45a0` |

| Attempt | Source base on main | Receipt SHA-256 | Precommand snapshot index SHA-256 |
|---|---|---|---|
| first | `6c92a8c6bca8fa898948870f2af19b1ed4dad5ed` | [`ea486c5238cae9007f99ae6245de6f761ed5f9bb904efbfbe66f9ae4bf42aaf9`](../Logs/physical-tensor-first/receipts.json) | [`b74af322ce237485c3a5a9248f414085f83e5475b66345a1ffaa11811f6f9e3e`](../Logs/physical-tensor-first/source-snapshots.json) |
| second | `0b06e058328e53aabc22b5af213faf7aba4c6810` | [`9933427e53fee2ec1d53df2013b378eff90acb61516c6856672973145e1cac38`](../Logs/physical-tensor-second/receipts.json) | [`fef45d0d74b0d59b772c45d7fa6f8b0a21b86d3a2c345bfefe886bcf6cfe87a6`](../Logs/physical-tensor-second/source-snapshots.json) |
| third | `68ef0ec26210aa910fc44cb3f0dc6615144e8c1d` | [`19745b20577af6ef509621fcc4f69c0b51dd8086c1af1c23ed89e7d0804e8f6a`](../Logs/physical-tensor-third/receipts.json) | [`a87e0e673d4660aab0dd19c6ec22e51aa3dc70cd91a9da04ed0f8590554f4720`](../Logs/physical-tensor-third/source-snapshots.json) |

| Successful source | SHA-256 |
|---|---|
| [PhysicalTensorSupport.lean](../Normal/PhysicalTensorSupport.lean) | `2b42b8733075ced42a94c4de00ecabb3d69fbde2fe7353c243a1a2bd66fbcd7a` |
| [PhysicalTensorExtension.lean](../Normal/PhysicalTensorExtension.lean) | `292ff3407e68389edad0dcbb98812588bc03966ad6f1eab29ffe070c23f8139a` |
| [PhysicalResidualGerms.lean](../Normal/PhysicalResidualGerms.lean) | `6223e9f9b7f5159b8ab8962543158832efacc058fa58014bd8ff2471c38d7aab` |
| [SupportedPhysicalResidual.lean](../Normal/SupportedPhysicalResidual.lean) | `8bc466c070c9782524bab79cfff318d3e175052b3da6418c1441eb23b78879b5` |
| [PhysicalTensorChecks.lean](../Normal/PhysicalTensorChecks.lean) | `f064a03698ba5dc6569e17e96a73e8304d343fef9398a796e1765b5d6b7efe99` |

| Build control | SHA-256 for all three attempts |
|---|---|
| [lakefile.lean](../../../lakefile.lean) | `8d04ed1b2bbbbc8a9fd913fcab4e58d22273e3c2a83db4978ab2bfa18f1bfc82` |
| [lake-manifest.json](../../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [lean-toolchain](../../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

## Independent regressions and kernel checks

The first anonymous example constructs the alternating bilinear form `T u v = u₀v₁ − u₁v₀` on the Euclidean plane. It proves that every diagonal evaluation vanishes while the ordered coordinate basis pair evaluates to one and the reversed pair to minus one. The second example takes the identity increment on the real line at zero. Its value vanishes, its zero germ fails, and its actual differential changes the scalar residual on the unit tangent by minus one for every prescribed value `g`. [Regression proofs](../Normal/PhysicalTensorChecks.lean)

Both the successful Lake output and the final strict output report `propext`, `Classical.choice` and `Quot.sound` for all ten queries. Five queries concern the new public theorems above. The five reused declarations are `maximalTensorCoordinates_reconstruct_self`, `chartTensorField_eq_maximalCoordinates`, `maximalTensorReconstruct_contMDiffOn`, `Filter.EventuallyEq.mfderiv_eq`, and `notMem_tsupport_iff_eventuallyEq`. All five new types are printed with full arguments. [Strict kernel query output](../Logs/physical-tensor-third/strict-PhysicalTensorChecks.log) · [Independent validator](validate_physical_tensor.py)
