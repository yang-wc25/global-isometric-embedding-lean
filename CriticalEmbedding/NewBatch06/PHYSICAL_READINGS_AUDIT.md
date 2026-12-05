# Independent review of the physical reading matrices

## Fixed material

At one material mark, the angular covector, the two right covectors and the two left rows vary with the opening. The shape B̂, its material derivative Dshape and the stress metric are fixed. The stress Q is obtained by applying the inverse real Riesz map in the actual kernel of B̂ to the supplied left functional, then including that kernel in the stress space. Each position entry contracts Q against the corresponding right covector and evaluates one material coordinate. Each covector entry uses the prescribed row coefficient on Dshape evaluated on the same Q in that coordinate direction. Continuous-linear composition and evaluation give smoothness of the two position and two covector matrices wherever the specified primitive fields are jointly smooth.

The fixed-material regularity theorem accepts arbitrary fixed B̂ and Dshape of the indicated types. Identifying the formulas as the physical shape derivative requires Dshape to equal the actual material derivative, together with the corresponding right-null condition, surjective row and positive metric. The real Riesz map used to represent a left functional and the prescribed stress metric used to form the row coefficient have distinct roles.

## Central slice

The central theorem assumes that the angle, both right covectors and both left rows have the stated values on a neighborhood of the center. It computes the reference position and covector entries in the supplied Schur target basis. A left coordinate vector v represents the linear combination of the reference rows with coefficients v(k), even for a nonorthonormal target basis. Both readings are real-linear in that row. Consequently each real table restricts to the same ordered left pair, and right complexification commutes with this restriction for both tables.

The equalities hold as two-sided germs at the stated real center. Their right sides use the actual reference matrices defined in the conclusion. If the application supplies externally named reference tables or a particular opening, it still needs the identification with these tables and the three primitive central-frame germs for that opening. The theorem requires neither independence nor positivity of the frame and also permits an empty target basis.

## Moving material

The moving-material theorem uses a joint raw shape B(p,x) and evaluates it at the material point x=m(p) in one trivialization. The covector reading uses the partial derivative in the material variable x with p fixed. The proof applies `ContDiffAt.fderiv` to the joint shape at each graph point, obtaining smoothness of this derivative as p varies. The derivative of the composite p↦B(p,m(p)) generally contains an additional parameter contribution and is a different quantity.

On the open parameter set, smoothness of the given stress metric, positivity and pointwise surjectivity give smoothness of the canonical row right inverse by the original Phase 1 theorem. Finite-dimensionality of the stress model supplies its completeness. The inverse, the actual material derivative and the same prescribed ambient stress Q then produce the four smooth reading matrices. To interpret this supplied Q and the right covectors geometrically, the application still needs their fiber identifications, including the stress-kernel and right-null equations in this trivialization. The conclusion is valid on an empty open set as well.

## Individual compilation and archived contracts

The three public declarations matched the frozen plans byte for byte. The following source digests match the successful direct strict logs, including both their initial and final readings.

| Source | Declaration bytes | Declaration SHA-256 | Source SHA-256 | Successful strict run |
|---|---:|---|---|---|
| FixedMaterialReadings.lean | 1,458 | `52fb234e8f233c8b0b616151b9da187b159b709896ec83c621eead7ee53e0985` | `2c0a9243ec998efd60e81b42f8c05c9d585e5c8bae4eb68eb2438acff9425bb4` | [3.632 s](logs/attempts/20261205T204223.027916Z-FixedMaterialReadings.log) |
| FixedMaterialCentral.lean | 2,395 | `460601e609933ff960968d0cc246cdbd31a0e47130c84c794bf0b865189b3d1f` | `58e9816e0d8960ee61664b370e60b20338305b7fa17d5d16654cde5737f90aba` | [6.212 s](logs/attempts/20261205T204154.857303Z-FixedMaterialCentral.log) |
| MovingMaterialReadings.lean | 1,677 | `4b9300dc565bcd09f01501afaa87c4a585dc70e0580cf3e19e4df522df539cd5` | `c2e4e99cba1b1661f493bb27f6be9dc45be134b3c47d89c883953c3a38ef53b2` | [3.683 s](logs/attempts/20261205T204101.941566Z-MovingMaterialReadings.log) |

The individual histories retain two unsuccessful strict runs for each fixed-material module. The initial Lake build of the moving-material module exited 1 after 34.473 seconds. Its successful strict run used the same public declaration as the plan. [Fixed and moving declarations](PHYSICAL_READINGS_PLAN.md) · [Central declaration](CENTRAL_READINGS_PLAN.md) · [Initial moving-material build](logs/attempts/20261205T203759.627875Z-MovingMaterialReadings-lake-strict/result.json)

## Full verification

The version check, the explicit Lake build, the default Lake build and the fresh strict Lean check exited 0 in 0.068, 20.908, 1.927 and 2.177 seconds. Independent hashing of all four sources matched both sides of the build. The check module SHA-256 was `b45f949d5115849e678acd58b851a9699ab96de54893bfecebad18c324ef7308`.

The raw strict output contains one full signature and one axiom report for each of the following declarations. Each depends on exactly `propext`, `Classical.choice` and `Quot.sound`.

- `CriticalEmbedding.NewBatch06.eventually_contDiffAt_fixed_material_readings`
- `CriticalEmbedding.NewBatch06.fixedMaterial_central_readings_eq_reference_pair`
- `CriticalEmbedding.NewBatch06.contDiffOn_moving_material_readings`

The report SHA-256 is `5c8d46394c8951f32107b209834fb0889eaf317e7560bf42c0f5b0e796ce32c9`. The strict log SHA-256 is `f3bcbf14a75797bfeb39149d3bf6580eac2924a2ffd4c63b0e670df73499a6bd`. [Verification report](logs/20261205T204424.468109Z-physical-readings-prepublication/result.json) · [Fresh signatures and axioms](logs/20261205T204424.468109Z-physical-readings-prepublication/strict-axioms.log)
