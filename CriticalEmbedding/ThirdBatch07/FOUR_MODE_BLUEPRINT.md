# C07.H7Cross.R3: the genuine four-mode residual primitive at its native angle

Status: one exact public interface and its dependency refinement, independently reviewed before any proof body. This is a specialization of existing periodic-field estimates, not a new general estimate. It remains in the original ThirdBatch07 claim and does not transfer the Installation owner’s geometric work.

Root refreshed main `813cf55a0c8a4289b81bda547e69b43043448424` and the complete six-commit, 154-file delta after `65a491cb`; no C07 file, existing imported source, root control, or dependency pin changed. The initial 601 comments and both complete deltas (35 and 14, each with one overlapping boundary comment) were read through Issue comment 7461098317. New third-batch claims do not duplicate this actual four-vector producer. The reuse and independent agents additionally read the existing residual, character, and circle-profile interfaces by full mathematical statement.

The module `CriticalEmbedding.ThirdBatch07.FourModeResidualJets` imports `CriticalEmbedding.Installation.FourierMeanDebit`, `CriticalEmbedding.Installation.PeriodicNativeJets`, and `CriticalEmbedding.Installation.NativeAccelerationJets`. The frozen interface contains one public declaration. It takes the four actual acceleration vectors in a fixed local residual model `F = EuclideanSpace ℝ (Fin d)`. The source coordinates are `D = EuclideanSpace ℝ (Fin n)`. The open namespaces for the head are `CriticalEmbedding.Installation`, `CriticalEmbedding.Installation.NativeAccelerationJets` and `CriticalEmbedding.Installation.DonorGramJets`.

```lean
import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.PeriodicNativeJets
import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.ThirdBatch07.FourModeResidualJets
variable {n d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)

theorem exists_fourModePrimitive_native_jetBudget
    (J : ℕ) (R : ℝ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (c : D) (s r : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (r : ℝ) →
      ∀ (O S : Set D) (u : D → (Fin 2 → F) × (Fin 2 → F)),
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      ContDiffOn ℝ ∞ u Ω →
      WeightedJetBound (J + 1) r ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ angle : ℝ, JetBudget (J + 1) nativeScale O S
        (fun y =>
          let v := u (c + (s : ℝ) • y)
          harmonicPrimitive (Finset.univ : Finset (Fin 2))
            (fun i : Fin 2 => (i.val : ℤ) + 1) v.1 v.2
            (angle + nativePhase φ c s y)) H
```

1. Take the actual two-mode vector profile on the coefficient product and one real angular variable. Use `harmonicPrimitive` with the rows 1 and 2. Its cosine and sine factors in the displacement are respectively multiplied by −1 and −1/4 at those two rows. Joint smoothness follows by expanding the finite sum of fixed real trigonometric functions multiplying the actual vector coordinate projections. `fourModePrimitive_debit` gives the shared period `2π` at every coefficient tuple. Both declarations are in `FourierMeanDebit.lean`, Git blob `9fd1edcd504823fe47f61255fdf2e71530e31ff2`.
2. On the coefficient product take the closed ball of radius `R` about zero. Finite dimension makes this ball compact, and the order-zero part of the physical weighted jet bound places all observed coefficient values in this ball. Call `PeriodicNativeJets.exists_native_field_ceiling` exactly once at grade `J+1`; it yields the finite order price `H` for this actual vector reading. Its source is `PeriodicNativeJets.lean`, blob `c1eb93cee850d498274d42594f765a752d8206fa`.
3. Pull the smooth physical coefficient function and the fixed smooth phase potential back to `O` by the affine coordinate map. Add the chosen real offset to the native phase. Compose with the joint smooth primitive to supply the regularity part of `JetBudget`. The preceding estimate supplies its native-scale weighted bound on `S`. The result feeds the `hR` argument of `masked_transport_cross_divided_tensor_jets` with the very same residual profile.

The elected physical potential `φ` is fixed before the uniform price. Arbitrary smooth potentials have no common derivative bound. The price precedes the chart center, the two widths, the actual varying raw coefficient field within its paid class, and the angle offset. There is no boundedness hypothesis on the value of the phase. Each residual label carries one elected scalar character. The genuine read is identified by `TerminalFourierData.physical_residual_character` in `FourPartMean.lean`, blob `14b4fc735c03d6ac3cafd7620d9a7babedc42eea`, or `physicalIntegerCharacter_eq_nativePhase` in `NativeCharacterJets.lean`, blob `2237e6f3386ad5fef26cfabfcb8cf46b57fe66c7`. The integer election and separation are already in `ElectedHarmonics.lean`, blob `3e5d06f1a23907ce38bc565e22a6b7b8c1d6b0fd`.

The local geometric owner still supplies the actual raw four acceleration vectors in one trivialization, their slow material jet prices through `J+1`, and the identification of the sampled residual with this same native reading. The candidate adds no prescribed metric or frame assumption to the global statement. The cached 601 original Issue entries and 35 later comments through 7460678379 contain no same public signature; no same four-mode native-jet file occurs in the read main tree. The newer 14-comment delta was checked before adoption; a later publication still uses the actual current main with expected_sha and force=false.

## Comparison with neighboring native estimates

* `NativeResidualJets.lean` at `04e1609bd8762885ddbf7902c9fbc920ee5e878a` proves `exists_finite_initialSlowDefect_radius` for the original metric discrepancy in coordinates and the rescaled initial position. It chooses a small radius to bound positive derivatives of that slow tensor. No terminal angular acceleration field occurs in its statement.
* `NativeCharacterJets.lean` at `2237e6f3386ad5fef26cfabfcb8cf46b57fe66c7` gives `exists_native_torusFourier_jet_bound` with constant real amplitudes per row and arbitrary true torus translations. Its character identity can identify a residual's phase. A position-dependent tuple of four vector-valued amplitudes has additional material derivatives.
* `NativeCircleProfilePrice.lean` at `f0a1730c2b8e01976aaef0452a0ad70be93c32f1` proves `exists_unit_circle_jets` for a scalar amplitude and two variable physical vector columns at one frequency. It requires the full open observation domain to map into a compact physical phase set and requires each raw weighted estimate on that same open domain. If these stronger data are available, one could combine a first-frequency and a second-frequency circle, rotate the columns for an angle offset, and apply the factors 1 and 1/4. On an arbitrary observation set with no interior this theorem cannot be applied directly to the paid data. The present reading uses the existing general periodic vector ceiling on the actual observation set. Its only prospective new content is the evaluation of that estimate on the original four-vector primitive and assembly of the exact budget consumed by the transported residual.

## Acceptance and precise remaining inputs

The same actual coefficient field and native phase appear in both the regularity and derivative-bound parts of JetBudget. The observed set S need not have interior; its physical image lies in K. O is used only for regularity and maps into the open physical domain. No containment of the whole observation buffer in K, bound on the phase values, or common constant for all unrestricted phase potentials is asserted. In later consumers the actual geometry must separately supply S ⊆ O and the common-buffer support hypotheses they require.

The three-agent review is static. This blueprint must be published and fully read back before implementation; no body, Lean acceptance, or axiom result exists for R3 at this freeze. Native and independent complete-signature checks will use the existing shared lock, and all new files remain inside CriticalEmbedding/ThirdBatch07. The local four-vector field, its paid physical derivatives, masks, actual normal transport, and same-map Fourier character still must come from the original elected construction. Full H7 and Theorem 1 remain open.
