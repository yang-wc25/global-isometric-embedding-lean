# MU1–4: the same generated field in the actual original-metric transfer

Preimplementation graph. These four Lean paths must remain absent until the
latest claims are read, the three direct agents review this graph, and the
coordinator registers it in Issue #1. All paths remain in NewBatch09/Normal.
No new public definition, generic metric-transfer theorem or Q04 producer is
claimed. The current seventh release e02599d contains SP/PB, not these nodes.

## Reused objects and the necessary edge

The original `Correction.Phase1.normalized_actual_metric_transfer` is owned
by original window 8. It already transfers the true induced metric from a
comparison map to the actual map and retains the historical cross term.
`Convergence.chartHistoryTensor` is the existing full two-slot coordinate
tensor of `(mu^2)^(-1) * originalResidual g F`; the original independently
specified smooth positive metric g and actual F are part of its definition.
Both declarations are consumed directly. No coordinate Gram expansion is
reproved, and no new residual definition selects its own metric.

SP produces global smoothness and the exact negative-forcing strain of the
same canonical finite displacement N from local rows, columns and forcing
with a genuine closed-support buffer. PB produces its complete self-Gram
budget. The new edge substitutes this very N into the existing actual metric
transfer and prices the resulting complete compensated tensor. The history
cross term remains in the displayed compensated expression.

Here `D := E n`, `V := E (criticalDim n)`, `Form := D →L[ℝ] D →L[ℝ] ℝ`,
`IM := 𝓘(ℝ,D)`. These are notation in the signatures, not new definitions.
The norm on Form remains the original nested continuous-linear-map norm.
The identity chart is `OpenPartialHomeomorph.refl D`. This is an actual
Euclidean material-domain result; global chart gluing on an arbitrary closed
M and the physical chart scale/Jacobians remain upstream.

## MU1 — original reuse/bridge agent

File `Normal/OriginalMetricUpdate.lean`, one public theorem:

```lean
theorem inImage_originalResidual_update_eq
    (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _))
    (μ : ℝ) (hμ : μ ≠ 0) (F Fbar Werr : D → V)
    (hF : ContDiff ℝ ∞ F) (hFbar : ContDiff ℝ ∞ Fbar)
    (hWerr : ContDiff ℝ ∞ Werr) (hdiff : F - Fbar = μ • Werr)
    (U : Fin q → D → V) (W : D → Form) {O : Set D}
    (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) O) (hW : ContDiffOn ℝ ∞ W O)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ Fbar (U i)) O)
    (hn : ∀ i, ∀ x ∈ O,
      U i x ∈ (LinearMap.range (fderiv ℝ Fbar x).toLinearMap)ᗮ)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ Fbar U x))
    (himage : ∀ x ∈ O,
      bilinearEntries n (W x) ∈ (normalRowEntryMap μ Fbar U x).range) :
    let N := inImageNormalDisplacement μ Fbar U W
    let e := OpenPartialHomeomorph.refl D
    (fun x => chartHistoryTensor g μ (F + μ • N) e x -
      chartHistoryTensor g μ F e x - W x + normalMixedTensor Werr N x) =
      (fun x => -orderedGram (fderiv ℝ N x) (fderiv ℝ N x))
```

Use SP2 for N's global C∞ and SP3 for its full negative-forcing strain.
Apply the original transfer at the actual point and the two original tangent
slots of the identity chart, as in the existing historyCoefficient_eq proof.
The existing native/chart metric and cross identifications recover the full
CLM tensor by extensionality. All scalar signs follow the original transfer.
No independent strain conclusion, global N regularity or final error table is
an input. The normalization genuinely requires μ≠0; the unscaled μ=0 identity
is a different possible result and is not claimed in this graph.

## MU2 — original proof agent

File `Normal/OriginalMetricUpdateBudget.lean`, one public theorem. It has
exactly the MU1 parameters through himage, followed by:

```lean
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {P : ℝ}
    (hP : JetBudget (J+1) δ Set.univ Set.univ
      (inImageNormalDisplacement μ Fbar U W) P) :
    let N := inImageNormalDisplacement μ Fbar U W
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ Set.univ Set.univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x + normalMixedTensor Werr N x)
      (2^J * (P / (δ : ℝ))^2)
```

Name: `inImage_originalResidual_update_jetBudget`. MU1 gives equality of
entire functions. Existing PB2 gives the full Gram budget from the genuine
position input hP. Negation preserves the price, by the original JetBudget
scalar operation or its directly reused derivative identity. No separate
budget on either original residual or the final remainder is assumed. No μ²
factor is inserted in this already divided residual formula.

## MU3 — root coordinator

File `Normal/FrameMetricUpdateBudget.lean`, one public theorem:

```lean
theorem inImage_frame_originalResidual_update_jetBudget
    (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _))
    (μ : ℝ) (hμ : μ ≠ 0) (F Fbar Werr : D → V)
    (hF : ContDiff ℝ ∞ F) (hFbar : ContDiff ℝ ∞ Fbar)
    (hWerr : ContDiff ℝ ∞ Werr) (hdiff : F - Fbar = μ • Werr)
    (frame : D → E q →L[ℝ] V) (strength : D → E q →L[ℝ] E q)
    (W : D → Form) {O : Set D} (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (a T KE KA : ℝ) (R : Fin q → ℝ)
    (ha : 0 < a)
    (hframe : ContDiffOn ℝ ∞ frame O)
    (hstrength : ContDiffOn ℝ ∞ strength O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hrow : ∀ i, ContDiffOn ℝ ∞
      (normalizedNormalShapeRow μ Fbar
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) O)
    (hn : ∀ i, ∀ x ∈ O, frame x (strength x (EuclideanSpace.single i 1)) ∈
      (LinearMap.range (fderiv ℝ Fbar x).toLinearMap)ᗮ)
    (hfloor : ∀ x ∈ O, ∀ v : E q, a * ‖v‖ ≤
      ‖normalRowSynthesis μ Fbar
        (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x v‖)
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈
      (normalRowEntryMap μ Fbar
        (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x).range)
    (hR : ∀ i, WeightedJetBound (J+1) δ O
      (normalizedNormalShapeRow μ Fbar
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) (R i))
    (hT : WeightedJetBound (J+1) δ O W T)
    (hE : WeightedJetBound (J+1) δ O frame KE)
    (hA : WeightedJetBound (J+1) δ O strength KA) :
    let N := inImageNormalDisplacement μ Fbar
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    let P := 2^(J+1) * (2^(J+1) * KE * KA) *
      halfCoefficientJetBudget (J+1) a (Real.sqrt (n : ℝ) * ∑ i, R i)
        (Real.sqrt (n : ℝ) * T)
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ Set.univ Set.univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x + normalMixedTensor Werr N x)
      (2^J * (P / (δ : ℝ))^2)
```

EN's original-norm lower bound and the zeroth grade of the actual entry-map
table produce its firstJets class internally. The same lower floor gives
injectivity. PB4 then produces the global position table, with EN's exact
sqrt(n) operator price. Actual smooth strengthened columns follow by CLM
evaluation from hframe/hstrength; MU2 consumes that exact N and its produced
position table. No numerical-class upper parameter B, coefficient table,
position table or output error table is supplied separately.

## MU4 — original independent auditor

File `Normal/OriginalMetricUpdateChecks.lean`; no new public definition.
Print all three complete types and actual kernel axiom closures, along with
the reused transfer, original chartHistoryTensor, and PB2 exports. Audit the
same g/F/Fbar/Werr/μ/U/W/N and both tensor slots. Anonymous checks should
detect removal of a historical cross term and the erroneous insertion of an
extra μ² factor in the already divided formula. Empty columns and dimension
zero remain permitted whenever the explicit geometry hypotheses hold.

## Graph and verification gates

`original transfer + original metric coordinates + SP -> MU1`;
`MU1 + PB2 + actual position table -> MU2`;
`actual frame/strength/shape/forcing/floor + EN + PB4 + MU2 -> MU3`;
`MU1–3 -> MU4`.

Only the root runs one finite shared-lock batch: actual Lake with the new
consumer and unchanged root, then four fresh warnings-as-errors Lean source
checks. Preserve every failure and exact original source/runner snapshot.
The auditor independently matches source/log hashes, signatures and public
query coverage. No candidate is labeled verified before that actual gate.
The globally prescribed manifold correction, Q04 orders, residual-to-zero,
embedding separation and unrestricted Theorem 1 remain unresolved upstream.
