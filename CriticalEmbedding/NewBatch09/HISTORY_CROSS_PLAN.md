# HC1–4: the actual uncompensated original residual and its supported history price

Preimplementation graph. All four listed Lean paths are absent when this
file is frozen. Issue-claim publication, latest-claim review and all three
independent reviews precede implementation. Only NewBatch09/Normal is claimed.
The preceding MU graph is separate and retains all its actual hypotheses.
No new public definition or generic coordinate transfer is introduced here.

## Reuse and exact mathematical need

MU gives a full tensor budget for
`D_g(F+mu*N) - D_g(F) - W + normalMixedTensor Werr N`, where the original
`Convergence.chartHistoryTensor` defines D_g and `F-Fbar=mu*Werr`.
The next consumer must pay the actual remaining history term before stating
an estimate on `D_g(F+mu*N) - D_g(F) - W`. The normalized defect has already
been divided by mu squared. Its remaining self-Gram price is V squared,
not mu squared times V squared.

The original `Correction.Phase1.weighted_physical_history_cross_jet_le` and
`Convergence.weighted_history_cross_jet` estimate fixed-direction scalar
observations. Here both operator slots and all orders through J remain in
the full original curried CLM norm. The underlying calculation directly
reuses the original `JetBudget.bilinear`, `JetBudget.add`, scalar operation,
`orderedGram` with norm at most one, Mathlib derivative-support theorems,
and SP's actual support inclusion. No scalar estimate is falsely promoted
to an operator estimate.

## HC1 — original reuse/bridge agent

File `Normal/SupportedHistoryCross.lean`, one public theorem. Here n and p
are arbitrary natural dimensions, including zero. S is any set; it need
not be open, closed, compact or nonempty. A history velocity table is only
required on S, which contains the actual closed support of N.

```lean
theorem normalMixedTensor_jetBudget_of_support
    (Werr N : E n → E p) {S : Set (E n)} (hNS : tsupport N ⊆ S)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {H K : ℝ}
    (hDerr : ContDiff ℝ J (fderiv ℝ Werr))
    (hHist : WeightedJetBound J δ S (fderiv ℝ Werr) H)
    (hDN : JetBudget J δ Set.univ S (fderiv ℝ N) K) :
    JetBudget J δ Set.univ Set.univ (normalMixedTensor Werr N)
      (2^J * (2 * H * K))
```

Form the two true ordered Gram terms on S with the existing bilinear bound,
then add them. Global regularity comes from hDerr and the regularity part of
hDN, not from openness of S. Outside tsupport N the actual derivative of N
vanishes locally. Thus the closed support of the whole mixed tensor is
contained in tsupport N; `support_iteratedFDeriv_subset` makes every order
zero outside S. This extends the same paid price to Set.univ. No normality,
position table for Werr, or global numerical history bound is assumed.

## Common material notation for HC2 and HC3

`D := E n`, `V := E (criticalDim n)`, `Form := D →L[ℝ] D →L[ℝ] ℝ`,
`IM := 𝓘(ℝ,D)`. Open the existing Installation, NativeAccelerationJets,
Convergence, Bundle, Manifold and Set namespaces as needed. These are
notation only. The tensor norm and identity chart are exactly those of MU.
The prescribed g is the actual independent smooth positive metric on this
Euclidean material domain. Global manifold gluing is still an upstream step.

## HC2 — original proof agent

File `Normal/OriginalMetricChangeBudget.lean`, one public theorem. The only
new numerical input is the real history-velocity table on tsupport W. The
position table is also needed only on tsupport W, and is an original
WeightedJetBound rather than a supplied global JetBudget.

```lean
theorem inImage_originalResidual_change_jetBudget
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
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ Fbar U x).range)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {P : ℝ}
    (hP : WeightedJetBound (J+1) δ (tsupport W)
      (inImageNormalDisplacement μ Fbar U W) P)
    (H : ℝ) (hHist : WeightedJetBound J δ (tsupport W) (fderiv ℝ Werr) H) :
    let N := inImageNormalDisplacement μ Fbar U W
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ univ univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x)
      (2^J * ((P / (δ : ℝ))^2 + 2 * H * (P / (δ : ℝ))))
```

SP2 produces global smoothness of the same canonical N; SP4 with the set
`tsupport W` extends its supplied position table at the same price P.
PB2 gives its full velocity price V=P/delta. MU2 supplies the compensated
residual price 2^J V^2. HC1 uses `tsupport N ⊆ tsupport W`, hWerr's actual
smooth derivative and the supplied support-only history table, to pay
2^J(2 H V). Subtract this actual mixed tensor using the original JetBudget
operations. Algebraically the resulting function is the same literal
uncompensated original-residual change displayed above.

## HC3 — root coordinator

File `Normal/FrameMetricChangeBudget.lean`, one public theorem. The original
frame/strength/row/forcing tables and real full-form floor still produce the
same position budget internally. Only the supported history table is added
to the MU3 geometric inputs; no desired error table or replacement map is
supplied.

```lean
theorem inImage_frame_originalResidual_change_jetBudget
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
    (hA : WeightedJetBound (J+1) δ O strength KA)
    (H : ℝ) (hHist : WeightedJetBound J δ (tsupport W) (fderiv ℝ Werr) H) :
    let N := inImageNormalDisplacement μ Fbar
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    let P := 2^(J+1) * (2^(J+1) * KE * KA) *
      halfCoefficientJetBudget (J+1) a (Real.sqrt (n : ℝ) * ∑ i, R i)
        (Real.sqrt (n : ℝ) * T)
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ Set.univ Set.univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x)
      (2^J * ((P / (δ : ℝ))^2 + 2 * H * (P / (δ : ℝ))))
```

EN and the actual row-table zero grade produce the true entry class and
injectivity. PB4 supplies the same canonical global position and velocity
tables, whose position bound restricts to tsupport W for HC2. Actual columns
are smooth by continuous-linear-map evaluation of hframe and hstrength.
Use the fixed original g, F, Fbar, Werr, mu, actual columns and W throughout.

## HC4 — original independent auditor

File `Normal/HistoryCrossChecks.lean`; no public definition. Print all three
complete types and actual axiom closures plus the original reused budget
and derivative-support operations. Audit that S is only an observation set,
that both Gram orders are present, that history is paid through grade J,
and that no whole-space numerical history bound is silently introduced.
Check anonymous empty-support and genuine mixed-term numerical cases.

The necessary-history counterexample is a real geometric specialization of
MU: n=2, target dimension 3, Fbar(t,s)=(t,s,t^2/2), U=(-t,0,1), mu=2,
W=chi dt^2, with smooth compact chi equal to one near zero and supported
strictly inside an open disk. Then the canonical N=chi U and its position
prices are fixed. Choosing Werr_L=(-L t,0,0), F=Fbar+2Werr_L makes the true
uncompensated divided remainder at the origin equal to -1-2L. No bound
independent of a genuine history price follows from MU alone.

The required derivative grade cannot be replaced by a zeroth-order velocity
bound: Werr_m=(-sin(m t)/m,0,0) has uniformly bounded first derivative, but
on the fixed core the mixed tensor is 2 cos(m t) dt^2. Its next derivative
has size 2m at t=pi/(2m). Conversely a smooth history field zero near the
forcing support but with unbounded derivatives far away satisfies the local
history table with H=0. A global numerical history table would be an
unnecessary strengthening of the hypotheses. These are counterexamples to
invalid shortcuts, not to the manuscript's Theorem 1.

## DAG and actual verification

`original bilinear/add budgets + actual derivative support -> HC1`;
`SP + PB2 + MU2 + HC1 + actual supported position/history tables -> HC2`;
`EN + PB4 + real geometric floor/four tables + HC2 -> HC3`;
`HC1–3 -> HC4`.

Only the root runs one finite batch under the shared lock: the new consumer
and unchanged root with Lake, then four fresh warnings-as-errors source
processes. Freeze each source before the run and archive every failed
attempt with its exact source and runner. The auditor checks complete types,
standard-only kernel closures, actual raw outputs and source hashes. No new
candidate is called verified until this gate passes. This graph does not
produce the history table H from a physical smoothing operation, geometric
image/floor data, Q04 powers, global gluing, residual convergence or retained
embedding separation.
