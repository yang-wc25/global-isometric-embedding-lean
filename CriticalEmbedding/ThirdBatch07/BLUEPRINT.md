# C07.H7Cross: terminal main and donor Gram on one native map

Phase-one review at Lean main d168aac7. Fixed paper 60a95780, blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, lines 2124–2141, 2183–2207. The original installation packet and its parent H7 stay with their current owner.

## True derivative, cancellation, and finite-packet identity

B owns CriticalEmbedding/ThirdBatch07/TerminalMixedGram.lean. Its sole import is CriticalEmbedding.Installation.NormalStrain. Write D = EuclideanSpace ℝ (Fin n), V = EuclideanSpace ℝ (Fin N). The namespace is CriticalEmbedding.ThirdBatch07.TerminalMixedGram. The following expressions fix the Lean argument order.

```lean
rowPosition (a : D → ℝ) (U : D → V) (x : D) := a x • U x
leadingVelocity (a : D → ℝ) (U : D → V) (v x : D) := fderiv ℝ a x v • U x
slowVelocity (a : D → ℝ) (U : D → V) (v x : D) := a x • fderiv ℝ U x v
mixedRowRemainder (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w x : D) :=
  inner ℝ (leadingVelocity a U v x) (slowVelocity b W w x) +
  inner ℝ (slowVelocity a U v x) (leadingVelocity b W w x) +
  inner ℝ (slowVelocity a U v x) (slowVelocity b W w x)
packetPosition (s : Finset ι) (a : ι → D → ℝ) (U : ι → D → V) (x : D) :=
  ∑ i ∈ s, rowPosition (a i) (U i) x

theorem row_derivative (a : D → ℝ) (U : D → V) (v x : D)
    (ha : DifferentiableAt ℝ a x) (hU : DifferentiableAt ℝ U x) :
    fderiv ℝ (rowPosition a U) x v = leadingVelocity a U v x + slowVelocity a U v x

theorem row_ordered_cross (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w x : D) (ha : DifferentiableAt ℝ a x) (hU : DifferentiableAt ℝ U x)
    (hb : DifferentiableAt ℝ b x) (hW : DifferentiableAt ℝ W x)
    (horth : x ∈ tsupport a → x ∈ tsupport b → inner ℝ (U x) (W x) = 0) :
    inner ℝ (fderiv ℝ (rowPosition a U) x v) (fderiv ℝ (rowPosition b W) x w) =
      mixedRowRemainder a U b W v w x

theorem packet_gram_cross (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (μ C : ℝ) (v w x : D)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x) (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x)
    (hb : ∀ j ∈ z, DifferentiableAt ℝ (b j) x) (hW : ∀ j ∈ z, DifferentiableAt ℝ (W j) x)
    (horth : ∀ i ∈ s, ∀ j ∈ z, x ∈ tsupport (a i) → x ∈ tsupport (b j) →
      inner ℝ (U i x) (W j x) = 0) :
    let P := μ • packetPosition s a U
    let Q := (μ / (2*C)) • packetPosition z b W
    coordinateGram (P+Q) x v w - coordinateGram P x v w - coordinateGram Q x v w =
      μ^2/(2*C) * ∑ i ∈ s, ∑ j ∈ z,
        (mixedRowRemainder (a i) (U i) (b j) (W j) v w x +
         mixedRowRemainder (a i) (U i) (b j) (W j) w v x)
```

Edges B1 row_derivative → B2 row_ordered_cross → B3 packet_gram_cross. Mathlib's fderiv_of_notMem_tsupport handles missing support without a derivative assumption on a zero extension. The comparison is made on an open coordinate buffer for all jet conclusions. Only different categories are required to have mutually orthogonal columns on both topological supports. Strong–strong terms all stay inside coordinateGram Q, with no assumption on their supports.

## Finite-J estimates on genuine undifferentiated data

A owns CriticalEmbedding/ThirdBatch07/MixedGramJets.lean, imports B and CriticalEmbedding.Installation.NativeAccelerationJets. NativeAccelerationJets.first_slot_jets and JetBudget.{smul,bilinear,add} take true jets of each separate factor. NativeCircleJets.previous_width_positiveJets produces the slow coefficient for actual pullback of a column from the previous radius. Set H = 2^J. Assume original scalar coefficients through order J+1 are bounded by Aᵢ,Bⱼ, and the frames through J by Uᵢ,Vⱼ. Assume their *own* positive jets of orders 1,…,J+1 are bounded by t·Uᵢ,t·Vⱼ. Use ContDiffOn up to J+1 on O, S ⊆ O with O open. A1 prices the two native velocities. A2 prices the three terms of mixedRowRemainder by H³AᵢUᵢBⱼVⱼ(2t+t²). A3 uses B3 on O and sums both orders. After dividing the literal full two-slot Gram difference by μ², the budget for μ≠0, C>0 is H³/C·(Σᵢ AᵢUᵢ)(Σⱼ BⱼVⱼ)(2t+t²), and 0≤t≤1 yields O_J(t/C). Orthogonality has to hold on O where supports meet, not merely at points of S. The normalized identity requires μ≠0; the unnormalized B3 holds at μ=0 as well.

DonorGramJets.total_gram_jets covers the strong self-Gram. TangentGramJets.dividedChange_native_jets begins with an already combined main–strong map and covers the tangent companion. Neither cancels the main–strong fast cross. Values and derivative budgets of genuine elected amplitudes, local expansion of the vector residual through the transported E-frame, masks and preceding normal columns must ultimately be supplied by the geometric owner. NativeCircleTensor.norm_jet_of_unit_slots can promote upper bounds on all fixed unit slots to the full norm for an actual smooth bilinear representative; this promotion has separate hypotheses.


## Exact finite-order declaration headers

# Finite-order jets of the terminal mixed Gram

The module `CriticalEmbedding.ThirdBatch07.MixedGramJets` imports `CriticalEmbedding.ThirdBatch07.TerminalMixedGram` and `CriticalEmbedding.Installation.NativeAccelerationJets`. The two declarations have namespace `CriticalEmbedding.ThirdBatch07.MixedGramJets`. Here `D` denotes `EuclideanSpace ℝ (Fin n)` and `V` denotes `EuclideanSpace ℝ (Fin N)`. The existing namespaces opened for these signatures are `CriticalEmbedding.Installation`, `CriticalEmbedding.Installation.NativeAccelerationJets`, `CriticalEmbedding.Installation.NativeCircleJets`, `CriticalEmbedding.Installation.DonorGramJets`, `CriticalEmbedding.Installation.NormalStrain`, `CriticalEmbedding.Reference`, and `CriticalEmbedding.ThirdBatch07.TerminalMixedGram`. The independent index types `ι` and `κ` are arbitrary. These are signatures for review.

```lean
theorem mixedRowRemainder_jets (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O)
    (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (A P B Q t : ℝ) (ht : 0 ≤ t)
    (ha : JetBudget (J + 1) nativeScale O S a A)
    (hU : ContDiffOn ℝ (J + 1 : ℕ) U O)
    (bU : WeightedJetBound J nativeScale S U P)
    (hdU : positiveJets J S U (t * P))
    (hb : JetBudget (J + 1) nativeScale O S b B)
    (hW : ContDiffOn ℝ (J + 1 : ℕ) W O)
    (bW : WeightedJetBound J nativeScale S W Q)
    (hdW : positiveJets J S W (t * Q)) :
    JetBudget J nativeScale O S (mixedRowRemainder a U b W v w)
      (((2 : ℝ) ^ J) ^ 3 * (A * P) * (B * Q) * (2 * t + t ^ 2))

theorem packet_gram_cross_divided_jets (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : ∀ i ∈ s, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J + 1 : ℕ) (U i) O)
    (bU : ∀ i ∈ s, WeightedJetBound J nativeScale S (U i) (P i))
    (hdU : ∀ i ∈ s, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ z, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J + 1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (hdW : ∀ j ∈ z, positiveJets J S (W j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (W j x) = 0) :
    let main := μ • packetPosition s a U
    let donor := (μ / (2 * C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2)
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C)
```

For each slot, `first_slot_jets` supplies the derivative of each primitive amplitude or column. The two original amplitudes have budgets through order `J+1`. The columns have bounded zero-order terms and small positive-order terms. For a pulled-back physical column the latter condition follows from `previous_width_positiveJets` at the actual pair of widths. Calling `JetBudget.smul` and `JetBudget.bilinear` with `innerSL ℝ` costs three factors of `2^J`. The leading/slow and slow/leading products contribute one factor of `t` each and the slow/slow product contributes `t²`. The second theorem consumes `packet_gram_cross` on the open buffer. This pointwise equality on a neighborhood of each point of `S` also identifies its derivatives. The two slot orders cancel the factor `2` in the donor denominator. The finite sums allow either label set to be empty. Taking `t ≤ 1` gives `2t + t² ≤ 3t`; the budget uniformly controls every derivative through grade `J`.

## Frozen boundary

This is an owned refinement of the existing root I02c node, not a replacement dependency graph. The public DAG remains unfrozen. The root coordinator may integrate the proved leaf only after checking the original geometric producers. B1–B3 and the two jet headers above are fixed for isolated implementation. Any mathematical signature change requires a recorded review and an update to this document before publication. Private proof helpers may be added without creating new hypotheses in these public statements. All jet claims use fixed tangent arguments in the unit ball. No canonical Lean file or native proof acceptance is contained in this phase-one packet.


## C07.H7Cross.DH1: strong donor Hessian reference consumer

Issue 1 comment 7474199259 registers the complementary anonymous DH1 leaf under the same I02c/H7 graph. The complete bodyless statement and final six-step plan are in [verification/strong-donor-hessian-phase1-01](verification/strong-donor-hessian-phase1-01/README.md). The target is the full Hessian of the actual DonorJets.position, followed by the same Lft and divided by mu. Its leading term uses the true row identity on O intersect tsupport b; the remaining three terms keep both ordered first-derivative crossings. The original b budget and positive U data reach J+2. Existing derivative-slot, product and full-tensor exports are used directly. Neither the earlier first-derivative Gram nor the existing old-tangential-Hessian leakage is reimplemented. The exact head has no body; its independent source review, actual-reference limitations and native gate are explicit. Public graph, previous frozen statements and canonical modules are unchanged.

## DH1 implementation record

C07.H7Cross.DH1 advances from the published frozen head to an uncompiled source candidate. The head and all six micrograph leaves retain their original scope. The actual proof uses hessian_smul twice, fixed-u0 linear composition for the leading price, the three slow-product prices, support-complement derivative germs, and vector_tensor_jet_bound for the full tensor. The selected query and independently authored exact-signature application are separate staged modules; the latter uses the real numeric private-name constructor. Both their native outcomes are pending. Existing Mathlib partition, local regularity and compact zero-extension interfaces cover the R11 domain adaptation without a new public lemma; geometric routing, pre-C value uniformity and the actual old/new reader identities remain original-owner inputs. The verified dependency source graph and its actual data checks are archived, while artifact first hits, strict compilation, complete type/axioms and repository build remain open. No global DAG or other owner's source is changed.
