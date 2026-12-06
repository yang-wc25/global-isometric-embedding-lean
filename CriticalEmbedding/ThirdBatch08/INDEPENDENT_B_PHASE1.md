# Independent review of the raw stratum measure bound

The reviewed design has one proposed public declaration, `CriticalEmbedding.ThirdBatch08.measure_diophantine_failure_le_of_dominated_prod_Icc`, in `CriticalEmbedding/ThirdBatch08/DominatedDiophantine.lean`. I approve its exact source-domination hypothesis, unbounded failure event, and constant for a local phase-one freeze. This is a mathematical and ownership review. The upstream slicing declaration and the proposed consumer have no native acceptance established by this review.

## Ownership at the check

The intake ledger combined with page 7 of the fresh local API snapshot has 640 distinct comments through 7460985613. The snapshot identifies main `02d8e1bc3f2868cc16e4c3ae7ba60d3a1b49a393`, nontruncated tree `0b5994724369fad508263ff4ae7824636a5bd841`, 12,271 entries. I checked the new registrations and found no prior occurrence of the proposed public name or file name across the combined ledger. The fresh tree summary lists the three earlier phase-one documents in this window. This review used the supplied snapshot and prior declaration-level review.

Issue #1 comment 7460520651 registers T8-A's real-line arithmetic set and volume bound. Comment 7460598164 registers TB10.N01's derivative-to-pushforward theorem for the product-box restriction. Comment 7460616403 records an earlier possible normalized-box consumer and explicitly leaves a second production leaf unregistered. Comment 7460650919 confirms that #10 retains the slicing producer and leaves the arithmetic-event consumer to #8. The proposed theorem uses these two outputs. The actual manifold chart, derivative floor, original stratum density and geometric joint selection remain with the original owners. The current #10 registration supplies a precise upstream signature; its separate Lean implementation must be verified before the consumer can be accepted.

## Mathematical review

Write `ν = (μ.prod volume).restrict (B ×ˢ Icc lo hi)` and let `S = boundedRatioBadSet R ε`. The failure event F in the conclusion uses every positive denominator and every integer numerator without imposing a window on its source points. The hypothesis on the actual law Q gives F = f⁻¹(S) almost everywhere under Q. Thus Q(F) = Q(f⁻¹(S)) ≤ M·ν(f⁻¹(S)). Since f and S are measurable, the last preimage can be evaluated under the pushforward of this same ν and f. The registered TB10.N01 and T8-A bounds successively yield

    Q(F) ≤ M · [μ(B) · (ofReal c)⁻¹] · ofReal[4(2R+3)ε].

The argument uses monotonicity and associativity of extended nonnegative multiplication. It never divides by M or μ(B). Zero or infinite M and μ(B) are legitimate; the general bound can then be trivial. At ε=0 the strict failure event is empty. No finite transverse mass, global sigma-finiteness of μ, interval ordering, or normalization of Q is needed. The SFinite measure in the product integration law is the second factor, real Lebesgue measure. The scalar pushforward estimate is produced by #10. It does not appear among the proposed hypotheses.

The range hypothesis belongs to Q, not to the ambient product measure. For example, let the slice law be uniform on [0,1], f(t)=t+3, R=1 and 0<ε<1. The bounded preimage is empty, yet 0≤t<ε lies in the true failure event at j=1 and i=3. Equality of those events cannot be used without controlling the actual sampled range.

For the paper's rate ε=h^η, the geometric application must obtain in the same coordinates an upper density M≤A h^(−dᵥσ), transverse volume μ(B)≤B₀ h^((dᵥ−1)σ), a common lower c≥c₀>0, and a common upper window radius R≤R₀. The product has exponent η−σ, with finite constant 4(2R₀+3)AB₀/c₀. The transverse factor is O(1) in slice dimension one. A coordinate Jacobian belongs in the density price. The derivative floor must hold on the entire tested interval, also when support occupies only part of it. Summing a finite cover requires its own multiplicity bound.

The previously considered conditional-box law is recovered on a finite positive box by taking Q equal to that conditional measure and M equal to the inverse box mass. It needs no second public theorem. The raw-law statement additionally applies to a nonuniform joint stratum density and permits the range condition only on points actually seen by Q.

The exact candidate reviewed had SHA256 `43a8412339d01ac1ca838cf3d649dde1bfe4cd791d4deef2132a7526286c4215`; the preflight snapshot had SHA256 `f89c30ac28835d10e9401c0fc16a89a0047c8a4c92d021ae45e474d40f6e4552`.
