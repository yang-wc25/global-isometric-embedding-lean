# N02.J6e: an actual quadratic carrier with wavelength d squared

## Existing scope and phase-one boundary

Issue #1 comment 7464028117 registers one anonymous consumer under the original TB10.N02 claim 7461656685. Its proposed source is `CriticalEmbedding/ThirdBatch10/IntegerCarrierQuadraticCheck.lean`. It introduces no public name and changes none of the existing N02 or J6a–J6d interfaces. The public project DAG remains unfrozen and Theorem 1 remains OPEN.

The preparation base was main `82b5f30ce68011f1187ffa254ddda03d51bb34d2`, root `21810692e49109f5d5d7ccb76478f893d362d976`. The complete root and CriticalEmbedding listings contained 13 and 30 entries; the own subtree `682a34709aaf9007d4833996badc071724db7348` contained 112 files. Existing controls, dependency pins and the SignedPencils subtree were unchanged, with no applicable AGENTS.md or claims directory. Claim review included 815 complete Issue comments through 7464007190, including the separately recovered concurrent insertion 7463912564. The publisher must refresh actual main and use that current sole parent with expected_sha and force=false; the preparation base is not represented as the eventual publication parent.

This phase-one packet contains no new canonical Lean proof. The proposed source is absent. Both root and the original independent reviewer must read back the complete packet at its published commit before its anonymous body may be written. The distinct quantitative Schwartz proposal in comment 7463918262 is still awaiting explicit release by the original owner; it is not claimed or implemented by this increment.

## Exact anonymous interface

The following text is exactly `interfaces/N02Quadratic.lean.txt`: 869 UTF-8 bytes, Git blob `a35acf5a767af08c5900619c6080b4f78dc4b9e4`, SHA-256 `0cdce93ab92c4817c7f36c346d9f8b3a22c68d447061e2ac79aacbb4d0e0d4b5`.

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets
import CriticalEmbedding.SignedPencils.P04.QuadraticPhase
import Mathlib.Analysis.Complex.OperatorNorm

namespace CriticalEmbedding.ThirdBatch10

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ)
    (hSymm : ∀ u v : E, H u v = H v u) (p : E) {d : ℝ} (hd : 0 < d) :
    let a : E → ℂ := fun x => Complex.exp (Complex.I *
      (((CriticalEmbedding.SignedPencils.P04.quadraticPhase ξ H (x - p)).re / d ^ 2 : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun x =>
      (-Complex.I * ((d ^ 2 : ℝ) : ℂ) * (a x)⁻¹) • fderiv ℝ a x
    (∀ x : E, κ x = Complex.ofRealCLM.comp (ξ + Complex.reCLM.comp (H (x - p)))) ∧
      ∀ x y : E, ‖κ x - κ y‖ ≤ ‖H‖ * dist x y

end CriticalEmbedding.ThirdBatch10
```

## Four-leaf dependency graph

| Node | Existing input | Required output |
| --- | --- | --- |
| Q1 | P04.quadraticPhase_contDiff and quadraticPhase_hasFDerivAt; translation and reCLM chain rules | The actual real phase phi(x)=Re(q(x-p)) is C1, and its actual derivative is xi+reCLM composed with H(x-p). |
| Q2 | Q1 and N02.J3; Unit, Finsupp.single () 1, k=0 and the same positive w=wavelength=d squared | An actual call to the public N02 theorem yields the exact normalized field of the literal exponential in the interface. |
| Q3 | Q2; linearity of H, ofReal isometry, reCLM norm 1, and the existing operator norm bound | The same field has endpoint difference at most norm H times distance, with no extra constant. |
| Q4 | Q2, Q3 and N02.J7 | Actual source/consumer builds, a private replay of precisely the anonymous body, full type and standard-axiom checks, and independent review. |

Q2 must genuinely consume N02. Reproving the exponential chain rule inside this check would bypass the intended integration test. Q3 uses the exact difference `ofRealCLM.comp (reCLM.comp (H (x-y)))`; neither a mean-value wrapper nor a second public carrier theorem is needed. The existing mathematical formula in `reviews/actual-phase-chart-costs.md` is already available. This increment tests its actual Lean connection to the N02 interface.

The frozen plan is reproduced in `reviews/quadratic-carrier-plan.md`. Its reference to the P04 derivative declaration as line 29 is a documented citation typo: in the fixed blob the declaration begins on line 30. `reviews/quadratic-carrier-independent.md` retains the original and final pre-reviews and records this correction. No mathematical signature changes with that correction.

## Fixed reuse and the physical boundary

The complete P04 source was read at main 075f03ee5a8f198fcb14e477920bcfc573bb3807, blob `eb0e87ae04438218643824521c1e28c9b9ae8d15`; its containing SignedPencils tree is still `c7409a9de20a28eec5d719b98cccf977a4469588` at the preparation base. The existing theorem differentiates the actual phase with its one-half quadratic term. The consumer adds only the real part, actual translation, N02 single-label substitution and operator norm comparison. `Mathlib.Analysis.Complex.OperatorNorm` is imported explicitly for the real-part and complex-embedding norm interfaces. Existing ten dependency pins and Lake configuration are retained.

The exact carrier is exp(i Re(q)/d squared). Its modulus is one; the complete complex exponential exp(i q/d squared) can also contain Gaussian decay and cannot replace this input to N02. No positivity of Im H, Schwartz assumption, finite dimension, completeness or nonzero-space instance appears. The result is uniform in the positive width and translation for each given H. All endpoints use the same carrier and coefficient data.

For the fixed manuscript, lines 2752–2756 and 3129–3136 explain the same width and full real chirp. `reviews/carrier-envelope-width-interface.md` records the two consistent decompositions: stripping only the affine oscillation leaves a quadratic complex envelope with zero linear coefficient; stripping the full real carrier leaves the real Gaussian envelope. Before stripping, the profile in Y=(x-p)/d has linear coefficient xi/d. For xi=1 and H=i on the real line its center derivative has norm 1/d. This concrete check prevents a fixed-profile estimate from silently absorbing the fast affine oscillation or counting the chirp twice.

Actual selected phase and Hessian data, uniform imaginary coercivity, physical normalization, Gaussian/Hermite transport, material parameter estimates, change of observation chart and the mixed inverse remain original window #8's obligations. In a different chart the Hessian contains the genuine second derivative of that transition. The present same-model formula does not remove that term.

## Actual evidence and next native gate

N02's first native attempt ended in an actual Lake exit 1; its complete unchanged inputs and diagnostics were published at e6d37a1cb76196aac7d446af6a9934164f8f861e. The repaired producer is still a candidate until its actual gates pass. The native observation in this packet's preflight is explicitly dated. It is not a later successful result. J6d and J6e are not included in the current 26-input request and require a later actual check after that request ends.

The sole existing native session is retained. No second native queue, child team, branch, forced update, schedule or automated wake-up is introduced. The proposed anonymous body and its exact private replay will be checked through the existing serialized native process with actual command, log, exit, input and pin evidence. The default project entry imports Foundations.Target only, so a default build cannot certify Theorem 1.

This packet also preserves both completed readbacks of d01c3f7a7a25701f3a7c4bf3c88d04cb76c82484 and the reviewed manual author-02 archive helper. The helper has not been executed. It requires a real completed receipt and exact input/log matches; any exit 124 or timeout marker anywhere in a log is refused as confirmed child-exit evidence. Timeouts and ambiguous exits must be preserved separately with their actual classification. This tooling review is not a Lean result.

All earlier manifests remain historical and byte-identical. CARRIER_QUADRATIC_PHASE1_MANIFEST.json inventories only this increment; it cannot certify later proof sources or native success.


## Exact module-compatibility validation

The ordinary import header is retained. Fixed Lean 4.35 accepts an ordinary root importing both modern N02 and legacy P04. Making this root modern would instead reject its direct legacy import. Lake can emit its own configuration warning for the direct Mathlib import because Mathlib requires its module system; that warning is retained in the raw build log. It is distinct from a Lean elaboration warning. The source-level review and complete fixed-file hashes are in reviews/quadratic-carrier-module-compatibility.md.

After the body and required objects exist, the planned checks are exactly:

```sh
lake build CriticalEmbedding.ThirdBatch10.IntegerCarrierQuadraticCheck
lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch10/IntegerCarrierQuadraticCheck.lean
```

The latter checks the same source under Lean's warning-as-error option. A Lake-wide warning failure option is not used. All actual output, exit statuses, identical-body replay and standard-axiom checks remain required. These commands are planned, not yet executed.
