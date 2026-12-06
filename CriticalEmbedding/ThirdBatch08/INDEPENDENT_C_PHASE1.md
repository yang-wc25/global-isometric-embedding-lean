# Independent phase-one review of the shifted-curl criterion

This independent phase-one review concerns the two existing real predicates in Correction/Phase1/InterfaceChecks.lean (Git blob 74df34ea56c3af911e74a726a8a879e7b31f7557). AlgebraChecks.lean (8133d106ce8082dc4baf8ecd696983fc1487371c) already supplies the forward floor and strict divisor positivity when ε>0 and λminus<0. The proposed complement is the reverse implication for all integer numerators together with the missing scalar test. It introduces no new predicate or normalized model of the operator.

The original InterfaceChecks is a legacy Lean file. AlgebraChecks begins with `module`, includes Mathlib imports and has no import of InterfaceChecks. The consumer must use the legacy-compatible form and import both project files to access the existing predicates and the reusable forward theorem together.

## Proposed public head

Suggested namespace CriticalEmbedding.ThirdBatch08, with the two predicates below taken directly from CriticalEmbedding.Correction.Phase1. Suggested single declaration:

    theorem diophantineRatio_iff_le_and_shiftedCurlFloor
        {ε lambdaPlus lambdaMinus : ℝ} (hp : 0 ≤ lambdaPlus) (hm : lambdaMinus < 0) :
        DiophantineRatio ε (lambdaPlus / |lambdaMinus|) ↔
          ε ≤ lambdaPlus / |lambdaMinus| ∧ ShiftedCurlFloor ε lambdaPlus lambdaMinus

Here ShiftedCurlFloor means its original numerical lower bound over p,q : ℕ. It does not include a strict nonzero condition. The suggested head accepts arbitrary real ε, allows λplus=0, and uses the genuine ratio of the same two eigenvalues in both occurrences.

## Evidence and proof

Set s=|λminus|>0 and r=λplus/s≥0. For positive integer j and any integer i we have |jλplus+iλminus|=s|jr−i| after interpreting integers as reals. In the forward direction, the index j=1,i=0 gives ε≤|r|=r. For ε>0 the existing forward theorem supplies the shifted floor. For ε≤0 the bound follows immediately from the nonpositive left hand side and the nonnegative absolute value on the right. Thus no new positive tolerance assumption is required.

For the reverse direction, take any j≥1 and i∈ℤ. If i>0, write j=p+1 and i=q+1 with p,q natural. Evaluate the original shifted predicate at (p,q). Use the scaling identity with the strictly positive s to cancel that factor and obtain ε/j²≤|jr−i|. If i≤0 then |jr−i|=jr−i≥r. Since j²≥1 and r≥0, j²|jr−i|≥r≥ε. Divide by j²>0. This argument covers all nonpositive numerators at once and includes negative ε. No choice of integer numerator outside the quantified set or finite truncation is involved.

## Counterchecks and scope

* λplus=0, λminus=−1, ε=1. The shifted floor holds for every p,q because 1/(p+1)²≤q+1; condition (A) fails at j=1,i=0. Removing ε≤r would change the claimed theorem.
* λplus=λminus=1, ε=1. The scalar test and shifted numerical floor both hold, whereas j=i=1 violates (A). The signed sum cannot be replaced by a same-sign pair.
* λplus=1, λminus=−1, ε=0. The equivalence holds and the shifted divisor at p=q=0 vanishes. Strict separation, invertibility and nonresonance for division still require positive tolerance or other accepted evidence.

The endpoint is pointwise arithmetic. It neither constructs a measurable spectral ratio, a good sample, nor a Schwartz/physical inverse. To transfer between original bad events and the negation of a shifted floor, the scale must satisfy ε≤r at the relevant points; where ε>r there is a real additional failure event. A priori uniform bounds from the physical windows belong to their existing owners. A fresh ownership scan is required before registration. At this review stage no C Lean source, build, or new reported proof exists.

## Registration review

Root and the independent reviewer checked main 4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f and all 674 distinct Issue 1 comments through 7461527620. The exact proposed public name and both owned source paths were absent from these claims. The full immutable GET of the two upstream source files agreed with the local bytes and the stated Git blobs. Registration 7461599088 fixes the head and paths above. The source body remains unimplemented at this stage; publication and its readback are required before writing it. No original owner path or shared interface is claimed.

