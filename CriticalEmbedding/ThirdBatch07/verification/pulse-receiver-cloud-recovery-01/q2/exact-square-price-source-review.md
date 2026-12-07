# Q2 reader application and exact square price

Fixed inputs are the 5359B producer Git 284c2afdef30604e1b60a8dde0d9fda19c5e5bd5, the 1930B reader Git 30b88cc22f4cb2de9d9faeee099a78d55d2ce0b3, and the 027b19be dependency bodies in the fixed-source handoff. This is a fresh source audit; the reader has not been run.

## Frozen application

Producer lines 39–52 and reader lines 22–35 have identical declaration binders and result after deleting the respective terminal strings “ := by” and “ :=”. The remaining 800 UTF-8 bytes have Git b5ba630b573d4dbea5ed3dd344faca46d425640d and SHA-256 a884ae1589e3b30e575d3bbc2f79a964fefee2425f421c9a0745c6a32b68828b. Reader line 37 supplies all 22 explicit arguments. Slots 1–5 are J,O,S,hO,hSO; 6–10 are L,b,Vd,B,Q; 11–17 are μ,C,t,hμ,hC,ht,ht₁; and 18–22 are hb,hV,bV,hQ,dV. Dimensions n,N, label type κ and its universe remain implicit. The reader's sole proof term is the fully qualified public declaration applied to these slots.

NativeCircleJets.positiveJets at line 95 controls orders 1 through J+1, including order 1 when J=0. The amplitude budget hb supplies C^(J+1) on O, all bounds on S and Bⱼ≥0 even if S is empty. The separate explicit hQ is available even if t=0. The value bV≤1 and positive-order bound tQⱼ yield column budget 1+tQⱼ at native width 1. No row separation, nonempty family/window or positive dimension is required.

## Original computation

Let H=2^J, B₀=ΣBⱼ and B₁=ΣBⱼQⱼ. DonorGramJets.total_gram_jets:134 takes Pⱼ=Bⱼ and column price 1+tQⱼ. Its finite sum actually is 2H(B₀+tB₁). The factor H/4 in its operator estimate cancels the 4 from this square. DonorJets.position:63 and TerminalMixedGram.packetPosition:41 identify the resulting totalPosition with (μ/(2C)) • packetPosition L b Vd. DonorGramJets.gramOperator:103 is the Riesz operator DZ* DZ; total_gram_ordered:114 accounts for all ordered pairs. The existing open-set C^(J+1) inputs give C^J of the Gram on O. NativeAccelerationJets.JetBudget.const_smul:86 normalizes the budget by μ⁻², valid since μ>0. The resulting price is H³(B₀+tB₁)²/C². C≥1, B₀,B₁≥0 and 0≤t≤1 imply the published split price by bounding C⁻²≤1 on the remainder and t²≤t. This proves the printed estimate. To use a C-independent leading constant downstream, the same Bⱼ still must be purchased before C.

## Exact pre-splitting estimate using the public API

For a caller already holding the frozen inputs, specialize the same Q2 theorem to Q'ⱼ=tQⱼ, μ'=μ/C, C'=1 and t'=1. All other material inputs stay the same. The following is a proof-term candidate for this specialization, written in the existing Q2 namespace context. It is not an executed command or a new declaration.

```lean
have raw := StrongDonorGram.strong_gramOperator_divided_slow_column_jets
  J O S hO hSO L b Vd B (fun j => t * Q j) (μ / C) 1 1
  (div_pos hμ (zero_lt_one.trans_le hC)) le_rfl zero_le_one le_rfl
  hb hV bV (fun j hj => mul_nonneg ht (hQ j hj))
  (fun j hj => by simpa only [one_mul] using dV j hj)
```

The specialized strong position is the exact original position since (μ/C)/(2·1)=μ/(2C). Its B₁' equals tB₁ by finite-sum distributivity. The right-hand side for C'=t'=1 is exactly H³(B₀+tB₁)². Apply JetBudget.const_smul hO hSO (C²)⁻¹ to this budget, use (C²)⁻¹((μ/C)²)⁻¹=(μ²)⁻¹, and retain the denominator on the whole square. This recovers the sharper bound from the public theorem without assuming any extra input. Under the existing R12 common threshold t≤(1+ΣQⱼ)⁻¹, each tQⱼ≤1, so tB₁≤B₀ and the price is at most 4H³B₀²/C². Empty L gives B₀=B₁=0. This downstream specialization does not need changing the frozen independent reader.

For recovery, strict-check the unchanged reader with its one import and then run the original 381B full-type/axiom slice against that producer olean. The existing source audit supplies no kernel axiom list. A concrete strict diagnostic is needed before proposing a change to the frozen reader body.
