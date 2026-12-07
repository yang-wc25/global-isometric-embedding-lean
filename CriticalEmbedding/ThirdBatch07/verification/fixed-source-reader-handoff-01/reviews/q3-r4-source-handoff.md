# Q3 and R4 fixed-source reader handoff

Fixed project commit: 027b19be8b36afdcbde5a73579d4473a52e154d5. In CriticalEmbedding/ThirdBatch07/verification/pending-candidates-01/sources/ the following pairs contain the frozen producer and the independent reader.

| Module | Producer source | Reader source |
| --- | --- | --- |
| Q3 | TerminalQuadraticTensor.lean.source.txt, 12428B, 421f64ca1cb5030ae6908a6c0c7d0aa8e0b8da6f | TerminalQuadraticTensorIndependentChecks.lean.source.txt, 3624B, 09e0a0216ff61ecab003c40cdee75c8688618e3f |
| R4 | FourModeSlowVelocity.lean.source.txt, 10683B, 70245e10e29deeaf70015074646790ab7c0f971e | FourModeSlowIndependentChecks.lean.source.txt, 2338B, c7a28dc9204af05e2dd1ca296ecf440fa8a4878a |

## Q3

The producer binds all hypotheses and its full bilinear-form result on lines 100–134. Reader lines 26–60 have the same text. Join the source lines with LF, strip the final producer “ := by” and reader “ :=”, and do not add a final LF. The equal portions are 1960B, Git 2421ac1323379b9c96ad39a7613d1d0ede6517c4. All four local norm/space instance definitions match in source. The reader applies 38 explicit arguments in this order:

```text
J O S hO hSO I L a U b Vd A P B Q old tangent μ C t Lt hμ hμ₁ hC ht ht₁ hold
htangent ha hU bU dU hb hV bV hQ dV horth
```

Three existing results pay three forms of the same fields. MixedGramTensor.packet_gram_cross_divided_tensor_jets:35 gets donor prices 1+Q and t(1+Q), giving H³ Am Dp (2t+t²)/C. Q2 receives the original 22 strong-donor arguments with price H³ B₀²/C²+t H³(2B₀B₁+B₁²). TangentGramJets.dividedChange_native_jets:109 is applied to X=M+(2C)⁻¹D and the true tangent field; its price is μ H (2 Ax Lt+Lt²), with Ax=H₁(Am+Dp/2). Here Dp=B₀+B₁ and H₁=2^(J+1). The inequality (2t+t²)/C≤3t follows from C≥1 and 0≤t≤1. Orthogonality is used only for active main and donor pairs on the open set O. The actual two old pairings cancel in both slot orders throughout O, so differentiability of old on O suffices for the final J-jet estimate by equality of germs.

At Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, InnerProductSpace/LinearMap:201,206,209 gives toSesqForm A v w = inner v (A w) and its norm bound. InnerProductSpace/Adjoint:125 gives inner v (A† y) = inner (A v) y. Analysis/Calculus/ContDiff/Bounds:549 is the local ContDiffAt bound for postcomposition by a fixed continuous linear map. ContDiff/Defs:564 accepts equality in the direction target = known field. These interfaces suffice for the operator-to-form step with norm at most 1. No static defect justified a source edit.

## R4

Producer lines 100–121 and reader lines 21–42 under the same comparison rule are identical: 1382B, Git b2ec59a1921b808a221eae13b2a0ede80bb49b28. The direct application has eight explicit arguments, J φ K Ω hK hΩ hKΩ hφ. Its result chooses a positive H before all R,c,s,r,O,S,u,angle,v, with s≤1, s≤r, the two MapsTo hypotheses, C^(J+1) material regularity, the real older-width price, and a unit slot. The actual excess is Dpos(v) minus the phase velocity. On O the excess is s times the same primitive evaluated on Du(point)(v); the native J-jet cost is H(s/r)R. The fibre dimension d appears only in the result. The reader supplies that complete expected type. For a later local application without an expected type, explicitly pass (d := d), as R5 already does with (d := N). Keep the existing reader unchanged absent an actual elaboration diagnostic.

The fixed R4 archive verification/r4-producer-native-02/packet/receipt.json under ThirdBatch07 is 7183B, Git 6b246dfb5d10c483329f59b3b83acbf89ac54c15. It records 23 source inputs and two successful producer commands [0,0]. R4 requires the shared 21 project inputs plus Installation.FourierMeanDebit and its own producer. The independent reader then imports R4 alone. Q3 requires 30 project modules including its own producer, seven beyond the Q2 producer closure. Q3 still needs its producer Lake and strict-source checks.

## Independent full-type and axiom queries

Source: 45dbfae573a194353791b0b3eb0d51562c5ab8de, CriticalEmbedding/ThirdBatch07/verification/master-carrier-and-price-reuse-01/validation/PendingPublicQueries.lean.source.txt, 3676B, Git 139dafb80733158b4533a19be7d5a451d26d208d. Each block below includes exactly one terminal LF.

Q3 uses source lines 3, 10, 25–30. The query is 393B, Git 2c8a62bc6b686d6ae08ba89148f568de559161af, SHA-256 dd8ca00ff6be48bb4c6134219af94d2289bb36b61aacc809101259683a0b3c51.

```lean
import CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor

set_option pp.all true in
set_option pp.maxSteps 1000000 in
#check @CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor.terminal_quadratic_divided_tensor_jets
set_option pp.all false in
set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor.terminal_quadratic_divided_tensor_jets
```

R4 uses source lines 4, 10, 32–37. The query is 398B, Git 735a068c8e94a85399b0bcd6a7b2429fb1503b1d, SHA-256 e59baafd9159989995b6fba51a52d79002573128768e990ba1802770d2d127cb.

```lean
import CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

set_option pp.all true in
set_option pp.maxSteps 1000000 in
#check @CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity.exists_fourModePrimitive_slow_velocity_budget
set_option pp.all false in
set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity.exists_fourModePrimitive_slow_velocity_budget
```

After the corresponding producer olean has actually been materialized, run its unchanged strict reader and full query. Their outputs and exit codes are outstanding. The anonymous reader checks the entire proposition; the axiom query names the public producer. This handoff reports source review and supplies no new kernel acceptance.
