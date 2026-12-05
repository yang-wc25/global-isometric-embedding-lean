# Position, full velocity and complete self-Gram budgets for the same field

This graph is fixed before any of its five Lean files is created. All 362
Issue #1 comments through 7444662945 were read. Main
`fc1d8b4a771cf46c84bb29d8101ff95bddcf4d67` is synchronized: its 34 foreign
changes after B09's fully read-back `d77016558e44249307830d1d109ca69a3bdf32b1`
match the immutable Git blobs, with no existing Lean, own source, root,
Lake file or pin changed. The original three direct agents continue.
Only B09 paths are writable, and root runs one finite shared-lock queue.

## Exact reuse before implementation

The actual IL coefficient and CB price are already published and verified.
SP1 names the very same finite displacement; SP4 transfers its paid table
to the whole Euclidean domain under a true closed-support buffer. SP's
second runtime attempt is pending, so no PB compile or completion is yet
claimed from that dependency.

The original `Installation.NativeAccelerationJets.JetBudget` is exactly
regularity on O together with `Installation.WeightedJetBound` on S. Its
`JetBudget.bilinear` already proves the finite-grade factor `2^J` for any
positive scale, open O and S subset O. Use this export twice for actual
operator composition and actual evaluation. Mathlib's `norm_compL_le`
and `norm_id_le` include zero-dimensional cases. No bilinear derivative
calculus is reimplemented, and no C-infinity premise is added to PB1/2.

For the exact column reconstruction, the pinned export
`GlobalEmbedding.Initialization.gramFrame_apply` already identifies a
finite synthesis with its actual column sum. Equivalently, applying the
actual operator to `EuclideanSpace.basisFun.sum_repr` proves the required
same-field identity. The latter is used locally when the operator is the
literal composition frame.comp strength. No new basis theorem, Gram frame
or separate public wrapper of that existing algebra is introduced.

Mathlib's `norm_iteratedFDeriv_fderiv` identifies the complete operator
derivative at order j with the position derivative at order j+1. The
already-published B09 `orderedGram` has norm at most one and keeps the
whole two-slot tensor. One use of the original `JetBudget.bilinear` prices
that full self-Gram. It does not discard any finite-label cross term.

B08 retains its packet profiles, covector cutoff and physical-placement
interfaces. Original frame/strength production and the Q04 joint estimate
remain with their owners. These new statements consume actual frame and
strength tables and explicitly produce budgets for the same IL formula;
they do not produce those physical input tables.

## Fixed notation and DAG

Throughout the actual geometric consumers, n,p,q are arbitrary naturals,
`Form := E n →L[ℝ] E n →L[ℝ] ℝ`, μ is any real,
`F : E n → E p`, `W : E n → Form`,
`frame : E n → E q →L[ℝ] E p`, and
`strength : E n → E q →L[ℝ] E q`. These abbreviations always mean literal
functions of the displayed inputs, not independent existential choices:

```text
U i x := frame x (strength x (EuclideanSpace.single i 1))
c := inImageNormalCoefficient μ F U W
N := inImageNormalDisplacement μ F U W
rho := norm(bilinearEntries n)
C(J) := halfCoefficientJetBudget J a (rho * sum_i R_i) (rho * T)
P(J) := 2^J * (2^J * KE * KA) * C(J)
```

The two factors `2^J` in P pay composition and application separately.
If an actual composed-operator table is already available, the underlying
original bilinear export can be used once for application; this graph does
not assert that the displayed conservative product is optimal.

| Node | Sole file / owner | New public output |
|---|---|---|
| PB1 | `Normal/FramePositionBudget.lean` / reuse | Same N position budget from actual frame, strength and actual c tables, without a dimension-count loss. |
| PB2 | `Normal/VelocitySelfGramBudget.lean` / proof | Full velocity and full self-Gram from an actual position table at one higher grade. |
| PB3 | `Normal/InImagePositionBudgets.lean` / root | Generate c's price using CB, then produce N's position price from the actual input fields. |
| PB4 | `Normal/InImageVelocityBudgets.lean` / root | Produce the joint position/velocity/self-Gram tables locally, and globally under the true forcing-support buffer. |
| PB5 | `Normal/PositionVelocityChecks.lean`, `POSITION_VELOCITY_AUDIT.md` / independent audit | Full signatures, all five public axiom queries, reused exports and exact grade/scale/same-field boundaries. |

Edges: SP1 + original bilinear/basis exports -> PB1;
original JetBudget + Mathlib derivative identity + existing orderedGram -> PB2;
CB3 + PB1 -> PB3; PB3 + PB2 -> PB4 local;
PB4 local + SP1/SP4 + Mathlib support smoothness -> PB4 global;
all actual declarations -> PB5. There are five planned production public
theorems and no new public definition. Any regression consumers are separate
anonymous examples, not additional advertised production declarations.

## PB1 complete contract

`inImageNormalDisplacement_frame_jetBudget` has the displayed actual
μ,F,frame,strength,W, implicit `O S : Set (E n)`,
`hO : IsOpen O`, `hSO : S ⊆ O`, natural J,
`δ : {r : ℝ // 0 < r}`, real KE,KA,KC, and exactly the following tables:

```text
hframe    : JetBudget J δ O S frame KE
hstrength : JetBudget J δ O S strength KA
hcoeff    : JetBudget J δ O S c KC
```

It concludes

```text
JetBudget J δ O S N (2^J * (2^J * KE * KA) * KC).
```

Its proof must identify this N with frame(x)(strength(x)(c(x))) before
transporting the actual two bilinear estimates. KC is an input only to this
intermediate consumer; PB3 below produces it from the actual row inputs.
There is no self-adjointness, injectivity, normality or image premise in PB1,
and no sum of column norms or artificial positive-dimension factor.

## PB2 complete generic contract

`velocity_selfGram_jetBudget` has arbitrary real normed D and real inner
product V, with no finite-dimensionality or completeness assumption, and

```text
(N : D -> V) {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
(J : Nat) (delta : {r : Real // 0 < r}) {P : Real}
(hP : JetBudget (J+1) delta O S N P)
```

Its exact conclusion is

```text
JetBudget J delta O S (fderiv Real N) (P / delta.val) and
JetBudget J delta O S
  (fun x => orderedGram (fderiv Real N x) (fderiv Real N x))
  (2^J * (P / delta.val)^2).
```

The proof uses the original regularity derivative rule, the exact Mathlib
operator-norm identity, `delta^(j+1)=delta^j*delta`, positivity of delta,
and the existing bilinear estimate. Its complete Gram is formed from the
complete chosen velocity. No directional reading replaces the operator.

## PB3 complete actual-input contract

`inImage_frame_position_jetBudget` has μ,F,frame,strength,W as above,
implicit O, hO, natural J, positive δ, real B,a,T,KE,KA,
`R : Fin q -> Real`, ha : 0<a, and

```text
hrow   : forall i, ContDiffOn Real infinity
           (normalizedNormalShapeRow mu F (U i)) O
hW     : ContDiffOn Real infinity W O
hclass : forall x in O,
           normalRowEntryMap mu F U x in FirstJetClass.firstJets B a
hR     : forall i, WeightedJetBound J delta O
           (normalizedNormalShapeRow mu F (U i)) (R i)
hT     : WeightedJetBound J delta O W T
hframe    : JetBudget J delta O O frame KE
hstrength : JetBudget J delta O O strength KA
```

It concludes `JetBudget J δ O O N P(J)`. The actual C-infinity coefficient
and its numerical table are outputs of one invocation of published CB3,
then restricted to grade J for PB1. No coefficient, composed-operator or
position budget is assumed separately. C-infinity is retained only on the
row/forcing inputs required by the original quantitative inverse theorem;
the frame and strength need just their displayed finite grade.

## PB4 two complete contracts

`inImage_frame_velocity_selfGram_jetBudgets` has all PB3 inputs with natural
J kept as the output velocity grade, and every input table/finite frame
regularity at **J+1**. Thus hR, hT, hframe and hstrength all have grade J+1;
the actual row and W C-infinity and class assumptions are unchanged.
With the same literal U,c,N and P=P(J+1), it concludes

```text
JetBudget (J+1) delta O O N P and
JetBudget J delta O O (fderiv Real N) (P / delta.val) and
JetBudget J delta O O
  (fun x => orderedGram (fderiv Real N x) (fderiv Real N x))
  (2^J * (P / delta.val)^2).
```

`inImage_frame_global_velocity_selfGram_jetBudgets` has those same exact
inputs with `hbuf : tsupport W ⊆ O` immediately after hO. Its conclusion
is the same three predicates with **both** their regularity and observation
sets replaced by Set.univ. It keeps the identical P and delta factors.
Use the same N's support containment and actual local position regularity
with Mathlib's support smoothness theorem; SP4 supplies the same global
weighted position table. PB2 on Set.univ then gives both derivative tables.
This does not require F, frame or strength to be regular outside O.

## Independent boundary and falsification checks

This is a quantitative construction for the actual coefficient formula.
Image membership and genuine normality are not needed to bound the formula.
They remain necessary inputs to the separate IL/SP negative-forcing strain
identity. No claim of producing the entire Q04 joint correction is made.
No whole-manifold chart transport, μ-normalized physical derivative,
separation or residual-to-zero follows automatically from these tables.

The one-extra-grade and column-derivative requirements are genuine. Fix
F(t)=(t,t²/2,0), μ=1, O=(-1,1), and a fixed smooth ψ with closed support in
O and ψ=1 near zero. Let W=2ψ and U_m=(-t,1,sin(mt)). Every U_m is genuinely
normal; its actual normalized row and entry operator are identically one,
so the same common lower reserve and all coefficient-input tables are
independent of m. The actual half coefficient is ψ. Nevertheless N_m=ψU_m
has derivative (-1,0,m) at zero and complete self-Gram 1+m². Even a uniform
zeroth-order position table therefore cannot supply a uniform velocity or
self-Gram table. This refutes an invalid auxiliary shortcut, not Theorem 1.

The scale factor is also necessary: on O=(-delta,delta), N(t)=t has a
grade-one weighted position budget P=delta. Its velocity norm is one,
exactly P/delta, which exceeds P for delta<1. Do not omit delta inverse or
silently replace the actual positive width by one.

All dimensions may be zero; O and S may be empty; S need not be open;
delta may exceed one; no frame is assumed isometric or self-adjoint.
The full two-slot Gram retains all label cross terms. For any separate
cutoff construction, D(chi N)=chi DN+(Dchi) tensor N remains the complete
velocity, and its entire Gram must be priced. PB introduces no new cutoff.

All five sources remain unverified until their real dependency-complete
Lake, fresh strict processes and independent axiom audit pass. Publication
of preceding scopes is not a stopping condition; Theorem 1 remains open.
