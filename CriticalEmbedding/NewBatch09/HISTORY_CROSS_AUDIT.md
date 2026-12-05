# Independent audit of the actual uncompensated metric change

## Where the numerical prices are used

Write `N` for the actual generated displacement and `S` for any set
containing `tsupport N`. For each of the two ordered pairings of `DWerr`
and `DN`, `JetBudget.bilinear` applies with regularity set `univ` and
observation set `S`. Both applications use the same positive width `δ`
and grade `J`. Their bounds sum to `2^J(2 H K)`, where `H` and `K` price
the actual velocity fields on `S`. At every point outside `tsupport N`,
`N` vanishes on a neighborhood. There `DN` and both ordered pairings
vanish. Consequently the closed support of the full mixed tensor lies in
`tsupport N`. Every ambient iterated derivative has support inside that
same closed support. On the complement of `S`, including at grade zero,
all these derivatives vanish. No condition on the topology of `S` enters
this argument. The global regularity follows from global `C^J` regularity
of the velocity fields, which carries no global numerical price.
[Original bilinear budget](../Installation/NativeAccelerationJets.lean) ·
[Full mixed tensor](Normal/NormalStrainJets.lean).

For the material correction take `S=tsupport W`. The canonical `N`
satisfies `tsupport N ⊆ tsupport W`. Its supplied position price `P` is
needed only on this supporting set. Smoothness comes from the original
local shape, column, forcing and rank assumptions inside the open window.
The support extension gives the whole-space position price and the actual
derivative has price `K=P/δ` through grade `J`. The original smoothness
hypothesis on `Werr` supplies its global derivative regularity. Its
numerical velocity table through this grade is observed only on `tsupport W`.
[Support of the position](Normal/SupportedNormalField.lean) ·
[Jet extension](Normal/SupportedNormalJets.lean) ·
[Velocity and self-Gram](Normal/VelocitySelfGramBudget.lean).

At the two positions `F` and `F+μN`, let `D_g` be the existing divided
chart residual of the same prescribed metric in the identity chart.
The comparison equation `F−Fbar=μWerr` and the actual image strain yield

```
D_g(F+μN)−D_g(F)−W = −Gram(DN,DN) − normalMixedTensor Werr N.
```

The right-hand side has a global full-tensor price `2^J(K²+2HK)`.
The factor `μ²` was removed in defining `D_g`. At grade zero this
already pays the complete pair of nonzero mixed observations. Both tensor
slots and both ordered pairings are present. The finite frame consumer
obtains `P` from the actual strengthened columns, their row tables, the
forcing, the numerical floor, and the original frame and strength tables
through grade `J+1`. It keeps normality, image membership and the
separate supported history-velocity table as explicit geometric inputs.
[Actual metric effect](Normal/OriginalMetricUpdate.lean) ·
[Frame estimates](Normal/FrameMetricUpdateBudget.lean).

## Why the history grade and its support matter

On `ℝ²` in the critical target `ℝ³`, use the same parabolic cylinder
`Fbar(t,s)=(t,s,t²/2)` and the normal column `U(t,s)=(−t,0,1)` as in the
metric-effect audit. Choose a smooth cutoff `χ` equal to one near the
origin with closed support in the unit disk. Set `μ=2`, `W=χ dt⊗dt`,
and take the observation window to be the disk of radius two. The actual
normalized row is always `dt⊗dt/2`, so the canonical coefficient is `χ`
and `N=χU`. Its global position prices and all four original input tables
on this bounded window can be fixed independently of the history field.

* Let `Werr_L(t,s)=(−Lt,0,0)` and `F=Fbar+2Werr_L`. In direction `−∂t`
  at the origin the velocity of `N` is the first ambient unit vector and
  that of the history is `L` times that vector. The two ordered pairings
  sum to `2L`. The uncompensated change has value `−1−2L`, which is
  unbounded as `L` increases. The Lean scalar-line test retains both
  pairing orders and proves the identity for every real `L`.
* For integers `m≥1`, take `Werr_m(t,s)=(−sin(mt)/m,0,0)`. Its velocity
  has norm at most one everywhere. Inside the fixed cutoff plateau the
  uncompensated change is `−(1+2 cos(mt)) dt⊗dt`. At `t=π/(2m), s=0`
  its first derivative attains `2m` for all sufficiently large `m`.
  A zeroth-order velocity table cannot supply a first-order bound,
  even among globally smooth history maps.
* Choose a smooth field equal to zero on the disk of radius two and equal
  to `(t³,0,0)` outside a larger disk. All of its jets vanish on the
  forcing support. The admissible supported history price is zero,
  while its derivative grows without bound at infinity. For empty support
  the Lean consumer obtains zero global mixed price for every history
  with the stipulated regularity.

These examples distinguish the numerical hypotheses on one material
chart. The physical smoothing construction needed to supply the supported
history table, the remaining iteration powers, and the global prescribed
metric embedding remain separate steps.

## Kernel evidence

The independent consumer requests all three complete producer types, all
three producer axiom closures and the closures of the original bilinear
budget and both derivative-support operators. Two anonymous regressions
check empty support and the nonzero history amplitude. The first attempt
stopped on the line break after `with_unfolding_all exact` in the call to
the compensated metric estimate. Lean treated the theorem as unapplied
and parsed its first argument as an unexpected command. The repair bound
the complete application to a local proof and supplied that proof to the
transparency tactic. Its theorem signature and the other three sources
were identical to the first attempt.
[First receipt](Logs/history-cross-first/receipts.json) ·
[First diagnostic](Logs/history-cross-first/lake.log).

The second Lake run completed 3,928 jobs in 63.50 seconds. Four fresh,
warnings-as-errors source processes ran for 21.73, 27.09, 22.37 and 20.39
seconds. All five processes exited zero. The three complete types and all
six distinct axiom queries matched the strict output and the corresponding
source lines in the Lake log. Each reported exactly `propext`,
`Classical.choice` and `Quot.sound`. The strict consumer log has SHA-256
`b274dc4b42f9a04d28be35d687bd12e1fb56d2b1300d335fc0c9ea10c5fa4de9`.
[Successful receipt](Logs/history-cross-second/receipts.json) ·
[Strict consumer](Logs/history-cross-second/strict-HistoryCrossChecks.log) ·
[Validator](Verification/validate_history_cross.py) ·
[Independent audit](Logs/history-cross-audit.json) ·
[Per-declaration scan](Logs/history-cross-source-scan.json).
