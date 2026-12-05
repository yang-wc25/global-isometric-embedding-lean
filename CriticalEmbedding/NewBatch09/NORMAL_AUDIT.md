# Independent review of the normal contribution to the linear strain

The pinned manuscript is Theorem 1 of `critical-dimension-prescribed-metric.tex`
at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. Lines 2575–2585 derive the
linear strain of a position with specified covector and normal coefficient.
Lines 3057–3079 install a genuine normal to pay for the part of the mean in
the shape image. Lines 3529–3540 keep the difference between the comparison
and the unsmoothed history. The hypotheses and derivative prices below
belong to the linear normal contribution at the comparison map.

## Full tensor and local normality

Let $F$ be the comparison map, $N$ the actual vector field and $O$ an open
coordinate window. Normality throughout $O$ means that
$\langle DF(y)v,N(y)\rangle=0$ for every $y\in O$ and every coordinate
direction $v$. Differentiating on this window and using symmetry of the
Hessian gives the two ordered mixed Gram terms as the bilinear form
$-2\langle N,D^2F(\cdot,\cdot)\rangle$. The existing
`Installation.NormalStrain.mixed_terms_hessian` establishes both scalar
slots. Extensionality identifies the entire continuous bilinear tensor at
each point. The same-field identity throughout the open window identifies
its higher jets there.

For $F(t)=(t,t^2/2)$ and $N(t)=(-t,1)$ the constraint holds for every $t$.
Both ordered terms equal $-1$ on the unit parameter direction, while
$\langle N,F''\rangle=1$. This fixes the sign and factor $-2$. Normality
only at the observation point fails even on the real line. For $F(t)=N(t)=t$
the field vanishes at zero and is normal there. The Hessian is zero and the
sum of the two ordered Gram terms at zero is $2$.

## What differentiating costs

The Hessian pairing is linear and continuous in $N$ and the entire Hessian;
its operator norm is at most one. The order-$k$ norm of the mixed tensor is
bounded by

$$
  2\sum_{d=0}^k {k\choose d}\|D^dN\|\,\|D^{k-d+2}F\|.
$$

The highest priced derivative of $N$ is $k$. At order zero its value
alone enters the price. Local differentiability of $N$ is still required
to differentiate the normality constraint. For general $k$, the local
statement requests $F$ of class $C^{k+2}$ and $N$ of class
$C^{\max(1,k)}$. The weighted formula assigns the power $\delta^d$ to
the normal jet and $\delta^{k-d}$ to the Hessian jet. Both factors come
from a single chosen width $\delta\ge0$.

In a genuine chart $e$, $O$ must lie in $e.\mathrm{target}$, both maps
use the same $e^{-1}$, and the normal at $e^{-1}(y)$ is normal to this
same $F$. The two-slot derivative of the linear strain is normalized by
$\mu^{-1}$. Its norm price therefore has the factor $2|\mu^{-1}|$.
The parabola above has a unit normal–Hessian pairing at zero independently
of $\mu$. With this raw Hessian the resulting price grows as $2/\mu$ for
positive $\mu$ tending to zero. Uniformity in the manuscript uses the
attained divided shape and coefficient estimates and must be supplied
when applying this bound to the actual correction.

## Historical and quadratic terms

Take $\bar F(t)=(t,0)$, $N(t)=(0,a(t))$ and $W_{\rm err}(t)=(0,t)$.
Then $N$ is genuinely normal on the entire comparison domain. The mixed
tensor with $\bar F$ vanishes, but the mixed tensor with
$\bar F+W_{\rm err}$ evaluates to $2a'(t)$. With $a(t)=t$ the latter is
$2$ and the full quadratic self-Gram of $N$ equals $1$. Thus the
derivative saving for the normal comparison term cannot be assigned to
the historical cross term or the quadratic Gram. This concerns the same
three maps and the same unit tangent direction in each calculation.

Existing `DonorGramJets.total_gram_jets` estimates a quadratic self-Gram.
The finite-order `DonorJets` and `NativeCircleRowJets` bounds concern
specific waves and fixed scalar slots. The present all-order linear estimate
instead controls the complete operator and retains its norm through the
Hessian pairing. None of these estimates constructs the Q04 correcting
position, or proves that the selected normal pays its prescribed tensor.

## Build evidence

The first Lake run compiled the Hessian pairing and then stopped at the
local jet proof. A notation for the Euclidean source type collided with the
named implicit argument `X` when Lean parsed `normalHessianPair (X := X)`.
The process exited one after 28.66 seconds. The check module had not run.
The preserved log has SHA-256
`6517b380d11b85f4c5bc3c99205e86181aa8f8deb00489f8071c8ca15040ec6c`.
[First receipt](Logs/normal-first/receipts.json) · [First Lake log](Logs/normal-first/lake.log).

The first joint NS/PN build compiled the repaired local jet proof. The
chart proof then failed to rewrite a coerced derivative in the normality
witness, resolve nested operator instances, and match the function-valued
scalar multiple in the jet identity. The projected jet module had a
separate local rewrite failure. The build exited one after 194.53 seconds.
Neither independent check module supplied a fresh strict transcript in
this attempt. [Joint receipt](Logs/strain-first/receipts.json) ·
[Joint Lake log](Logs/strain-first/lake.log).

The second joint build compiled the chart transfer and all 16 queries in
the normal check module. Its Lake output reported a deprecated name for
continuous-linear-map addition in one regression. The check now uses the
current `add_apply` name. A downstream initial-radius proof failed before
the fresh strict runs began. The original twelve sources and runner were
archived for this attempt. [Second joint receipt](Logs/strain-second/receipts.json) ·
[Second joint Lake log](Logs/strain-second/lake.log).

The third joint run completed 3,879 Lake jobs in 22.89 seconds. All twelve
fresh Lean processes using `-DwarningAsError=true` exited zero, with the
twelve source hashes unchanged before and after each process. The normal
check matched all 16 requested names to their Lake source lines and the
fresh strict output. They comprise twelve public producer declarations,
three regressions and the original two-slot normal identity. Each reports
`propext`, `Classical.choice` and `Quot.sound`. The strict check transcript
has SHA-256 `c109a43e3fed2dc7f352ef4123aa5e4f2294f63c09c4246b34d788b0c2dd3168`.
[Strict normal checks](Logs/strain-third/strict-Checks.log) ·
[Joint receipt](Logs/strain-third/receipts.json) · [Independent audit](Logs/strain-audit.json).
