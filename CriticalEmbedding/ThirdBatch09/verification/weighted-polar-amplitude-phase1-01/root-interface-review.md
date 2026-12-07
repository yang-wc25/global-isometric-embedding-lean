# Root review: amplitude retained in the same divided frame response

Status: PHASE1_REGISTERED_NO_BODY. Claim 7474326814. Exact Theorem 1 OPEN.

## Scope and exact interface

This is one complementary child of the existing T3.09.WPR1. The selected 1028-byte, 24-LF header has SHA256 ea0ccd7c75078a906b785c2377f42d5f006128f66f75979a74a499f901ff5d8b, Git f863ec633a0a2e38d2aa518b1903518fc04c5719. It imports only the existing own WeightedPolarResponse module and proposes one public theorem, exists_weighted_frameResponse_jets_of_amplitude. No proof body, auxiliary declaration, canonical module or accepted constant is supplied by this phase.

The root extracted the original 1052-byte prefix from the actual 8659-byte WPR1 source, up to the separating space immediately before its := by. That prefix intentionally retains its original final space and no final LF. Five explicit transformations exactly produce the new head: replace three upstream imports by their WPR1 consumer import, change the proposed name and line break, insert every 0<rho<=1 after the chosen K, replace H's price M by M*rho, and replace the conclusion price K by K*rho. All other binder bytes, regularity, the true lower frame bound and explicit a/12 guard are preserved. Both original and transformed texts and the exact replacement record are retained.

The existing public WPR1 quantifiers select a single K0 before arbitrary positive width, mu in (0,1], open O and smooth A,H. The new head keeps dimensions n,N arbitrary, fixes J,a,M first and selects K before rho as well. Later callers can therefore choose rho before increasing J: for each J the same already chosen rho is still in the unchanged interval (0,1]. K is not asserted independent of J or M.

The former 1006-byte small-amplitude proposal is retained only as unselected design history. Its bound rho<=(1+12M/a)^-1 would be mathematically usable for a fixed M but would require a new amplitude restriction when a later high-grade M changes. The selected head retains the original a/12 guard and avoids that restriction. It is the only new claim or planned public theorem.

## Reuse and duplication boundary

The root reread the three common coordination/reuse documents at 9b1d381f. Their original pins and interfaces for local JanetCartan, the parallelizable export, Mathlib and the adapted SphereEversion subtree remain unchanged. The existing Lake connection is reused. No external dependency, package pin or original Installation path is modified.

The root's complete Issue #1 read covered 1036 distinct comments and then the newly observed 7474301099, for 1037 comments before this claim. Ordered IDs and exact name/path searches are recorded in claim-search.json. Root and original reuse role also compared the actual quantifiers of 16 fixed source texts totaling 100517 bytes. Nine complete root GETs in this phase supply 60953 bytes; seven retained prior full reads supply 39564 bytes. Actual older read revisions are retained rather than relabeled as current. The independent 4248-byte source inventory used 608ad6 for its CE reads; all source identities agree. The independent 2039-byte duplicate ticket preserves its earlier 1030-comment observation.

NormalResponse directly gives value and first spatial derivative bounds retaining the perturbation size. NativePolarDifferenceJets gives an undivided response at nativeScale, with a newly chosen small parameter threshold. GE ResponseUniform controls parameter-directional derivatives of an actual immersion-normal identification; FullResponseBounds supplies a model modulus; IdentificationTransportBounds assumes operator controls in transported tensor responses. These are genuine reuse or scope comparisons, not this all-grade arbitrary-width divided-response interface. The new proof is a scalar consumer of WPR1, not a second polar-calculus development.

The sole import reaches JetBudget.const_smul through WPR1 -> NativeJointFrameJets -> NativeSlopeJetDifference -> NativeAccelerationJets. JetBudget is finite regularity on the open buffer plus the numerical WeightedJetBound; const_smul costs |c| times the price, with no Leibniz factor 2^J. JetBudget.le transfers to a larger price. The required import path and exact source identities were checked.

## Mathematical proof obligations, before implementation

Take K0>0 from the old WPR1 at the fixed n,N,J,a,M. Put c=1+12*M/a and K=c*K0. Since a>0 and M>=0, c>=1 and K>0. Moreover (a/12)*c=a/12+M>=M. All these choices precede rho and every future width, field or window.

After the later data, set delta=min(1,c*rho). Positivity of rho and c, together with rho<=1, gives 0<rho<=delta<=1 and delta<=c*rho. Consequently mu'=mu*delta lies in (0,1]. Define Hhat=delta^-1 times H. Scalar multiplication preserves smoothness on the same O. Packaging smooth H at order J+1 with its given table and using const_smul gives a price delta^-1*(M*rho)<=M. Projecting this repriced JetBudget supplies exactly the old WPR1 H table, at the same sigma and on the same O. This works for M=0 and does not divide by M.

At each point in O, the zero component of the actual H table gives norm(H x)<=M*rho. In the branch delta=c*rho this is at most (a/12)*delta. In the branch delta=1 the explicitly retained original low guard gives that bound directly. Therefore norm(Hhat x)<=a/12. The argument begins with an arbitrary conclusion point and never assumes O nonempty. A, its lower bound, its smoothness and its complete M table are unchanged.

Apply the old WPR1 once to A,Hhat,mu',sigma,O. By the exact NormalResponse.frameResponse definition,
frameResponse A H mu x = mu^-1 * transportRemainder(A x,mu*H x).
The reparameterized input obeys mu'*Hhat x=mu*H x for every x, including outside O. Thus the nonlinear transportRemainder is evaluated at precisely the same pair. The identity delta*(mu*delta)^-1=mu^-1 proves equality of the whole response functions:
frameResponse A H mu = delta * frameResponse A Hhat mu'.
This does not assert linearity or homogeneity of transportRemainder in its second argument.

Use const_smul on that same actual response and reprice delta*K0<=(c*K0)*rho. The result is exactly the selected JetBudget conclusion, including all grades and its regularity component. Positivity allows divisions only by a,delta,mu. J=0, M=0, rho=1, mu=1, empty O, zero-dimensional models, arbitrary positive sigma and c*rho=1 all retain their original meanings.

The original author's 3118-byte six-item plan includes its source anchors as its final item. The registered local DAG separates the elementary scalar, normalized-table and low-guard obligations into six mathematical leaves and one unrun native gate. This is a refinement of the same argument, not a changed claim. The original independent 2951-byte design review is preserved verbatim and agrees with the exact selected header.

## Same-operation downstream boundary

For a later H=du call, the entire actual H table must have price M*rho, not merely a qualitative a/12 slope. The same smoothing operation's true first-derivative amplitude supplies its zero grade; HG1.R supplies the Hessian-related positive grades after an appropriate width comparison. At grade p>=1, eta_p=b^((p-1)/p) handles the needed k<=p shift. A fixed eta_p must not be extrapolated to arbitrary greater derivative grades without checking the powers. J=0 uses the low first derivative and the HG1.R zero Hessian grade, with any width at most one; no zeroth root is taken.

Any old A budget used to choose M and hence K must be fixed uniformly over all later b and trial operations. Selecting a fresh MA(b) for every b would give only separate pointwise constants, not the advertised earlier uniform K. The old A table, true low guard and legal open buffers remain genuine input obligations.

Once the amplitude response is available, evaluating it against a column budget V costs 2^J*K*rho*V at the same width. The existing WSR1 keeps its genuine old row, baseline Hessian and new displacement Hessian. No small old row, complete-array compatibility, shape floor, actual forcing/image/mean or endpoint equality follows from this scalar lemma. In particular separate upper bounds on old and new norms cannot be subtracted to estimate the norm of their difference; an actual same-field difference identity is needed for that further conclusion.

## Two-phase and native verification gates

This packet freezes only the head and DAG after the exact Issue claim. The root alone writes main using current expected_sha and force=false. Both root and independent reader must fetch all actual published files and relevant parent/tree/claim evidence before the original proof role is released. A claim or immutable PRE alone is not that release.

A future public-import probe should query one complete type and one axiom report for each of the new theorem, original WPR1 and JetBudget.const_smul. Full print settings precede all six events. The actual source/provider resolution must identify the eventual candidate and pinned inputs; stale products or a copied private proof do not establish this named producer. Every actual event, command, exit and complete output must be recorded. The permitted actual axiom sets are subsets of propext, Classical.choice and Quot.sound, including an explicitly empty set; missing output is not empty output.

No proof body, native execution, inferred type, printed axiom set or native exit is present in this phase. The old WPR1 candidate remains subject to its own native validation. The exact PI1 input/index and execution-domain evidence are not silently relaxed for this additional module. TB01's 7474301099 registers one host-only capability probe and expressly does not activate a successor native queue. Original 89980/30241 exits remain UNKNOWN and old lock release unobserved. This window starts no replacement environment, staged binary, lock or worker. Whole lake build and the exact theorem remain separate open gates, and the original team continues.
