# AH18: produce a family while preserving the actual reference chart

Frozen before implementation after the complete 341-comment review through
7444341971. The current synchronized main is this window's verified
239525aa85eddb4a3c1dcd0d220c53b2c5295433. The preceding 206-blob and 37-blob
foreign updates were retained exactly. Only ReferenceFamily/Chart.lean
(original proof agent) and ReferenceFamily/Quadratic.lean (root) are assigned.

## Existing ownership and exact reuse

The original SignedPencils/PROOF_BLUEPRINT.md assigns physical Schur/root/graph,
speed/sign persistence to P05.02.d and the actual elected opening to
P04.02.c/P04.03.b. Those producers remain with their original owner.
P05.02.b concerns the fixed-mark finite angular order. This new node supplies
a generic reference-preserving chart for an already supplied smooth ordinary
equation; it does not construct that physical equation or an elected opening.

The published P04.exists_smooth_schur_family_lift has a fixed S:E to F and
varies only its target with free coordinates zero. It does not provide the
family claimed here. P04.smoothNear_implicit_branch in
SignedPencils/P04/SmoothImplicitPatch.lean does provide the common smooth
neighborhood of an already selected implicit root and must be reused
directly. Mathlib ImplicitContDiff.implicitFunction and its actual local
uniqueness theorem select the root. The B01 AH9/AH13 actual host supplies
the reference chart, ambient readout and original quadratic detection.

## AH18a — Chart.lean — proof agent

Public name: `exists_reference_preserving_submersion_family`.

D is a complete real normed parameter space. E, F and Z are finite-dimensional
real normed spaces. Set x0=sigma0(z0). Inputs are:

- R:D times E to F, an open O containing (p0,x0), and ContDiffOn real infinity R O;
- sigma0:Z to E analytic at z0 and Psi:E to Z analytic at x0;
- (z maps R(p0,sigma0(z))) equals zero as a germ at z0;
- Psi composed with sigma0 equals the identity as a germ at z0;
- the actual derivative of x maps R(p0,x) at x0 is surjective;
- finrank(E)=finrank(F)+finrank(Z).

Return one total psi:D times Z to E and open U,W,X with p0 in U, z0 in W,
x0 in X and U times X contained in O. On U times W the actual psi is
jointly ContDiffOn real infinity. For every p in U and z in W:

- psi(p,z) belongs to X;
- R(p,psi(p,z))=0 and Psi(psi(p,z))=z;
- for every x in X,
  [R(p,x)=0 and Psi(x)=z] iff [psi(p,z)=x].

For every z in W, psi(p0,z)=sigma0(z), and the actual reference slice of
psi is AnalyticOnNhd on W. The material parameter is never reselected.

Proof dependencies are explicit. Differentiate the two reference germs to
get dR dSigma=0 and dPsi dSigma=id. Given (f,z), select u with dR(u)=f and
correct it by dSigma(z-dPsi(u)); this proves (dR,dPsi) surjective. The stated
dimension equality then gives its genuine continuous linear equivalence.
No completed derivative is assumed invertible as an extra input. Apply the
existing implicit-function machinery to
((p,z),x) maps (R(p,x),Psi(x)-z), then the published smoothNear_implicit_branch
to obtain a common open smooth domain. Shrink by true product neighborhoods
and the actual local uniqueness neighborhood. The original sigma0 solves
the same equation on the reference fiber, so uniqueness identifies the
same psi with sigma0 on W. This supplies reference angular analyticity.

The CompleteSpace D requirement is the existing P04/Mathlib API requirement;
the actual finite-dimensional low-data parameter spaces satisfy it. It is
not an additional premise of the global prescribed-metric theorem.

## AH18b — Quadratic.lean — root

Public name: `exists_reference_preserving_quadratic_family`.

Keep the AH18a hypotheses and add an open B containing z0 on which every
nonzero original Q:QuadraticForm real (real times E) has nonzero germ
z maps Q(1,sigma0(z)) at every mark. Take AH18a once and shrink only its W
by B. Return its same U,X,psi, all zero/readout/uniqueness equations and
joint smoothness, W subset B, and for every x in W and every nonzero Q,
the actual reference reading Q(1,psi(p0,-)) has nonzero germ at x.
The proof uses equality on the open W to transport the germ, not a second
existentially selected chart. Reference analyticity is retained.

This produces the actual smooth family input required by AH10/AH16 once
the original owner supplies R and its physical zero/corank identity.
Ordinary submersion alone does not imply quadratic detection: a linear zero
plane is a counterexample to that stronger claim. Therefore the thin leaf
must retain the genuine detection certificate of the reference AH9/AH13 host.

No physical R construction, sign/ratio/weak-frame estimate, matrix square
root or probability law is claimed. This scope is excluded from UnitMeasure,
GramFamily and FamilySublevel. At registration it has no Lean implementation
or compilation success. The same three direct agents continue, with no
descendants, branches, force-pushes or scheduled jobs.
