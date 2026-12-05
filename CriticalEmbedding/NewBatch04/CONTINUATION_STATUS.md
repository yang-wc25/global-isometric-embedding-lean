# H5 / K1–K3 continuation

This packet extends the published actual Hardy core
`1042c1f19e1c587b5d97c02a60f9ed671a4fe02f`. Its six production sources
contain 66 public handwritten declarations. The core's 88 declarations and
eleven sources remain a separate verified scope.

## Mathematical outputs and dependency edges

| Node | Source | Public declarations | Actual conclusion |
|---|---|---:|---|
| H5a | CompactCongruence | 20 | Thin original-window-6 bridge and compact-difference operations |
| H5b | MonomialToeplitz | 3 | Finite scalar Hardy polynomial multiplication modulo actual compacts |
| H5c | MatrixPolynomial | 2 | Finite rectangular matrix multiplication in the original coefficient order |
| K1 | ExteriorNumber | 15 | Actual Mathlib exterior creation, contraction, CAR and exterior Euler operator |
| K2 | PolynomialKoszul | 10 | Actual polynomial tensor differential square zero and contracting homotopy identity |
| K3 | DegreeProjections | 16 | Actual finite-rank orthogonal Hardy degree projections and shift intertwining |

Edges are `published CompactCommutators + core -> H5a -> H5b -> H5c`,
`Mathlib actual ExteriorAlgebra -> K1 -> K2`, and
`core HardyModel + CompactDiagonal -> K3`. No edge imports a draft owned by
another team. K1 and K2 use actual polynomial and exterior operators; their
public statements do not assume the CAR, Euler, square-zero or homotopy laws.

The K3 projections are actual continuous linear maps on the complete
coefficient Hilbert space. They are self-adjoint, mutually orthogonal,
finite-rank, and jointly detect every vector. Their shift and adjoint-shift
formulas include the degree-zero boundary. They do not assert convergence in
operator norm of finite sums of projections.

H5 uses a finite product topology for rectangular blocks, which is sufficient
for compactness. This product is not being used as a Hilbert orthogonal sum
for any adjoint claim. The generic multiplicative norm-limit adapter is for
endomorphisms on one space; the present rectangular conclusion is a finite
polynomial theorem. General continuous-symbol compression and its norm bound
are separate open analytic dependencies.

## Verification evidence

Each of the six production sources has an actual strict source compilation
receipt with matching source hash. H5's explicit Lake build exited 0 with
2526 jobs. H5's 25-target strict axiom check and K1/K2's joint 25-target strict
axiom check both exited 0 and matched every named public declaration, with
only subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The actual combined `lake build CriticalEmbedding.NewBatch04.ContinuationAll`
exited 0 with 2566 jobs (`logs/continuation-build01`). It replayed the existing
legacy-module style warnings in the published compact-commutator dependency
and its legacy adapter. K3's 16-target strict axiom check actually exited 0 at 17:38:51 UTC
on 2026-12-05 (`logs/k3-axioms01`). Its exact target list and source/log hashes
match, and all dependencies are standard Lean axioms. Thus all 66 public
declarations have complete strict source and native axiom evidence in
`CONTINUATION_MANIFEST.json`. The planned entry remains separate
from the project's default root, which currently defines the target
proposition rather than proving it.

## First core post-publication reproduction

All 88 first-core payload files were read in full at the immutable commit.
Their bytes and Git blobs matched. An isolated snapshot containing the
709 verified parent source/configuration files and these 88 payload files
then actually passed the combined core/default Lake target and a fresh
strict 88-target axiom process. All 797 files still matched their original
Git blobs afterward. See `READBACK_CORE.json` and
`logs/post-core-build.{log,json}`, `logs/post-core-axioms.{log,json}`.

## Continuing leaves excluded from this packet

K2b's same-degree explicit primitives and N1–N3's factorial normalization,
actual polynomial injection, dense image and algebraic tensor intertwining
are continuing work with separate preimplementation plans and claims.
B03 alone supplies CP14/CP14e and CP15, as recorded in
`OWNERSHIP_CORRECTIONS.md`; the withdrawn K4 drafts are not included.

Still open: sphere L² realization and its unitary coefficient map, the
completed Koszul operator and its harmonic kernel, the equivariant index,
the projective bundle obstruction, the real-pencil conclusion, and the
global embedding assembly. Theorem 1 is not proved, and no independently
verified fatal mathematical flaw has been found.
