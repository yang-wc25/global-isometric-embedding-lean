# Frozen witness on the same row space

Phase-one contract for `CriticalEmbedding/ThirdBatch06/FrozenWitness.lean`. Its only required project import is the batch's `CubicWitness`; the first package's immutable successful strict hash is `0702cee6d4c88b38023e6c8a71c0d137fea5f1a3aa97bcb1a11aee24d2654607`. No new source or elaboration of these headers at proposal time.

## Small local dependency graph

| Step | Requires | Produces |
| --- | --- | --- |
| F1 | `LinearMap.compLeft`, ordinary dual evaluation | The actual possibly nonlinear weighted reading of one row table |
| F2 | F1 data, `weightedReadings`, submodule map | A direction subspace inside the original row space, using the kernel of the actual freezing map |
| F3 | F1–F2 | An exact increment formula and full simultaneous level set for that same reading |
| F4 | F2, rank–nullity on the restricted operator and the freezing map | The exact dimension of the direction subspace from F3 |

The terminology “frozen” in F1 refers to the data available to its weight function: when the row table changes, those data and the weight are recomputed. The weights need no regularity for this algebraic result. The existing `F.compLeft ρ` is the row-reading map, so a new `linearRowReadings` declaration would duplicate Mathlib.

## Candidate Lean declarations

```lean
import CriticalEmbedding.ThirdBatch06.CubicWitness

namespace CriticalEmbedding.ThirdBatch06

variable {K S Y ρ J : Type*} [Field K]
  [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]

def frozenWeightedWitness (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) : J → K :=
  fun j => w j (F.compLeft ρ A) (fun a => q j (A a))

def frozenWitnessDirection (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) :
    Submodule K (ρ → S) :=
  let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
    (fun j => w j (F.compLeft ρ A))
  T.ker.map (F.ker.subtype.compLeft ρ)

theorem frozenWitnessJointFiber (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) :
    let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
      (fun j => w j (F.compLeft ρ A))
    (∀ d : ρ → F.ker,
      frozenWeightedWitness F q w (A + F.ker.subtype.compLeft ρ d) =
        frozenWeightedWitness F q w A + T d) ∧
      {B : ρ → S | F.compLeft ρ B = F.compLeft ρ A ∧
        frozenWeightedWitness F q w B = frozenWeightedWitness F q w A} =
        (fun h : ρ → S => A + h) '' (frozenWitnessDirection F q w A : Set (ρ → S))

theorem frozenWitnessJointFiber_finrank [Fintype ρ] [FiniteDimensional K S]
    (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) :
    let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
      (fun j => w j (F.compLeft ρ A))
    Module.finrank K (frozenWitnessDirection F q w A) +
        Module.finrank K T.range + Fintype.card ρ * Module.finrank K F.range =
      Fintype.card ρ * Module.finrank K S

end CriticalEmbedding.ThirdBatch06
```

F1–F3 allow both arbitrary row and label types; F4 requires only finitely many rows and a finite-dimensional original row space. No finiteness of Y or J or nonemptiness of the row, label, or space types is added. The translated level set passes through A, so F3 describes all nonempty levels by choosing any one solution on the level.

## Proof and reuse

For each row a, the actual coefficient F annihilates the included d(a), so all the wⱼ in F1 have exactly the value at A. Apply first qⱼ, then that same linear functional wⱼ, to the two summands in the row perturbation; this gives F3's first conjunct componentwise. If B has the same F-readings, put d(a)=B(a)−A(a) with the proof from their F-equality that d(a) lies in ker F. The increment identity and the equality of witness values give T d=0. Conversely any translated element of F2 arises from such a d, on which both readings agree. This proves the level-set equality for the two maps defined above.

The row inclusion (ker F)^ρ→S^ρ is injective, so `Submodule.equivMapOfInjective` identifies T.ker and F2. Rank–nullity on T gives dim(T.ker)+dim(range T)=dim((ker F)^ρ). `Module.finrank_pi_fintype` and finite sums evaluate this as |ρ| dim(ker F). Adding |ρ| dim(range F) and using rank–nullity on F gives F4. Its conclusion concerns the simultaneous level of F and the weighted witness. If the frozen values subsequently range freely, that variation must be allowed in the incidence parameter dimension.

For the P01.04.b consumer, S=X₀∩Wᵤ, F(Q)(ν)(p)=Q(bν,p), qⱼ(Q)=mⱼQ(βⱼ,βⱼ), and wⱼ(t)(y)=Σₐ(Λ(t_c(ν)(βⱼ))_{cν})ₐyₐ. The base rows themselves lie in S: Q⁰ₐ∈Uᵢ⊆K⊆X₀ and Q⁰ₐ∈Wᵤᵢ, hence Q⁰ₐ∈X₀∩Wᵤᵢ. Thus A=Q⁰ is a table in the stated domain. Then ker F=V₀ and F3 computes the original fixed-witness equations. Given the original producer's selected labels, the existing `weightedReadings_rank_fibers` bounds the very same T.range in F4. Restrictions to open frame/minor charts can only restrict these fibers. The original owner retains frozen-frame geometry, selection of independent labels, erasure and multipoint accounting, and all projective incidence and dimension arguments. `Submodule.dualRestrict_surjective` already proves restriction of duals onto a subspace, so this package introduces no wrapper for it.

For a different consumer expressed as an external base table Q⁰ plus row differences d, shifts in both kinds of readings must be retained. Write t=F(d), t⁰=F(Q⁰), u⁰ⱼ=(qⱼ(Q⁰ₐ))ₐ and w̃ⱼ(t)=wⱼ(t⁰+t). In this chart the actual j-th witness is w̃ⱼ(t)((qⱼ(dₐ))ₐ)+hⱼ(t), where hⱼ(t)=w̃ⱼ(t)(u⁰ⱼ). On a joint level with the same t, hⱼ(t) cancels from the equality of witness values. This explains how a translated chart uses the four signatures without silently discarding its offsets.

Existing `Coefficients.Continuation.verticalRank_of_tangentFiberCodimension` starts from information on a tangent kernel and is real and differential. `Stress.KernelGraphDifferential` concerns derivatives along a different fixed-energy parameter family. `Stress.SecondMarkRowRank` counts real named score spans. None supplies these exact joint level sets for an arbitrary weight function on the actual frozen table. Compare the published P01.04.b/c scopes before registration. These headers and proof sketches do not establish quantitative real strata, complex witness elimination, or the global theorem.
