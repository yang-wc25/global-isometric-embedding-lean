module

public import CriticalEmbedding.Coefficients.Continuation.ScalarJetSpray

/-! The actual derivative with respect to all independent finite spray parameters,
with the material point held fixed, at manuscript lines 1200–1217. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold
open scoped ContDiff

variable {E H M V J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The evaluation uses the actual manifold differential of each named scalar. -/
noncomputable def namedAffineJetAt (b : M → V) (x : M)
    (θ : J → ℝ × (V →L[ℝ] ℝ)) (j : J) : ℝ × (TangentSpace I x →L[ℝ] ℝ) :=
  ((θ j).1 + (θ j).2 (b x),
    (by exact mfderiv I 𝓘(ℝ, ℝ) (fun y => (θ j).1 + (θ j).2 (b y)) x :
      TangentSpace I x →L[ℝ] ℝ))

/-- Linear evaluation of the value and spatial first of one genuine scalar,
regarded as a function of its constant and functional parameters. -/
private noncomputable def scalarJetReadout (x : M) (v : V) (D : TangentSpace I x →L[ℝ] V) :
    (ℝ × (V →L[ℝ] ℝ)) →L[ℝ] (ℝ × (TangentSpace I x →L[ℝ] ℝ)) :=
  let pre : (V →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ D
  let pr := ContinuousLinearMap.snd ℝ ℝ (V →L[ℝ] ℝ)
  ((ContinuousLinearMap.fst ℝ ℝ (V →L[ℝ] ℝ)) + (ContinuousLinearMap.apply ℝ ℝ v).comp pr).prod
    (pre.comp pr)

/-- At every parameter, the parameter derivative of the genuine named
value-and-spatial-first map is onto the entire finite product of jet fibers. -/
theorem surjective_fderiv_namedAffineJetAt [Fintype J] [FiniteDimensional ℝ V]
    (b : M → V) (x : M) (hb : ContMDiff I 𝓘(ℝ, V) ∞ b)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, V) b x)) (θ : J → ℝ × (V →L[ℝ] ℝ)) :
    Function.Surjective (fderiv ℝ (namedAffineJetAt (J := J) (I := I) b x) θ) := by
  let D : TangentSpace I x →L[ℝ] V := mfderiv I 𝓘(ℝ, V) b x
  have hd : HasMFDerivAt I 𝓘(ℝ, V) b x D := (hb.mdifferentiableAt (by simp)).hasMFDerivAt
  let Q : (J → ℝ × (V →L[ℝ] ℝ)) →L[ℝ] (J → ℝ × (TangentSpace I x →L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi fun j =>
      (scalarJetReadout x (b x) D).comp (ContinuousLinearMap.proj j)
  have hQ : namedAffineJetAt (J := J) (I := I) b x = Q := by
    funext s j
    apply Prod.ext
    · rfl
    · let c := (s j).1
      let L := (s j).2
      have haff : HasFDerivAt (fun v : V => c + L v) L (b x) := L.hasFDerivAt.const_add c
      exact (haff.hasMFDerivAt.comp x hd).mfderiv
  have hsur : Function.Surjective (namedAffineJetAt (J := J) (I := I) b x) :=
    surjectiveNamedAffineScalarJets b x hb hinj
  rw [hQ] at hsur ⊢
  simpa only [Q.fderiv] using hsur

#print axioms surjective_fderiv_namedAffineJetAt

end CriticalEmbedding.Coefficients.Continuation
