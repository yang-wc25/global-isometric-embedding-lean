module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual scalar value and first variation in the Whitney spray at manuscript lines
1199–1209. The same affine function of the fixed smooth map realizes both data. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold
open scoped ContDiff

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An injective derivative of the common map at the tested point suffices to
prescribe the value and manifold differential by a single affine perturbation. -/
theorem existsAffineScalarJet (b : M → V) (x : M)
    (hb : ContMDiff I 𝓘(ℝ, V) ∞ b)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, V) b x))
    (u : ℝ) (α : TangentSpace I x →L[ℝ] ℝ) :
    ∃ (c : ℝ) (L : V →L[ℝ] ℝ),
      c + L (b x) = u ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => c + L (b y)) ∧
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => c + L (b y)) x α := by
  let D : TangentSpace I x →L[ℝ] V := mfderiv I 𝓘(ℝ, V) b x
  obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective
    (f := D.toLinearMap) hinj α.toLinearMap
  let L : V →L[ℝ] ℝ := l.toContinuousLinearMap
  have hLD : L.comp D = α := by
    ext v
    exact congrArg (fun a : Module.Dual ℝ (TangentSpace I x) => a v) hl
  let c : ℝ := u - L (b x)
  have hc : ContDiff ℝ ∞ (fun v : V => c + L v) := contDiff_const.add L.contDiff
  have hd : HasMFDerivAt I 𝓘(ℝ, V) b x D := (hb.mdifferentiableAt (by simp)).hasMFDerivAt
  have haff : HasFDerivAt (fun v : V => c + L v) L (b x) :=
    L.hasFDerivAt.const_add c
  refine ⟨c, L, sub_add_cancel _ _, hc.comp_contMDiff hb, ?_⟩
  rw [← hLD]
  exact haff.hasMFDerivAt.comp x hd

/-- Independent named parameters prescribe the whole list of actual jets at the
same spatial point. The application uses a finite index type of genuine
independent scalar fields. Derived readings use the already assigned parameters. -/
theorem surjectiveNamedAffineScalarJets {J : Type*} (b : M → V) (x : M)
    (hb : ContMDiff I 𝓘(ℝ, V) ∞ b)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, V) b x)) :
    Function.Surjective (β := J → ℝ × (TangentSpace I x →L[ℝ] ℝ))
      (fun θ : J → ℝ × (V →L[ℝ] ℝ) => fun j =>
      ((θ j).1 + (θ j).2 (b x),
        (by exact mfderiv I 𝓘(ℝ, ℝ) (fun y => (θ j).1 + (θ j).2 (b y)) x :
          TangentSpace I x →L[ℝ] ℝ))) := by
  intro target
  choose c L hvalue _hsmooth hjet using fun j =>
    existsAffineScalarJet b x hb hinj (target j).1 (target j).2
  refine ⟨fun j => (c j, L j), ?_⟩
  funext j
  exact Prod.ext (hvalue j) (hjet j).mfderiv

/-- At a positive cutoff the genuine supplementary field can have zero value
while the manifold differential of its product with the cutoff is prescribed. -/
theorem existsPositiveCutoffScalarJet (b : M → V) (x : M)
    (hb : ContMDiff I 𝓘(ℝ, V) ∞ b)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, V) b x))
    (ρ : M → ℝ) (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hpos : 0 < ρ x) (α : TangentSpace I x →L[ℝ] ℝ) :
    ∃ (c : ℝ) (L : V →L[ℝ] ℝ),
      c + L (b x) = 0 ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => c + L (b y)) ∧
      mfderiv I 𝓘(ℝ, ℝ) (fun y => ρ y * (c + L (b y))) x = α := by
  obtain ⟨c, L, hzero, hsmooth, hjet⟩ :=
    existsAffineScalarJet b x hb hinj 0 ((ρ x)⁻¹ • α)
  refine ⟨c, L, hzero, hsmooth, ?_⟩
  let dr : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ρ x
  have hdr : HasMFDerivAt I 𝓘(ℝ, ℝ) ρ x dr := hρ.hasMFDerivAt
  have hprod := (hdr.mul hjet).mfderiv
  change mfderiv I 𝓘(ℝ, ℝ) (fun y => ρ y * (c + L (b y))) x =
    ρ x • ((ρ x)⁻¹ • α) + (c + L (b x)) • dr at hprod
  simpa only [hzero, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    using hprod

#print axioms existsAffineScalarJet
#print axioms surjectiveNamedAffineScalarJets
#print axioms existsPositiveCutoffScalarJet

end CriticalEmbedding.Coefficients.Continuation
