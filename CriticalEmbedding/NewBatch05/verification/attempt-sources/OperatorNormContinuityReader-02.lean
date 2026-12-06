import CriticalEmbedding.NewBatch05.OperatorNormContinuity
import Mathlib.Analysis.InnerProductSpace.Subspace

noncomputable section

open Bundle
open CriticalEmbedding.NewBatch05

example
    {B F G : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V E : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
    [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle G E] :
    Continuous (fun t : TotalSpace (F →L[ℝ] G) (fun b => V b →L[ℝ] E b) => ‖t.2‖) :=
  continuous_hom_bundle_opNorm

example {B : Type*} [TopologicalSpace B] :
    Continuous (fun t : TotalSpace (ℝ →L[ℝ] ℝ)
      (fun b => Bundle.Trivial B ℝ b →L[ℝ] Bundle.Trivial B ℝ b) => ‖t.2‖) :=
  continuous_hom_bundle_opNorm (V := Bundle.Trivial B ℝ) (E := Bundle.Trivial B ℝ)

private abbrev ZeroModel := ↥(⊥ : Submodule ℝ ℝ)

example {B : Type*} [TopologicalSpace B] :
    Continuous (fun t : TotalSpace (ZeroModel →L[ℝ] ZeroModel)
      (fun b => Bundle.Trivial B ZeroModel b →L[ℝ] Bundle.Trivial B ZeroModel b) => ‖t.2‖) :=
  continuous_hom_bundle_opNorm (F := ZeroModel) (G := ZeroModel)
    (V := Bundle.Trivial B ZeroModel) (E := Bundle.Trivial B ZeroModel)

#print axioms CriticalEmbedding.NewBatch05.continuous_hom_bundle_opNorm
