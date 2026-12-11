import CriticalEmbedding.SignedPencils.P04.CarriedNamedHeldRows

/-! # The native original held operator at the physical terminal reading

The two primary material differentials and their integer angular
readings determine the original three-character harmonic. All codes,
site targets, the paid pulse and the measuring coupling belong to the
same native inventory. The resulting formula is on the original stress
fiber, including the mixed tangent products.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    IsClosed (symmetricSquareRelations X : Set (X ⊗[ℝ] X)) := Submodule.closed_of_finiteDimensional _
private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    NormedAddCommGroup (SymmetricSquare X) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Modes" => Fin 2 × Fin (count n)

theorem native_original_held_at_packet {Reg Res : Type*} [Fintype Reg] {Nmin : Fin 2 → ℕ}
    («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (mc : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) {lo hi : ℝ} (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (mark : PaidMark n M lo hi) (i : Fin («D».beforePulse+1))
    {Fib : Eu n → Type*} (T : TerminalFourierData Reg Res Modes (Eu n) Fib)
    (scale : ℝ) (x U V : Eu n) (u v : TangentSpace I mark.1)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let A := CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let base := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z mc «D».name ρ θ raw i x
    let pub := publicScalar axis z raw
    let read := fun (l : Fin (count n)) (h : Fin 3) => T.read (T.masterRow ((recv i,l),h))
    let diag := paidPulse (Fin.last «D».beforePulse) (ε,mark) i
    let ξ := mvfderiv I (fun y => solvedScalarFamily A sw base ε y i) mark.1
    (∀ l (h : Fin 2), DifferentiableAt ℝ (read l h.castSucc) x) →
    (∀ l (h : Fin 2), ((read l h.castSucc x / scale : ℝ) : Real.Angle) =
      publicAngle axis z.elementary (recv i) l h mark.2.1) →
    (∀ l (h : Fin 2), fderiv ℝ (read l h.castSucc) x U = mvfderiv I (pub (recv i) l h) mark.1 u ∧
      fderiv ℝ (read l h.castSucc) x V = mvfderiv I (pub (recv i) l h) mark.1 v) →
    NativeStress.nativeOriginalHeldOperator «D» raw z mc ρ θ donor sw δ C code ε mark (stressProductProbe _ u v) i =
      diag * (ξ u * ξ v) + δ * siteAmplitude A.target donor i mark.1 *
        ∑ l, C.mulVec (det i) l * ∑ h : Fin 3,
          -Real.cos (read l h x/scale) * fderiv ℝ (read l h) x U * fderiv ℝ (read l h) x V := by
  intro axis recv det A base pub read diag ξ primary angles firsts
  let ang := fun a l h (p : PaidMark n M lo hi) => publicAngle axis z.elementary a l h p.2.1
  have smooth (a l h) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a l h) :=
    linearMaterialPotential_smooth _ _ (fun _ => hr _)
  have each (l) := registered_public_harmonic_product (I:=I) (Prod.fst : PaidMark n M lo hi → M)
    ang pub (ε,mark) T (recv i) l x scale U V u v
    (fun h => (smooth _ _ h).mdifferentiableAt (by simp)) (primary l 0) (primary l 1) (angles l) (firsts l)
  change NativeStress.originalHeld (Prod.fst : PaidMark n M lo hi → M) A sw donor base recv
    (paidPulse (Fin.last «D».beforePulse)) δ C det (originalPublicHarmonic (I:=I) (Prod.fst : PaidMark n M lo hi → M) ang pub)
    (ε,mark) (stressProductProbe _ u v) i = _
  simp only [NativeStress.originalHeld,ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,originalSquare_product,smul_eq_mul]
  change diag * (ξ u * ξ v) + δ * siteAmplitude A.target donor i mark.1 *
    (∑ l, C.mulVec (det i) l * originalPublicHarmonic (I:=I) (Prod.fst : PaidMark n M lo hi → M) ang pub
      (ε,mark) (recv i) l (stressProductProbe _ u v)) = _
  apply congrArg (fun total : ℝ => diag * (ξ u * ξ v) + δ * siteAmplitude A.target donor i mark.1 * total)
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (fun t : ℝ => C.mulVec (det i) l * t) (each l).symm

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.native_original_held_at_packet
