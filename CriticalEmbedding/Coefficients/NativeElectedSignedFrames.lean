import CriticalEmbedding.Coefficients.NativeElectedPencilFrame
import CriticalEmbedding.Coefficients.NativeMaterialSignedGroups

/-! Definite planes for arbitrary nominated stresses of the actual
terminal frame. Its axes are chosen from the original normal splitting
before all graph histories and material chart contractions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable (D : NativeInventory IM M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := Model) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeElectedSignedFramesCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos D.name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x
local notation "angles₀" s x => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

/-- Signed planes in the true cotangent fiber, on either side of each
nonzero stress in the residual kernel. This uses the inertia already
elected on the original physical held map. -/
theorem materialKernel_sign_planes {lo hi : ℝ}
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
    (signs : originalMaterialSigns D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε)
    (k : PaidMark n M lo hi) :
    let K := materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code (f := f) radius B q k
    ∀ t : K,t≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ V : Submodule ℝ (TangentSpace IM k.1 →L[ℝ] ℝ),finrank ℝ V=n/9 ∧
        ∀ u∈V,u≠0 → 0<sign*originalSquare (I := IM) k.1 u t.val := by
  intro K t nonzero sign hsign
  let G := nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε k
  have held : t.val∈G.ker := by
    obtain ⟨v,_,hv⟩ := t.property
    exact hv ▸ v.property
  let v : G.ker := ⟨t.val,held⟩
  let Q := originalHeldFormsEquiv k.1 G v
  have hQ : Q≠0 := by
    intro zero
    have hv : v=0 := (originalHeldFormsEquiv k.1 G).map_eq_zero_iff.mp zero
    exact nonzero (Subtype.ext (congrArg Subtype.val hv))
  obtain ⟨pos,neg⟩ := signs k Q hQ
  have index : n/9≤signedInertiaIndex Q.val.toQuadraticMap sign := by
    have hk : n/9≤n/8 := by omega
    rcases hsign with rfl | rfl
    · obtain ⟨V,hd,hV⟩ := exists_finrank_eq_sigPos_and_posDef Q.val.toQuadraticMap
      apply (hk.trans pos).trans
      rw [← hd]
      apply definite_testPlane_finrank_le_index Q.val.toQuadraticMap 1 V
      intro x hx hne
      have hp : 0 < Q.val.toQuadraticMap x :=
        hV (⟨x,hx⟩ : V) (fun h => hne (congrArg Subtype.val h))
      simpa only [one_mul] using hp
    · obtain ⟨V,hd,hV⟩ := exists_finrank_eq_sigNeg_and_negDef Q.val.toQuadraticMap
      apply (hk.trans neg).trans
      rw [← hd]
      apply definite_testPlane_finrank_le_index Q.val.toQuadraticMap (-1) V
      intro x hx hne
      have hp := hV (⟨x,hx⟩ : V) (fun h => hne (congrArg Subtype.val h))
      change 0 < -Q.val.toQuadraticMap x at hp
      simpa only [neg_one_mul] using hp
  obtain ⟨V,dim,good⟩ := exists_definite_testPlane_of_index Q.val.toQuadraticMap sign index
  refine ⟨V,dim,?_⟩
  intro u hu ne
  have same : Q.val.toQuadraticMap u=originalSquare (I := IM) k.1 u t.val :=
    originalHeldForms_diagonal k.1 G v u
  rw [←same]
  exact good u hu ne

section Complete

local notation "Rows" => Fin (D.beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(D.beforePulse+1))

variable (σ : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E (D.beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (D.beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe D raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak mem₄

variable (radii : Fin D.beforePulse → Scale) (slopes : Fin D.beforePulse → ℝ) (rp : Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ D.beforePulse, ProjectionDoor (n := n) (states j).F (states (j+1)).F)
local notation "endState" => states (D.beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap (D.beforePulse+1)
local notation "prior" => states D.beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap D.beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin D.beforePulse => donorFraction σ target₀ i.castSucc

local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → Arr)
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord₄ materialRad baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] Amb)) → ℝ)
  (ord : Fin D.beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "rot₀" => materialRawDecode (n := n) parameter
local notation "electedField" => electedSliceColumn D raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rot₀ time₁
local notation "chartFourier" π => electedChartFourier D raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rot₀ time₁ π
local notation "debit" => electedInnerDebit D raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength

/-- Choose the local horizontal frame and every measured and spare axis
from the actual graph. The physical kernel and both original signed
planes then work for every later terminal scale and chart point. -/
theorem exists_signed_placed_frame (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (rad : ℝ)
    (geom : ElectedPulseGeometry D raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b D raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (signs : originalMaterialSigns D raw z m ρ θ d ds δ C code
      (lo := materialPulseLower 4) (hi := materialPulseUpper 4) ε) (x₀ : M) :
    let patch := {x : M | ‖(Nrm x).starProjection-(Nrm x₀).starProjection‖<1}
    let names := completeOutputOrder D.beforePulse ((2*n-1)-n)
    IsOpen patch ∧ x₀∈patch ∧
    ∃ basis : ∀ x,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
    ∃ observer : M → CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] Amb,
      ContMDiffOn IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] Amb) ∞ observer patch ∧
      (∀ x∈patch,observer x=(Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) ∧
    ∃ S : ∀ x,CriticalEmbedding.E ((D.beforePulse+1)+((2*n-1)-n)) →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x,
      recipeInitialColumns names graph₀ S graphCols.weak=graphCols ∧
      ∀ (c : M) (center : Model) (s : Scale) (y : Model) (hy : center+(s:ℝ) • y∈(extChartAt IM c).target),
        let inv := (extChartAt IM c).symm
        let point := fun v : Model => center+(s:ℝ) • v
        let r := point y
        let x := inv r
        let hx := (extChartAt IM c).map_target hy
        let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
        let T := chartFourier inv
        let H := materialChartDebit debit inv
        let L := fun v : Model => splitAt (inv v)
        let packet := carriedMainPacket T H L id
        let carry := recipeCarriedAxes graph₀ S endState endCarry
        let pulseVector := fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*data₁.pulsePhase x)
        let F := recipeTerminalFrame names data₁ fraction inv point (fun u => carry (inv (point u))) pulseVector
        let full := installedFrameContraction b hx (fun v w =>
          F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
        ElectedPencilAt D raw z m ρ sf θ d ds ε δ C code materialRad baseField b ord₄ imm parameter mark full.ker ∧
        Surjective full ∧ finrank ℝ full.ker=n ∧
          ∀ t : full.ker,t≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
          ∃ V : Submodule ℝ (TangentSpace IM x →L[ℝ] ℝ),finrank ℝ V=n/9 ∧
            ∀ u∈V,u≠0 → 0<sign*originalSquare (I := IM) x u t.val := by
  intro patch names
  obtain ⟨openPatch,atCenter,basis,observer,smooth,obs,S,same,horizontal⟩ :=
    exists_inner_complete_frame (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ)
      (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight) (u := u)
      (height := height) (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door)
      (weak := weak) (hw := mem₄) (hw₁ := bound₄) (hunit := unit₄) names href imm x₀
  refine ⟨openPatch,atCenter,basis,observer,smooth,obs,S,same,?_⟩
  intro c center s y hy inv point r x hx mark T H L packet carry pulseVector F full
  obtain ⟨ker,onto,dim,_⟩ := electedFrame_rank (D := D) (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (fields := fields)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (Radii := Radii) (baseField := baseField) (spray := spray) (parameter := parameter)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  have ambient : full.ker=materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code
      materialRad baseField rot₀ mark := ker.trans
    (electedSlice_ambient_kernel D raw z m ρ sf θ d ds ε δ C code materialRad baseField
      (materialPulseInterval 4).2.1 spray rot₀ pulse₁ x (angles₀ s x))
  refine ⟨?_,onto,dim,?_⟩
  · rw [ambient]
    exact OriginalFourRotation.pencil_at D raw z m ρ sf θ d ds ε δ C code materialRad baseField b ord₄ imm
      parameter rot mark
  · rw [ambient]
    exact materialKernel_sign_planes D raw z m ρ sf θ d ds ε δ C code materialRad baseField rot₀ signs mark

end Complete

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
