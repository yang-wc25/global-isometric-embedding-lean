import CriticalEmbedding.SignedPencils.P04.RegisteredRawBallResidualBudget

/-! # Buy the weak-column tolerance on the original normal spray

On the smooth graph-frame patch, the residual reader and the four-column
operator are regular by their actual constructions. The old character
and mask provide the spatial weights throughout the prescribed compact
raw and material set.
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
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances InnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

variable («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
  {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)

variable {N rest : ℕ}
local notation "Col" => (Eu 4 →L[ℝ] Eu N)
local notation "Raw" => (OldLine n → Col)
local notation "ISlow" => I.prod 𝓘(ℝ,ℝ)

theorem registered_graph_raw_ball_residual_budget (f : M → Eu N) (foot : Eu n → M) (pulse : Eu n → ℝ)
    (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ j x, 0<R j x) (hRs : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (χ j)) (hA : ∀ j, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A j))
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (hsf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (sf j)) (hds : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (ds j))
    (hr : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (raw j)) (primal : Basis (Fin n) ℝ (Eu n))
    (frame : ∀ a, Eu rest ≃ₗᵢ[ℝ] normalSpace (I:=I) f a) (W : Set M)
    (axes : ∀ i, ContMDiffOn I 𝓘(ℝ,Eu N) ∞
      (fun a => (frame a (EuclideanSpace.basisFun (Fin rest) ℝ i)).val) W)
    (U : Set (Eu n)) (openU : IsOpen U) (hfoot : ContMDiffOn 𝓘(ℝ,Eu n) I ∞ foot U)
    (range : MapsTo foot U W) (hp : ContDiffOn ℝ ∞ pulse U)
    (K : Set (Raw × Eu n)) (compact : IsCompact K) (inside : MapsTo Prod.snd K U) :
    let Ω := referenceNormalSprayGlobalFamily (I:=I) f (Prod.fst : M × ℝ → M) R χ A
    let φ := fun j => installedOptionalScalar «D» raw z j ∘ foot
    let mask := fun j => installedOptionalMask «D» sf ds j ∘ foot
    let B := fun j (a : Raw × Eu n) => Ω a.1 (foot a.2,pulse a.2) j
    let L := fun x => physicalFrameNormalReader (normalSpace (I:=I) f (foot x)) (frame (foot x))
    ∃ C : ℝ, 0<C ∧ ∀ η : ℝ, 0<η → ∃ width : ℝ, 0<width ∧
      ∀ (q : Raw) (c : Eu n) (s : ℝ), 0<s → s<width → ∀ y : Eu n, (q,c+s • y)∈K →
      ∀ h : Fin ((n+1).choose 2),
      let x := c+s • y
      let op := registeredSlowResidualBlock primal φ mask (fun j a => B j (q,a)) L h
      let phase := fun (v : Eu n) (i : OldLine n) => ((φ i (c+s • v)/s : ℝ) : Real.Angle)
      let col := fun v => op (c+s • v) (fun i => fourHarmonicAccelerationColumn (phase v i))
      let fast := ContinuousLinearMap.pi (fun i => (fderiv ℝ (φ i) x).smulRight (fourHarmonicAccelerationVelocity (phase y i)))
      ‖fderiv ℝ col y - (op x).comp fast‖ ≤ s*C ∧ s*C<η := by
  intro Ω φ mask B L
  let O : Set (Raw × Eu n) := univ ×ˢ U
  have op : IsOpen O := isOpen_univ.prod openU
  have sndU : MapsTo Prod.snd O U := fun _ hw => hw.2
  have hφ (j) : ContDiffOn ℝ ∞ (φ j) U :=
    ((installedOptionalScalar_smooth «D» raw z hr j).comp_contMDiffOn hfoot).contDiffOn
  have hm (j) : ContDiffOn ℝ ∞ (mask j) U :=
    ((installedOptionalMask_smooth «D» sf ds hsf hds j).comp_contMDiffOn hfoot).contDiffOn
  have hL₀ : ContDiffOn ℝ ∞ L U := physicalFrameNormalReader_smooth (fun x => normalSpace (I:=I) f (foot x))
    (fun x => frame (foot x)) U (fun i => ((axes i).comp hfoot range).contDiffOn)
  have hL : ContDiffOn ℝ ∞ (fun a : Raw × Eu n => L a.2) O := hL₀.comp contDiff_snd.contDiffOn sndU
  have hs : ContMDiffOn 𝓘(ℝ,Raw × Eu n) ISlow ∞ (fun a => (foot a.2,pulse a.2)) O :=
    (hfoot.comp contDiff_snd.contMDiff.contMDiffOn sndU).prodMk ((hp.comp contDiff_snd.contDiffOn sndU).contMDiffOn)
  have joint : ContDiffOn ℝ ∞ (fun a : Raw × Eu n => Ω a.1 (foot a.2,pulse a.2)) O :=
    ((native_reference_spray_contMDiff (I := I) f R χ A hf hi hR hRs hχ hA).comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk hs)).contDiffOn
  have hB (j) : ContDiffOn ℝ ∞ (B j) O := (contDiff_apply ℝ (fun _ : OldLine n => Col) j).comp_contDiffOn joint
  exact registered_raw_ball_residual_width primal φ mask B (fun a => L a.2) K O U compact
    (fun q hq => ⟨mem_univ _,inside hq⟩) op openU sndU hφ hm hB hL

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_graph_raw_ball_residual_budget
