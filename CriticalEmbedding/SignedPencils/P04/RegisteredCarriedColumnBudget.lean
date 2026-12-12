import CriticalEmbedding.SignedPencils.P04.RegisteredPhysicalMarkColumns
import CriticalEmbedding.SignedPencils.P04.RegisteredSplitColumnBudget

/-! # A uniform width for the actual carried residual jets

The global spray, its graph-frame reader and the elected optional
characters enter the same primitive registered column on a neighborhood
of each observation. The purchased angular scale therefore bounds its
true material derivative throughout the compact raw and spatial set.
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

open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar
variable {n m k q rest s t p : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M] [T2Space M] [CompactSpace M]
private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hp : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hp)) :=
  Fintype.ofFinite _
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Modes" => (Fin 2 × Fin (count n))
variable {Ord Ax Site Donor Copy : Type*} [Fintype Donor] [Fintype Copy]

open Filter Topology
variable {N : ℕ}
local notation "Col" => (Eu 4 →L[ℝ] Eu N)
local notation "Raw" => (OldLine n → Col)
local notation "ISlow" => ModelWithCorners.prod (𝓘(ℝ,Eu n)) (𝓘(ℝ,ℝ))

/-- Every point of the globally perturbed column family remains in the
same physical normal fiber, before choosing a pulse or an installation. -/
theorem registered_carried_normal_spray
    (P : M → Eu N) (R χ₀ : OldLine n → M × ℝ → ℝ) (A₀ : OldLine n → M × ℝ → Col)
    (normal : ∀ y j v, A₀ j y v ∈ normalSpace (I := IM) P y.1) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM) P (Prod.fst : M × ℝ → M) R χ₀ A₀
    ∀ (u : Raw) (a : M × ℝ) (j : OldLine n) (v : Eu 4), Ω u a j v ∈ normalSpace (I := IM) P a.1 := by
  intro Ω u a j v
  have val : Ω u a j v = referenceNormalSphereSpray (I := IM) P
      (Prod.fst : M × ℝ → M) (R j) (χ₀ j) (A₀ j) (u j) 1 a v := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
  rw [val]
  exact referenceNormalSphereSpray_normal (I := IM) P (Prod.fst : M × ℝ → M)
    (R j) (χ₀ j) (A₀ j) (u j) 1 a (normal a j) v

/-- The same ambient residual block computes the inverse-frame sum on
the actual normal columns. The input may depend on the earlier pulse. -/
theorem registered_normal_residual_assembly {J : Type*} [Fintype J]
    (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (S : Eu n → Submodule ℝ (Eu N)) (e : ∀ x, Eu rest ≃ₗᵢ[ℝ] S x)
    (G : J → Eu n → Col) (hn : ∀ j x u, G j x u ∈ S x)
    (h : Fin (Nat.choose (n+1) 2)) (x : Eu n) (r : J → Eu 4) :
    (∑ j, originalMaskedSquareEntry (terminalCovectorBasis b)
      (fun k => fderiv ℝ (φ k) x) (fun k => mask k x) j h •
        (e x).symm ((G j x).codRestrict (S x) (hn j x) (r j))) =
      registeredSlowResidualBlock b φ mask G (fun a => physicalFrameNormalReader (S a) (e a)) h x r := by
  rw [registeredSlowResidualBlock_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  have readColumn := physicalFrameNormalReader_apply_subtype (S x) (e x)
    ((G j x).codRestrict (S x) (hn j x) (r j))
  exact congrArg (fun u : Eu rest => originalMaskedSquareEntry (terminalCovectorBasis b)
    (fun k => fderiv ℝ (φ k) x) (fun k => mask k x) j h • u) readColumn.symm

theorem registered_carried_residual_jet_width
    («D» : NativeInventory IM M n pos) (raw : «D».Inputs → M → ℝ) {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (P : M → Eu N) (foot : Eu n → M) (pulse : Eu n → ℝ)
    (R χ₀ : OldLine n → M × ℝ → ℝ) (A₀ : OldLine n → M × ℝ → Col)
    (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ P) (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) P x))
    (hR : ∀ j x, 0<R j x) (hRs : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (χ₀ j)) (hA : ∀ j, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A₀ j))
    (normal : ∀ y j v, A₀ j y v∈normalSpace (I:=IM) P y.1)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (hsf : ∀ j, ContMDiff IM 𝓘(ℝ) ∞ (sf j)) (hds : ∀ j, ContMDiff IM 𝓘(ℝ) ∞ (ds j))
    (hr : ∀ j, ContMDiff IM 𝓘(ℝ) ∞ (raw j)) (b : Basis (Fin n) ℝ (Eu n))
    (frame : ∀ a, Eu rest ≃ₗᵢ[ℝ] normalSpace (I:=IM) P a) (W : Set M)
    (hframe : ∀ j, ContMDiffOn IM 𝓘(ℝ,Eu N) ∞ (fun a =>
      (frame a (EuclideanSpace.basisFun (Fin rest) ℝ j)).val) W)
    (U : Set (Eu n)) (openU : IsOpen U) (hfoot : ContMDiffOn 𝓘(ℝ,Eu n) IM ∞ foot U)
    (range : MapsTo foot U W) (hp : ContDiffOn ℝ ∞ pulse U)
    (K : Set (Raw × Eu n)) (compact : IsCompact K) (inside : MapsTo Prod.snd K U)
    (src : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n)
      (fun x => normalSpace (I:=IM) P (foot x)))
    (base : FourPartData Ord (OldLabel n) Ax Modes Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P (foot x)) →ₗᵢ[ℝ] Eu p)
    (recv : Ax → Fin (m+1)) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (data : Recipe M m k) (χ : Fin m → M → ℝ) :
    let S := fun x => normalSpace (I:=IM) P (foot x)
    let Ω := referenceNormalSprayGlobalFamily (I:=IM) P (Prod.fst : M × ℝ → M) R χ₀ A₀
    let F := registeredElectedFourier «D» raw z src foot
    let four := registeredOptionalInventory «D» sf ds foot base
    let φ := fun j => installedOptionalScalar «D» raw z j ∘ foot
    let mask := fun j => installedOptionalMask «D» sf ds j ∘ foot
    let coord := fun x => physicalFrameNormalReader (S x) (frame (foot x))
    ∃ hn : ∀ q x j v, Ω q (foot x,pulse x) j v∈S x,
    ∃ C : ℝ, 0<C ∧ ∀ η : ℝ, 0<η → ∃ width : ℝ, 0<width ∧ ∀ u : Raw,
      let G := fun j x => Ω u (foot x,pulse x) j
      let B := fun j x => (G j x).codRestrict (S x) (hn u x j)
      ∀ w : Window (Register n) (Label four) Donor Copy n p p, (w.scale:ℝ)<width →
      w.main=carriedMainPacket (registeredFourSlotData F B) four L recv →
      ∀ (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (y : Eu n), (u,w.point y)∈K →
      (∀ᶠ v in 𝓝 y, ∀ i, axes v (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
        terminalWeakReader (L (w.point v)) (frame (foot (w.point v)) (EuclideanSpace.basisFun (Fin rest) ℝ i))) →
      let f := recipeTerminalFrame names data χ foot w.point axes accel
      ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
        (H : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ) (h : Fin ((n+1).choose 2)),
      let col := fun v => registeredPrimitiveResidual (registeredNamedGroupData names order w f rows slots b H first v) h
      let x := w.point y
      let phase := fun j => ((φ j x/(w.scale:ℝ) : ℝ) : Real.Angle)
      let M₀ := registeredSlowResidualBlock b φ mask G coord h
      let fast := ContinuousLinearMap.pi (fun j => (fderiv ℝ (φ j) x).smulRight (fourHarmonicAccelerationVelocity (phase j)))
      DifferentiableAt ℝ col y ∧ col y=M₀ x (fun j => fourHarmonicAccelerationColumn (phase j)) ∧
        ‖fderiv ℝ col y-(M₀ x).comp fast‖≤(w.scale:ℝ)*C ∧ (w.scale:ℝ)*C<η := by
  intro S Ω F four φ mask coord
  have hn := registered_carried_normal_spray P R χ₀ A₀ normal
  refine ⟨fun u x j v => hn u (foot x,pulse x) j v,?_⟩
  obtain ⟨C,hC,buy⟩ := registered_graph_raw_ball_residual_budget (I := IM) «D» raw z P foot pulse R χ₀ A₀ hf hi hR hRs hχ hA
    sf ds hsf hds hr b frame W hframe U openU hfoot range hp K compact inside
  refine ⟨C,hC,?_⟩
  intro η hη
  obtain ⟨width,hw,small⟩ := buy η hη
  refine ⟨width,hw,?_⟩
  intro u G B w narrow actual axes accel y hy shared f rows slots H first h col x phase M₀ fast
  let enter := fun v j => fourHarmonicAccelerationColumn ((φ j (w.point v)/(w.scale:ℝ) : ℝ) : Real.Angle)
  let model := fun v => M₀ (w.point v) (enter v)
  have germ : col=ᶠ[𝓝 y] model := by
    filter_upwards [shared] with v hv
    have val := registered_carried_optional_primitive «D» raw z sf ds foot src B base L recv names order data χ
      (fun a => frame (foot a)) axes accel v w actual hv rows slots b H first h
    exact val.trans (registered_normal_residual_assembly b φ mask S (fun a => frame (foot a)) G
      (fun j a => hn u (foot a,pulse a) j) h (w.point v) (enter v))
  have hpoint : x∈U := inside hy
  have nbh := openU.mem_nhds hpoint
  have hφ j : ContDiffOn ℝ ∞ (φ j) U :=
    ((installedOptionalScalar_smooth «D» raw z hr j).comp_contMDiffOn hfoot).contDiffOn
  have hm j : ContDiffOn ℝ ∞ (mask j) U :=
    ((installedOptionalMask_smooth «D» sf ds hsf hds j).comp_contMDiffOn hfoot).contDiffOn
  have hc : ContDiffOn ℝ ∞ coord U := physicalFrameNormalReader_smooth S (fun a => frame (foot a)) U
    (fun j => ((hframe j).comp hfoot range).contDiffOn)
  have hsGraph : ContMDiffOn IM ISlow ∞ (fun a => (foot a,pulse a)) U :=
    hfoot.prodMk hp.contMDiffOn
  have hg : ContDiffOn ℝ ∞ (fun a => Ω u (foot a,pulse a)) U :=
    ((native_reference_spray_contMDiff (I := IM) P R χ₀ A₀ hf hi hR hRs hχ hA).comp_contMDiffOn
      ((contMDiffOn_const (c:=u)).prodMk hsGraph)).contDiffOn
  have hGj j : ContDiffOn ℝ ∞ (G j) U :=
    (contDiff_apply ℝ (fun _ : OldLine n => Col) j).comp_contDiffOn hg
  have hβ j : ContDiffOn ℝ ∞ (fderiv ℝ (φ j)) U := (hφ j).fderiv_of_isOpen openU (by simp)
  have diff := (registered_residual_scale_error b φ mask G coord h w.center (w.scale:ℝ) w.scale.property y
    (fun j => ((hm j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => ((hβ j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => ((hφ j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => ((hGj j).contDiffAt nbh).differentiableAt (by simp))
    ((hc.contDiffAt nbh).differentiableAt (by simp))).1
  refine ⟨(show DifferentiableAt ℝ model y from diff).congr_of_eventuallyEq germ,germ.self_of_nhds,?_⟩
  rw [germ.fderiv_eq]
  exact small u w.center (w.scale:ℝ) w.scale.property narrow y hy h

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_residual_jet_width
#print axioms CriticalEmbedding.SignedPencils.P04.registered_normal_residual_assembly
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_normal_spray
