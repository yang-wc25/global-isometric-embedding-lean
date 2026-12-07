import CriticalEmbedding.SignedPencils.P04.RegisteredPulsedResidualBudget
import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedColumnBudget

/-! # The two-scale budget on the actual registered weak packet

The reference sphere spray is evaluated at the incoming carried pulse.
Its positive energy profile runs around the same initial circle for
every incoming state. The fitted price applies to the actual packet
germ on the local normal-frame chart for all raw parameters.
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
local notation "ISlow" => (𝓘(ℝ,Eu n)).prod 𝓘(ℝ,ℝ)

theorem registered_carried_pulsed_residual_jet
    (D : NativeInventory IM M n pos) (raw : D.Inputs → M → ℝ) {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (P : M → Eu N) (foot : Eu n → M)
    (R χ₀ : OldLine n → M × ℝ → ℝ) (A₀ : OldLine n → M × ℝ → Col)
    (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ P) (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) P x))
    (hR : ∀ j x, 0<R j x) (hRs : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (χ₀ j)) (hA : ∀ j, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A₀ j))
    (normal : ∀ y j v, A₀ j y v∈normalSpace (I:=IM) P y.1)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (hsf : ∀ j, ContMDiff IM 𝓘(ℝ) ∞ (sf j)) (hds : ∀ j, ContMDiff IM 𝓘(ℝ) ∞ (ds j))
    (hr : ∀ j, ContMDiff IM 𝓘(ℝ) ∞ (raw j)) (b : Basis (Fin n) ℝ (Eu n))
    (frame : ∀ a, Eu rest ≃ₗᵢ[ℝ] normalSpace (I:=IM) P a) (W : Set M)
    (hframe : ∀ j, ContMDiffOn IM 𝓘(ℝ,Eu N) ∞ (fun a => (frame a (EuclideanSpace.basisFun (Fin rest) ℝ j)).val) W)
    (U : Set (Eu n)) (openU : IsOpen U) (hfoot : ContMDiffOn IM IM ∞ foot U) (range : MapsTo foot U W)
    (K : Set (Raw × Eu n)) (compact : IsCompact K) (inside : MapsTo Prod.snd K U)
    (data : Recipe M m k) (cols : InitialColumns M p m k) (F₀ : M → Eu p) (valid : cols.Valid (n:=n) data F₀)
    (hs : ContMDiff IM 𝓘(ℝ,Eu p) ∞ cols.spare) (hv : ∀ i, ContMDiff IM 𝓘(ℝ,Eu p) ∞ (fun x => data.weight i x • cols.weak i x))
    (hw : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (data.weight i)) (ha : ContMDiff IM 𝓘(ℝ) ∞ data.pulseAmplitude)
    (hψ : ContMDiff IM 𝓘(ℝ) ∞ data.pulsePhase) :
    let S := fun x => normalSpace (I:=IM) P (foot x)
    let Ω := referenceNormalSprayGlobalFamily (I:=IM) P (Prod.fst : M × ℝ → M) R χ₀ A₀
    let φ := fun j => installedOptionalScalar D raw z j ∘ foot
    let mask := fun j => installedOptionalMask D sf ds j ∘ foot
    let coord := fun x => physicalFrameNormalReader (S x) (frame (foot x))
    ∃ hn : ∀ q a j v, Ω q a j v∈normalSpace (I:=IM) P a.1,
    ∃ C₂ C₃ : ℝ, 0<C₂ ∧ 0<C₃ ∧ ∀ η : ℝ, 0<η → ∃ reserve : ℝ, 0<reserve ∧
    ∀ (r : FiniteInstallationFamily.Scale) (state : State M p), Carries (n:=n) F₀ state →
    ∀ (q₀ : Raw) (src : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) S)
      (base : FourPartData Ord (OldLabel n) Ax Modes Site (Eu n))
      (L : ∀ x, WithLp 2 (Eu (m+1) × S x) →ₗᵢ[ℝ] Eu p) (recv : Ax → Fin (m+1)),
      let pulse := fun x => data.pulseAmplitude (foot x)*‖pulseK data cols state (foot x,data.pulsePhase (foot x)/(r:ℝ))‖
      let B := fun j x => (Ω q₀ (foot x,pulse x) j).codRestrict (S x) (hn q₀ (foot x,pulse x) j)
      let T := registeredFourSlotData (registeredElectedFourier D raw z src foot) B
      let four := registeredOptionalInventory D sf ds foot base
      ∀ (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
        (χ : Fin m → M → ℝ) (w : Window (Register n) (Label four) Donor Copy n p p),
      (w.scale:ℝ)<reserve → (w.scale:ℝ)/(r:ℝ)<reserve → w.main=carriedMainPacket T four L recv →
      ∀ (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (acc : M → Eu p) (y : Eu n), (q₀,w.point y)∈K →
      (∀ᶠ v in 𝓝 y, ∀ i, axes v (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
        terminalWeakReader (L (w.point v)) (frame (foot (w.point v)) (EuclideanSpace.basisFun (Fin rest) ℝ i))) →
      let f := recipeTerminalFrame names data χ foot w.point axes acc
      ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
        (H : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ) (h : Fin ((n+1).choose 2)),
      let col := fun v => registeredPrimitiveResidual (registeredNamedGroupData names order w f rows slots b H first v) h
      let x := w.point y
      let phase := fun j => ((φ j x/(w.scale:ℝ) : ℝ) : Real.Angle)
      let M₀ := registeredSlowResidualBlock b φ mask (fun j v => Ω q₀ (foot v,pulse v) j) coord h
      let fast := ContinuousLinearMap.pi (fun j => (fderiv ℝ (φ j) x).smulRight (fourHarmonicAccelerationVelocity (phase j)))
      DifferentiableAt ℝ col y ∧ col y=M₀ x (fun j => fourHarmonicAccelerationColumn (phase j)) ∧
        ‖fderiv ℝ col y-(M₀ x).comp fast‖≤(w.scale:ℝ)*C₂+((w.scale:ℝ)/(r:ℝ))*C₃ ∧
        (w.scale:ℝ)*C₂+((w.scale:ℝ)/(r:ℝ))*C₃<η := by
  intro S Ω φ mask coord
  have hn (q₀ : Raw) (a : M × ℝ) (j : OldLine n) (v : Eu 4) : Ω q₀ a j v∈normalSpace (I:=IM) P a.1 := by
    change (referenceNormalSphereSpray (I:=IM) P Prod.fst (R j) (χ₀ j) (A₀ j) (q₀ j) 1 a).toContinuousLinearMap v∈_
    rw [LinearMap.coe_toContinuousLinearMap']
    exact referenceNormalSphereSpray_normal (I:=IM) P Prod.fst (R j) (χ₀ j) (A₀ j) (q₀ j) 1 a (normal a j) v
  refine ⟨hn,?_⟩
  let ψ := data.pulsePhase ∘ foot
  let initial := fun x θ => registeredInitialPulseAngle data cols F₀ (foot x) θ
  let B₀ := fun j (q₀ : Raw) x θ => Ω q₀ (foot x,initial x θ) j
  let O := (univ : Set (Raw × ℝ)) ×ˢ U
  have hφ j : ContDiffOn ℝ ∞ (φ j) U := ((installedOptionalScalar_smooth D raw z hr j).comp_contMDiffOn hfoot).contDiffOn
  have hm j : ContDiffOn ℝ ∞ (mask j) U := ((installedOptionalMask_smooth D sf ds hsf hds j).comp_contMDiffOn hfoot).contDiffOn
  have hc : ContDiffOn ℝ ∞ coord U := physicalFrameNormalReader_smooth S (fun x => frame (foot x)) U
    (fun j => ((hframe j).comp hfoot range).contDiffOn)
  have hslow : ContDiffOn ℝ ∞ ψ U := (hψ.comp_contMDiffOn hfoot).contDiffOn
  have hθ := registeredInitialPulseAngle_smooth data cols F₀ valid hs hw hv ha foot U hfoot
  have phys : ContDiffOn ℝ ∞ (fun a : (Raw × ℝ) × Eu n => initial a.2 (a.1.2 : Real.Angle)) O :=
    hθ.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn (fun _ hx => ⟨hx.2,mem_univ _⟩)
  have hx : ContMDiffOn 𝓘(ℝ,(Raw × ℝ) × Eu n) IM ∞ (fun a => foot a.2) O :=
    hfoot.comp contDiff_snd.contMDiff.contMDiffOn (fun _ ha => ha.2)
  have joint : ContDiffOn ℝ ∞ (fun a : (Raw × ℝ) × Eu n => Ω a.1.1 (foot a.2,initial a.2 (a.1.2 : Real.Angle))) O :=
    ((native_reference_spray_contMDiff P R χ₀ A₀ hf hi hR hRs hχ hA).comp_contMDiffOn
      ((contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn.prodMk (hx.prodMk phys.contMDiffOn))).contDiffOn
  obtain ⟨C₂,C₃,h₂,h₃,buy⟩ := registered_pulsed_residual_budget b φ mask B₀ coord ψ K U compact inside openU
    hφ hm hslow hc (fun j => (contDiff_apply ℝ (fun _ : OldLine n => Col) j).comp_contDiffOn joint)
  refine ⟨C₂,C₃,h₂,h₃,?_⟩
  intro η hη
  obtain ⟨res,hres,price⟩ := buy η hη
  refine ⟨res,hres,?_⟩
  intro r st carry q₀ src base L recv pulse B T four names order χ w narrow ratio actual axes acc y hy same
    f rows slots H first h col x phase M₀ fast
  have paid := price (r:ℝ) (w.scale:ℝ) r.property w.scale.property narrow ratio q₀ w.center y hy h
  have value v : initial v ((ψ v/(r:ℝ) : ℝ) : Real.Angle)=pulse v :=
    registeredInitialPulseAngle_carried data cols F₀ valid st carry (foot v) (ψ v/(r:ℝ))
  simp only [B₀,value] at paid
  let enter := fun v j => fourHarmonicAccelerationColumn ((φ j (w.point v)/(w.scale:ℝ) : ℝ) : Real.Angle)
  let model := fun v => M₀ (w.point v) (enter v)
  have germ : col=ᶠ[𝓝 y] model := by
    filter_upwards [same] with v hv
    have val := registered_carried_optional_primitive D raw z sf ds foot src B base L recv names order data χ
      (fun a => frame (foot a)) axes acc v w actual hv rows slots b H first h
    change registeredPrimitiveResidual _ h=M₀ (w.point v) (enter v)
    rw [show M₀ (w.point v) (enter v)=_ from registeredSlowResidualBlock_apply b φ mask _ coord h (w.point v) (enter v)]
    refine val.trans (Finset.sum_congr rfl fun j _ => ?_)
    let a := w.point v
    let t := enter v j
    have proj : (S a).orthogonalProjectionOnto (Ω q₀ (foot a,pulse a) j t)=B j a t :=
      (S a).orthogonalProjectionOnto_mem_subspace_eq_self (B j a t)
    exact congrArg (fun v => originalMaskedSquareEntry (terminalCovectorBasis b) (fun k => fderiv ℝ (φ k) a)
      (fun k => mask k a) j h • (frame (foot a)).symm v) proj.symm
  refine ⟨(show DifferentiableAt ℝ model y from paid.1).congr_of_eventuallyEq germ,germ.self_of_nhds,?_⟩
  rw [germ.fderiv_eq]
  exact paid.2

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_pulsed_residual_jet
