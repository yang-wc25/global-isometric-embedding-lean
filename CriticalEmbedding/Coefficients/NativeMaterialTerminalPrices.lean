import CriticalEmbedding.Coefficients.NativeMaterialSpectralCharts

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ChartSpace" => (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (CriticalEmbedding.E n →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)


section ReachedTime

open _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing SliceCoordinates NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open Installation.FiniteInstallationFamily hiding Scale
open CriticalEmbedding.ThirdBatch06
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype SpectralRoomShared.formAddGroup

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "angles₀" s:arg x:arg => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let graph₁ := Reference.referenceGraph u height h₀
  let cols₀ := actualGraphColumns data₀ f u height h₀ hi door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ graph₁ radii slopes rp up
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation "fullAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg P₀:arg A₀:arg L₀:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ P₀ A₀ L₀
local notation "paidAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg e₀:arg k₀:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ e₀ k₀

local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ i.castSucc

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
local notation "fullFrame" inv₀:arg point₀:arg => recipeTerminalFrame names data₁ fraction inv₀ point₀
  (fun y => carried (inv₀ (point₀ y))) pulseVector

local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "electedField" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁
local notation "chartFourier" π₀:arg => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁ π₀
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength
local notation "Par" => Parameter


section OriginalNominalPacket

open Installation.FiniteInstallationFamily hiding Scale

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
local notation "RowCoord" => StressCoordinateModel n
local notation "Val₀" => ((RowCoord →L[ℝ] Paid₀)×(RowCoord →L[ℝ] Amb))
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "free₀" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
  weight bounded materialRad baseField spray parameter c
local notation "join₀" => joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
  (chartMaterialStressFrame j b c).symm.toContinuousLinearMap
local notation "Ω₀" => (chart₀).target ×ˢ (univ : Set (Vel×ℝ))
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "D₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

section TerminalRadiusCancellation

open CriticalEmbedding.Installation CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.FiniteInstallationFamily hiding Scale

section TerminalPacketPrices

open Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.NativeCircleJets Installation.DonorGramJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09

/-- The pointwise material inputs to the complete position estimate are
paid by the original integer masks, master code and unit residual
energies. These bounds precede the held strength, the selected slice
of the pulse, and the chosen final normal splitting. -/
theorem elected_terminal_packet_value_bound
    (sfReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (dsReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (dReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) :
    ∃ V>0,∀ (held:ℝ) (rat:Fin «D».beforePulse→ℝ) (pRat tRat:ℝ)
      (pulse:M→Icc (0:ℝ) 1) (B:M×ℝ→Arr)
      (fixedSpray:NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄
        (fun _ _=>1) B) (q₁:Parameter) (inv:Model→M)
      (Q₁:(y:Model)→Nrm (inv y) →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Fin («D».beforePulse+1)→Model→E (criticalDim n)) (x:Model),
      let H:=electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
        (fun _ _=>1) rat pRat tRat held
      let T:=electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄
        (fun _ _=>1) B fixedSpray (materialRawDecode q₁) pulse
      let cH:=terminalDebitChartData H inv
      let packet:=InstalledPacket.packet (terminalFourierChartData T inv) cH Q₁ axis
      (∀ i,‖axis i x‖=1) → ∀ i:InstalledPacket.Label cH,
        ‖packet.mask i x‖≤V ∧ ‖packet.transport i x‖≤V ∧ ‖packet.accel i x‖≤V := by
  classical
  obtain ⟨Lm,hm,mask⟩:=finite_material_scalar_bound (installedOptionalMask «D» sf ds)
    (fun i=>(installedOptionalMask_smooth «D» sf ds sfReg dsReg i).continuous)
  obtain ⟨Ld,hd,cut⟩:=finite_material_scalar_bound d (fun i=>(dReg i).continuous)
  let seedH:=electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
    (fun _ _=>1) (fun _=>1) 1 1 1
  let coef:=fun (i:Fin («D».beforePulse+1)) (l:PublicMode n)=>‖δ*seedH.code i l‖
  let Mcode:=∑ i,∑ l,coef i l
  have posCode:0≤Mcode:=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun l _=>norm_nonneg _
  have codeAt (i) (l):coef i l≤Mcode:=by
    exact (Finset.single_le_sum (f:=coef i) (fun _ _=>norm_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f:=fun k=>∑ j,coef k j)
        (fun k _=>Finset.sum_nonneg fun _ _=>norm_nonneg _) (Finset.mem_univ i))
  let V:=3+Lm+Ld+Mcode
  have triple:3≤V:=by dsimp [V];linarith
  have hV:0≤V:=by linarith
  have one:1≤V:=by linarith
  refine ⟨V,by linarith,?_⟩
  intro held rat pRat tRat pulse B fixedSpray q₁ inv Q₁ axis x H T cH packet unit i
  cases i with
  | inl a =>
    have p:‖(Q₁ x).toContinuousLinearMap‖≤1:=by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      change ‖Q₁ x u‖≤1*‖u‖
      rw [LinearIsometry.norm_map,one_mul]
    have pr:‖packet.transport (.inl a) x‖≤1:=by
      change ‖(Q₁ x).toContinuousLinearMap.comp (Q₁ x).toContinuousLinearMap.adjoint‖≤1
      apply ((Q₁ x).toContinuousLinearMap.opNorm_comp_le _).trans
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul p p (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have ene:(1/2:ℝ)*∑ k:Fin 2,(‖T.cosAccel a (inv x) k‖^2+‖T.sinAccel a (inv x) k‖^2)/
          (TerminalFourierData.harmonicOrder k:ℝ)^2=1:=by
      simpa only [one_pow] using electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code
        ord₄ (fun _ _=>1) B fixedSpray (materialRawDecode q₁) pulse a (inv x)
    have four:=unit_energy_fourier_values (T.cosAccel a (inv x)) (T.sinAccel a (inv x)) ene
    refine ⟨(mask a (inv x)).trans (by dsimp [V];linarith),pr.trans one,?_⟩
    change max ‖fun k:Fin 2=>Q₁ x (T.cosAccel a (inv x) k)‖
      ‖fun k:Fin 2=>Q₁ x (T.sinAccel a (inv x) k)‖≤V
    apply max_le
    · exact (pi_norm_le_iff_of_nonneg hV).mpr fun k=>by
        rw [LinearIsometry.norm_map];exact (four k).1.trans triple
    · exact (pi_norm_le_iff_of_nonneg hV).mpr fun k=>by
        rw [LinearIsometry.norm_map];exact (four k).2.trans triple
  | inr a =>
    have pr:‖packet.transport (.inr a) x‖≤1:=by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      change ‖(inner ℝ (axis a.1 x) u) • axis a.1 x‖≤1*‖u‖
      simpa only [norm_smul,unit,one_mul,mul_one] using
        (norm_inner_le_norm (axis a.1 x) u : ‖inner ℝ (axis a.1 x) u‖≤_)
    have word:‖H.masterAmplitude*H.code a.1 a.2.2.1‖≤V:=
      (codeAt a.1 a.2.2.1).trans (by dsimp [V];linarith)
    refine ⟨(cut a.2.1 (inv x)).trans (by dsimp [V];linarith),pr.trans one,?_⟩
    change max ‖fun k:Fin 2=>if k=0 then -(H.masterAmplitude*H.code a.1 a.2.2.1) • axis a.1 x
            else 0‖ ‖(0:Fin 2→E (criticalDim n))‖≤V
    refine max_le ((pi_norm_le_iff_of_nonneg hV).mpr ?_) (by simpa only [norm_zero] using hV)
    intro k
    by_cases h:k=0
    · simpa only [if_pos h,norm_smul,norm_neg,unit,mul_one] using word
    · simpa only [if_neg h,norm_zero] using hV


section OriginalChartPrices

open _root_.CriticalEmbedding.Endpoint Installation.TerminalMetricBudget.InstalledPacket

variable {I₁:Type*} [Fintype I₁] (atlas₁:BufferedScalarAtlas I₁ n M)
    (B₁:M×ℝ→FourColumnFamily n (ReferenceAmbient n))
    (spr₁:NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (materialPulseInterval 4).2.1.le
      (fun _ _=>1) B₁) (q₁:Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

local notation "WindowDebit₁" o:arg p:arg r:arg h:arg => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code
  σ weight weak fields (fun _ _=>1) o p r h
local notation "WindowTable₁" t:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄
  (fun _ _=>1) B₁ spr₁ (materialRawDecode q₁) t
local notation "pSource₁" a:arg => ((atlas₁.chart a).symm:Model→M)
local notation "chartTable₁" a:arg t:arg => terminalFourierChartData (WindowTable₁ t) (pSource₁ a)
local notation "chartDebit₁" a:arg o:arg p:arg r:arg h:arg => terminalDebitChartData (WindowDebit₁ o p r h) (pSource₁ a)
local notation "originDebit₁" a:arg => chartDebit₁ a (fun _=>1) 1 1 1
local notation "originTable₁" a:arg => chartTable₁ a (fun _ : M=>(⟨0,by simp⟩:Pulse))
local notation "currentWindow₁" a:arg => Window (Register n)
  (InstalledPacket.Label (originDebit₁ a)) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "currentSplit₁" => (∀ x:M,WithLp 2 (E («D».beforePulse+1)×Nrm x) →ₗᵢ[ℝ] E (criticalDim n))

private theorem common_terminal_cap {I:Type*} [Fintype I] (p:I→ℝ) (pos:∀ i,0<p i) :
    ∃ u>0,∀ i,u≤p i:=by
  classical
  have finite (F:Finset I):∃u>0,∀i∈F,u≤p i:=by
    induction F using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert a F ha ih=>
      obtain ⟨u,hu,small⟩:=ih
      refine ⟨min (p a) u,lt_min (pos a) hu,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hprior
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (small i hprior)
  obtain ⟨u,hu,small⟩:=finite Finset.univ
  exact ⟨u,hu,fun i=>small i (Finset.mem_univ i)⟩

/-- A single full terminal-position price on the purchased chart collars is fixed
before any held history. The history then determines two positive ceilings.
The phases, amplitudes, axes and terminal splitting in every accepted window
are those of the same elected physical packet. -/
theorem elected_original_atlas_terminal_price_before_history (J:ℕ)
    (U:PrefixChartCollars atlas₁ «D».beforePulse) (charge:ℝ) (chargeNN:0≤charge)
    (rawReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (sfReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (dReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (dsReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ bill>0,∀ hist:I₁→HistoryPrices,∃ ratioCap>0,∃ amplitudeCap>0,
      ∀ (a:I₁) (o:Fin «D».beforePulse→ℝ) (up rt held:ℝ) (t:M→Pulse)
        (L:currentSplit₁) (w:currentWindow₁ a),
        w.main=InstalledPacket.packet (chartTable₁ a t) (chartDebit₁ a o up rt held)
          (fun y=>terminalWeakReader (L ((pSource₁ a) y)))
          (fun i y=>terminalNamedAxis (L ((pSource₁ a) y)) i) →
        w.Valid J (tsupport (atlas₁.cutoff a)) (U.patch a) (fun _=>charge) → (hist a).Covers w →
        w.t≤ratioCap → w.μ≤amplitudeCap →
        JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill := by
  classical
  obtain ⟨V,positive,values⟩:=elected_terminal_packet_value_bound («D»:=«D»)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C)
    (code:=code) (seed:=seed) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) sfReg dsReg dReg
  have phase (a:I₁) (i):ContDiffOn ℝ ∞ (materialPhase (originTable₁ a) (originDebit₁ a) i) (U.patch a):=
    chart_reading_smooth (seed:=seed) (spray:=spr₁) (q:=materialRawDecode q₁) rawReg a
      (baseRow (originTable₁ a) (originDebit₁ a) i) (U.patch a) (U.patch_target a)
  have event (a:I₁) (i):ContDiffOn ℝ ∞ (materialEventPhase (originTable₁ a) (originDebit₁ a) i) (U.patch a):=by
    unfold materialEventPhase
    exact chart_reading_smooth (seed:=seed) (spray:=spr₁) (q:=materialRawDecode q₁) rawReg a _ _ (U.patch_target a)
  have buy (a:I₁):=exists_original_divided_terminal_price (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) J (materialPhase (originTable₁ a) (originDebit₁ a))
    (materialEventPhase (originTable₁ a) (originDebit₁ a)) (fun _=>charge) (tsupport (atlas₁.cutoff a))
    (U.patch a) (atlas₁.compactCutoff a) (U.patch_open a) (U.observes a) (phase a) (event a)
    (fun _=>chargeNN) V positive.le
  choose B hB before using buy
  let bill:=1+∑ a,B a
  refine ⟨bill,by dsimp [bill]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hB i).le)],?_⟩
  intro hist
  choose ratio hr amp ha accepted using fun a=>before a (hist a)
  obtain ⟨r,hr₀,rmin⟩:=common_terminal_cap ratio hr
  obtain ⟨s,hs,smin⟩:=common_terminal_cap amp ha
  refine ⟨r,hr₀,s,hs,?_⟩
  intro a o up rt held t L w main valid covered ratioSmall ampSmall
  have labels:=elected_packet_fixed_phases («D»:=«D») (seed:=seed) (spray:=spr₁) (q:=materialRawDecode q₁)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas₁) a t o up rt held L
  have price:=accepted a w (by rw [main];exact labels.1) (by rw [main];exact labels.2) valid covered
    (ratioSmall.trans (rmin a)) (ampSmall.trans (smin a)) (by
      intro i y hy
      rw [main]
      exact values held o up rt t B₁ spr₁ q₁ (pSource₁ a) (fun v=>terminalWeakReader (L ((pSource₁ a) v)))
        (fun i v=>terminalNamedAxis (L ((pSource₁ a) v)) i) (w.point y) (fun i=>terminalNamedAxis_norm _ _) i)
  have limit:B a≤bill:=by
    have h:=Finset.single_le_sum (fun i _=>(hB i).le) (Finset.mem_univ a)
    dsimp only [bill];linarith
  exact ⟨price.1,price.2.1.trans limit,fun j hj y hy=>(price.2.2 j hj y hy).trans limit⟩

end OriginalChartPrices

end TerminalPacketPrices
end TerminalRadiusCancellation

end OriginalNominalPacket
end ReachedTime

#print axioms elected_terminal_packet_value_bound
#print axioms elected_original_atlas_terminal_price_before_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
