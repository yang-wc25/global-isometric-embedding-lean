import CriticalEmbedding.Feedback.ActualAdmission
import CriticalEmbedding.Feedback.IntegralDepth
import CriticalEmbedding.Feedback.MeanGram
import CriticalEmbedding.Feedback.PricedObstruction

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe uraw
variable {n q : ℕ} {M : Type uraw} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
section RegisteredOuterAction
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 72000000

section RegisteredPaidVisit
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

/-- A common purchase for the two actual test readings and the real
and imaginary sections. The same charge works with the operator norms
retained for iteration and with all four readings taken directly. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_paid_visit
    (shell : cbk.originalOuterShell) (J N : ℕ) (rect : Finset (ℕ × ℕ))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (nn : ∀ k l, 0 ≤ fee k l)
    (K Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice : ℝ) :
    ∃ cap : ℝ, 0 ≤ cap ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ rate : ℝ, (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate freq) →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      ∀ {J₀ : ℕ} {τ R₁ : ℝ}, PurchasedNormalRowBounds N₁ met J₀ P.window τ R₁ invoice →
      ∀ {ord : ℕ} {Z : Set X} {ℓ Δ R₀ F₀ E₀ : ℝ},
      PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (ob.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (P.window ∩ ob.target)
        Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → ∀ lp : 0 < ℓ, ℓ ≤ 1 → 0 < cG →
      let width : {s : ℝ // 0<s} := ⟨ℓ,lp⟩
      ∀ {d₀ mesh : {s : ℝ // 0<s}} {r₁ : ℝ} {z : X},
      (d₀:ℝ) ≤ mesh → (mesh:ℝ) ≤ r₁ → (d₀:ℝ) ≤ ℓ →
      let U := ball z (2*r₁)
      U ⊆ P.window → U ⊆ Z →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      let basis := (P.registered_visit_basis c room).toBasis
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v := (1+ordinaryPhysicalRowPrice 2 W)^2
      ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (h₀ gain : ℝ),
      0 < h₀ → h₀ ≤ 1 → 0 < ρ₀ → gain ≤ (N:ℝ)*par.β → 4*(ρ₀^N)⁻¹ ≤ B₀ →
      r₁ ≤ 4*ℓ → r₁ ≤ B₀*ℓ*h₀^gain →
      ∀ χ : X → ℝ, ForcingJet (J+1) mesh U U χ Cχ → 0 ≤ K →
      (∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) 1)) →
      (∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) (-1))) →
      (c ∉ U → ∀ y : X, c+(d₀:ℝ) • y ∈ tsupport χ → ρ₀*h₀^(-par.β) ≤ ‖y‖) →
      (∀ y : X, c+(d₀:ℝ) • y ∈ tsupport χ → ‖y‖ < ρ₀*h₀^(-par.β) →
        χ =ᶠ[𝓝 (c+(d₀:ℝ) • y)] fun _ => 1) →
      tsupport χ ⊆ U → HasCompactSupport χ →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * h₀^par.η)
      ∀ (A B : SchwartzMap X ℂ) (input : Fin 2 → SchwartzMap X ℂ)
        (L₀ : StrongDual ℝ V →L[ℝ] StrongDual ℝ X)
        (r₀ s₀ : SchwartzMap X (StrongDual ℝ V))
        (a b : SchwartzMap X (StrongDual ℝ X)),
      (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) →
      L₀ = mixedStressRangeSection N₁.stress (N₁.row c) ξ →
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ V)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) L₀
      (∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
      ∀ value : ℝ, 0 ≤ value →
      ∀ F : SchwartzMap X (V →L[ℝ] ℂ),
      (∀ y q, F y q = -P.ordinaryDoubleKernelRemainder j c y t q d₀ A B a b χ) →
      let request := registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) J
      (∀ i, (request.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤ max 1 ‖evaluate i‖*value) →
      (request.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) r₀ ≤ ‖re‖*value →
      (request.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) s₀ ≤ ‖im‖*value →
      rect.sup Prod.fst+N ≤ J → rect.sup Prod.snd ≤ J →
      let outgoing := cap*h₀^(-par.η)*h₀^gain*value
      let test := fun i => (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) F)
      let realPart := (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM re F)
      let imagPart := (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM im F)
      0 ≤ outgoing ∧
      (∀ i, test i ≤ ‖evaluate i‖ * outgoing) ∧ realPart ≤ ‖re‖ * outgoing ∧ imagPart ≤ ‖im‖ * outgoing ∧
      (∀ i, test i ≤ outgoing) ∧ realPart ≤ outgoing ∧ imagPart ≤ outgoing := by
  classical
  obtain ⟨Ksec,Kact,W₀,T,cap₀,ns,nk,_,nt,nc,pay⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_visit_price
      (parameter:=parameter) (cbk:=cbk) shell J N rect ids fee nn K Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice
  obtain ⟨left,_,leftPaid⟩ := OriginalTerminalTemplates.originalOuterShell.registered_left_price
    (parameter:=parameter) (cbk:=cbk) shell
  let «D» := max 1 (max left (max ‖Complex.reCLM‖ ‖Complex.imCLM‖))
  have one : 1 ≤ «D» := le_max_left _ _
  have nd := zero_le_one.trans one
  refine ⟨«D»*cap₀,mul_nonneg nd nc,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t
    P N₁ ob room J₀ τ R₁ purchased ord Z ℓ Δ R₀ F₀ E₀ geo rows order lp small cg width
    d₀ mesh r₁ z fits within narrow U inside sample field addr physical ξ β V tests basis
    evaluate re im pair W u v stage par h₀ gain hp ha np buy price short fine χ cut hk
    pos neg far flat held compact gap A B input L₀ r₀ s₀ a b cost eqn H er ei invFee paid
    value start F read request slots realB imagB moments orders outgoing test realPart imagPart
  obtain ⟨factor,proj,moving,bill⟩ := pay bank rooms part trace rate early i j c hc t
    purchased geo rows order lp small (d₀:=d₀) (r₁:=r₁) (z:=z) (fits.trans within) narrow inside sample
  obtain ⟨angle,sec⟩ := bill h₀ par.η hp ha par.eta_pos.le
  obtain ⟨budget,m,f₀,split,wide,variation,exterior⟩ := registered_fine_old_cell_split
    (u:=z) (c:=c) (d:=d₀) (mesh:=mesh) (w:=width) N hp ha np buy price within short fine χ far
  have domain : U ⊆ P.window ∩ ob.target := fun _ hy =>
    ⟨inside hy,N₁.inside (P.inDomain (inside hy))⟩
  have gram : twoColumnGram W = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian addr) pair.1 pair.2
      physical.2.2.1 physical.2.2.2.1 physical.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram W).PosDef := gram.symm ▸ physical.2.2.2.2.2.2.1
  have pg : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos (abs_pos.mpr (spectralMinus_neg (gramDet_pos_of_posDef W definite)).ne)
      (Real.rpow_pos_of_pos hp _))
  have hu : 0 ≤ u := by dsimp only [u,ordinaryPrimitiveGramPrice]; positivity
  have hv : 0 ≤ v := sq_nonneg _
  let shift := T*(if c ∈ U then 4*(r₁/ℓ) else 2)
  have same : site.reference ∘ (ob.symm : X → M) =
      (site.scale:ℝ) • (site.G ∘ (ob.symm : X → M)) := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (site.reference (ob.symm x))).symm
  have visit := P.registered_primary_weighted_visit_scaled j c t A B a b χ
    (J:=J) (d:=d₀) (width:=width) (gate:=mesh) (U:=U) (K:=K) (C:=Cχ)
    basis tests (T:=fun _ => T) (shift:=fun _ => shift)
    (site.G ∘ (ob.symm : X → M)) (site.scale:ℝ) site.scale.property.ne' same
    geo isOpen_ball domain sample order lp cg narrow small fits cut hk pos neg
    ids fee nn input er ei (invFee:=invFee) paid hu hv pg cost
    par h₀ gain ρ₀ B₀ W₀ Ksec Kact hp ha np ns nk N m f₀ split buy budget wide
    (fun _ => variation T nt) exterior flat held compact r₀ s₀ value start F read
    angle slots realB imagB (sec A B input L₀ r₀ s₀ a b cost eqn paid) proj moving rect moments orders
  have no : 0 ≤ outgoing := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg nd nc)
    (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg hp.le _)) start
  have enlarge {x y f : ℝ} (le : f ≤ cap₀) (nf : 0 ≤ f*h₀^(-par.η)*h₀^gain*value)
      (nx : 0 ≤ x) (bound : x ≤ «D») (raw : y ≤ x*(f*h₀^(-par.η)*h₀^gain*value)) :
      y ≤ x*outgoing ∧ y ≤ outgoing := by
    have scale : «D»*(f*h₀^(-par.η)*h₀^gain*value) ≤ outgoing := by
      unfold outgoing
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le nd)
          (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg hp.le _)) start
    exact ⟨raw.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left nf one).trans scale) nx),
      raw.trans ((mul_le_mul_of_nonneg_right bound nf).trans scale)⟩
  have evD (l : Fin 2) : ‖evaluate l‖ ≤ «D» := by
    have cap : ‖evaluate l‖ ≤ ‖tests l‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro g
      exact (g.le_opNorm (tests l)).trans_eq (mul_comm _ _)
    exact cap.trans ((leftPaid bank (rooms i.val) (trace i.val) j c room t l).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have comp (g : ℂ →L[ℝ] ℝ) : ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) g‖ ≤ ‖g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    exact g.opNorm_comp_le f
  have reD : ‖re‖ ≤ «D» := (comp Complex.reCLM).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have imD : ‖im‖ ≤ «D» := (comp Complex.imCLM).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have scalar (l : Fin 2) := enlarge factor visit.2.1 (norm_nonneg (evaluate l)) (evD l) (visit.2.2.1 l)
  have realPaid := enlarge factor visit.2.1 (norm_nonneg re) reD visit.2.2.2.1
  have imagPaid := enlarge factor visit.2.1 (norm_nonneg im) imD visit.2.2.2.2
  exact ⟨no,fun l => (scalar l).1,realPaid.1,imagPaid.1,fun l => (scalar l).2,realPaid.2,imagPaid.2⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_paid_visit
end RegisteredPaidVisit

end RegisteredOuterAction
/-- Each partition of this book inherits the same charge before the
amplitude, the two bands and the angular tables are selected. -/
def OriginalTerminalTemplates.registeredActualFields
    (cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k ↦ nativeSamplingUnitBall k) r) : Prop :=
    ∃ K>0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
      (∀ y, (rooms y).packet.RightPrice K) ∧ part.RegisteredGridPurchase rooms K

theorem OriginalTerminalTemplates.registeredRightBills.actual_grid
    (paid : OriginalTerminalTemplates.registeredRightBills (parameter:=parameter) cbk) :
    OriginalTerminalTemplates.registeredActualFields (parameter:=parameter) cbk := by
  obtain ⟨K,hK,read⟩ := paid
  refine ⟨K,hK,?_⟩
  intro δ₀ positive small bank rad site owner rooms part trace
  have paidField (x:M) := read bank (rooms x) (trace x)
  exact ⟨paidField,part.registered_gauge_actual_grid rooms (fun i => paidField i.val)⟩

#print axioms OriginalTerminalTemplates.registeredRightBills.actual_grid

section RegisteredActualAdmission
open Installation.PolarGap

/-- Read the actual failed stage. No further lower singular value,
Gaussian cap, admitted bandwidth or cutoff radius has to be chosen. -/
theorem OriginalTerminalTemplates.registeredActualFields.admission [DecidableEq L]
    (paid : OriginalTerminalTemplates.registeredActualFields (parameter:=parameter) cbk) :
    ∃ K > 0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {tol physical γ scalar : ℝ} {firstGrade : ℕ}
      (quote : bank.WeakMaterialQuote tol physical γ scalar firstGrade)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ) {weightL α : ℝ}, 0 < α →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      let value := radialMaterialValueFee n r quote.gaussianValue
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        part.PhysicalBumps rooms (t/128) →
        (∀ order x, (x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) →
          ∀ i a, part.admitsBand rooms order P x failed.state.amplitude i a) →
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        (∀ y, (rooms y).ground.cut = physicalGroundCutoff n ∧
          (rooms y).packet.PolynomialGaussianBounds rad quote.«λ» value) →
        (∀ y, (rooms y).packet.RightPrice K) ∧
        ∃ hp : 0 < quote.«λ», part.RegisteredAdmittedGrids rooms P scalar quote.«λ» value α K hp := by
  obtain ⟨K,hK,buy⟩ := paid
  refine ⟨K,hK,?_⟩
  intro δ₀ positive small bank tol physical γ scalar firstGrade quote chosen centers e widthSmall
    Fout μ h₀ room cap failed smooth hμ hμ₁ P geometry phase wave weightL α hα flight source
    site t rad value owner rooms part bumps admitted trace seen material
  obtain ⟨right,grid⟩ := buy bank rooms part trace
  obtain ⟨_,_,_,_,_,_,_,_,hp,_⟩ := quote.numbers
  refine ⟨right,hp,?_⟩
  intro x band d₀ τ step F
  refine ⟨fun k => registeredGaugeNodePrice_nonneg _ _ _ _ _,?_⟩
  intro order p atoms
  let w : {v:ℝ // 0<v} := ⟨t/128,bumps.choose⟩
  have width : (d₀:ℝ) ≤ w := by
    change Real.sqrt (failed.state.amplitude^x) ≤
      (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))/128
    rw [show blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β) =
      blockExponent failed.stage/2-blockExponent failed.stage/640 by ring]
    exact (flight.2.2 x band).2.1
  have floor := RegisteredFailedStage.radial_slow_floor failed smooth hμ hμ₁ P geometry
    phase wave source
  exact (grid order p scalar step atoms P band w width bumps (fun i => (material i.val).1)
    quote.«λ» value hp (fun i => (material i.val).2) weightL α hα (admitted order x band)
    (fun i z hz => floor (owner i.val) z (seen i.val hz))).2

#print axioms OriginalTerminalTemplates.registeredActualFields.admission

private def registered_axis {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (chart : (ℝ × W) ≃L[ℝ] StrongDual ℝ X) : X :=
  let d := (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv
  (InnerProductSpace.toDual ℝ X).symm
    ((ContinuousLinearMap.fst ℝ ℝ W).comp (chart.symm.toContinuousLinearMap.comp d.toContinuousLinearMap))

private theorem registered_axis_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (chart : (ℝ × W) ≃L[ℝ] StrongDual ℝ X) (p : W) :
    chart (1,p) (registered_axis chart) = 1 := by
  let d := InnerProductSpace.toDual ℝ X
  let v := d.symm (chart (1,p))
  have same : d v = chart (1,p) := d.apply_symm_apply _
  let read := (ContinuousLinearMap.fst ℝ ℝ W).comp (chart.symm.toContinuousLinearMap.comp
    d.toContinuousLinearEquiv.toContinuousLinearMap)
  have eq : d (registered_axis chart) = read := d.apply_symm_apply _
  calc
    _ = inner ℝ v (registered_axis chart) :=
      congrArg (fun f : StrongDual ℝ X => f (registered_axis chart)) same.symm
    _ = inner ℝ (registered_axis chart) v := real_inner_comm _ _
    _ = read v := DFunLike.congr_fun eq v
    _ = 1 := by
      change (chart.symm (d v)).1 = 1
      rw [same,chart.symm_apply_apply]

/-- The vector normalizing the phase is constant along the entire
material sheet. Its norm is bounded on the finite original book. -/
theorem OriginalTerminalTemplates.registered_angle_axis :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
      (trace : OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms i.val) true)
      (a : Fin (rooms i.val).packet.count)
      (N : ℕ) (first : 1 ≤ N) (v : {s:ℝ // 0<s}) (rate value fee : ℝ),
      (rooms i.val).packet.PolynomialGaussianBounds rad rate value →
      (∀ K ⊆ (rooms i.val).packet.window, (rooms i.val).packet.JointCoefficientPrice N v K fee) →
      let P := (rooms i.val).packet
      let field := P.original a
      ∃ q₀ : X, ‖q₀‖ ≤ B₀ ∧ ∀ θ : P.commonBody,
      let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
      ∃ κ ∈ Icc 1 (1+rad), ∀ z ∈ (part.equation rooms i).domain, field.frequency (p z) q₀ = κ := by
  classical
  let I := Σ o : L, Σ l : cbk.rooms o true, (cbk.template o true l).centers
  let axis := fun j : I => registered_axis ((cbk.template j.1 true j.2.1).source j.2.2.val).chart
  refine ⟨∑ j, ‖axis j‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro δ₀ positive small bank rad site owner rooms part i trace a N first v rate value fee early joint
    P field
  let sheet := trace.registered_sheet (anchors:=bank) a
  let j : I := ⟨owner i.val,sheet.live.room,sheet.live.center⟩
  refine ⟨axis j,Finset.single_le_sum (fun l _ => norm_nonneg (axis l)) (Finset.mem_univ j),?_⟩
  intro θ p
  let t := nativeRadialSourceSplit _ (sheet.take (P.key a θ)).val
  let κ := 1+rad*(t.2+1/2)
  have rp : 0 ≤ rad := P.radius_pos.le.trans_eq (rooms i.val).sample_eq
  have low : -(1/2:ℝ) ≤ t.2 := (sheet.take (P.key a θ)).property.2.1
  have one : 1 ≤ κ := le_add_of_nonneg_right (mul_nonneg rp (by linarith only [low]))
  have high : t.2 ≤ 1/2 := (sheet.take (P.key a θ)).property.2.2
  refine ⟨κ,⟨one,add_le_add le_rfl (mul_le_of_le_one_right rp (by linarith only [high]))⟩,?_⟩
  intro z hz
  let raw := frozen_mean_jet (rooms i.val).normal (sheet.frozen.mark,sheet.frozen.action) z
  let ξ := κ • sheet.live.directionAt (book:=cbk) raw rad t.1
  let id₀ := ContinuousLinearMap.id ℝ X
  have same := (sheet.reference z ((rooms i.val).subset hz)).2.2.2
    (materialChartPart (site.chart (owner i.val)) (part.part i)) (part.charts i).1
    (part.charts i).2.1 (part.charts i).2.2.1 0 θ 0 v N first rate value fee early joint z hz id₀ id₀
  change ‖((rooms i.val).ground.gate z • field.frequency (p z)).comp id₀ - ξ.comp id₀‖ ≤ _ at same
  rw [((rooms i.val).ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul] at same
  have matchFreq : field.frequency (p z) = ξ := by
    have e : ‖field.frequency (p z) - ξ‖ ≤ 0 := by
      simpa only [id₀,ContinuousLinearMap.comp_id,dist_self,mul_zero,zero_mul,sub_self,norm_zero,
        add_zero] using same
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  rw [matchFreq]
  change κ * (sheet.live.directionAt (book:=cbk) raw rad t.1 (axis j)) = κ
  have unit : sheet.live.directionAt (book:=cbk) raw rad t.1 (axis j) = 1 :=
    registered_axis_eq ((cbk.template j.1 true j.2.1).source j.2.2.val).chart _
  rw [unit,mul_one]

#print axioms OriginalTerminalTemplates.registered_angle_axis

theorem OriginalTerminalTemplates.registered_center_axis :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
      (trace : OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms i.val) true)
      (a : Fin (rooms i.val).packet.count) (θ : (rooms i.val).packet.commonBody)
      (N : ℕ) (first : 1 ≤ N) (v : {s:ℝ // 0<s}) (rate value fee : ℝ),
      (rooms i.val).packet.PolynomialGaussianBounds rad rate value →
      (∀ K ⊆ (rooms i.val).packet.window, (rooms i.val).packet.JointCoefficientPrice N v K fee) →
      let P := (rooms i.val).packet
      let field := P.original a
      let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
      ∃ q₀ : X, ‖q₀‖ ≤ B₀ ∧ ∀ z ∈ (part.equation rooms i).domain, field.frequency (p z) q₀ = 1 := by
  obtain ⟨B₀,nn,buy⟩ := OriginalTerminalTemplates.registered_angle_axis (cbk:=cbk) (parameter:=parameter)
  refine ⟨B₀,nn,?_⟩
  intro δ₀ positive small bank rad site owner rooms part i trace a θ N first v rate value fee early joint
    P field p
  obtain ⟨q₀,cap,all⟩ := buy bank rooms part i trace a N first v rate value fee early joint
  obtain ⟨κ,range,same⟩ := all θ
  have pos := zero_lt_one.trans_le range.1
  refine ⟨κ⁻¹ • q₀,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ range.1)).trans cap
  intro z hz
  rw [map_smul,smul_eq_mul,show field.frequency (p z) q₀ = κ from same z hz,inv_mul_cancel₀ pos.ne']

#print axioms OriginalTerminalTemplates.registered_center_axis

set_option maxHeartbeats 50000000 in
/-- The constants depend on the elected book, first jet floor, order
and the prepaid joint Gaussian fee. The failed state and its frames
are quantified only afterwards. -/
theorem OriginalTerminalTemplates.registered_paid_center_columns_with_prices [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ B₀ D₀ D₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let field := P₀.original a
        let p := fun z => (z,field.offset z + P₀.samplingRadius • (P₀.key a θ).val)
        let ξ := fun z => field.frequency (p z)
        let b := fun k z => field.angular.right (p z) k
        let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
        let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
        ForcingJet J w O O ξ fee ∧
        ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
        ∀ k, ForcingJet J w O O (site.slope • b k)
          (registeredRightJetPrice n J B₀ (max 1 weightL) fee) ∧
          ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  obtain ⟨B₀,nn,axes⟩ := OriginalTerminalTemplates.registered_center_axis (cbk:=cbk) (parameter:=parameter)
  obtain ⟨D₀,D₁,h₀,h₁,buy⟩ := registered_center_columns (h:=qFrame) (tensor:=j₀)
    (metric:=met) (M:=M) (L:=L) J weightL α B₀ fee ha
  refine ⟨B₀,D₀,D₁,nn,h₀,h₁,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a θ N rate value v width first enough P₀ early joint w O field p ξ b F T
  have axis := axes bank rooms part i (trace i.val) a θ N first v rate value fee early joint
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  have target : O ⊆ (site.chart (owner i.val)).target :=
    fun z hz => (rooms i.val).normal.inside (P₀.inDomain ((rooms i.val).subset hz))
  obtain ⟨floor,tangent,hess⟩ := RegisteredFailedStage.registered_center_jets_with_prices (aux:=aux) failed smooth hμ hμ₁
    P geometry phase wave (prices.prices failed.stage).2.1 source J grade (owner i.val) O
    (part.equation rooms i).openDomain target (seen i.val)
  exact buy (site:=site) (owner:=owner) (rad:=rad) (hosts:=fun o => momentCore o) (law:=fun o => nativeRadialLaws (ordinaryLaw o))
    (bodies:=fun o => nativeRadialBodies (ordinaryBody o)) rooms part i a θ N v w enough within
    joint axis floor tangent hess

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_columns_at_order [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ B₀ D₀ D₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let field := P₀.original a
        let p := fun z => (z,field.offset z + P₀.samplingRadius • (P₀.key a θ).val)
        let ξ := fun z => field.frequency (p z)
        let b := fun k z => field.angular.right (p z) k
        let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
        let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
        ForcingJet J w O O ξ fee ∧
        ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
        ∀ k, ForcingJet J w O O (site.slope • b k)
          (registeredRightJetPrice n J B₀ (max 1 weightL) fee) ∧
          ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  obtain ⟨B₀,D₀,D₁,nn,h₀,h₁,buy⟩ := OriginalTerminalTemplates.registered_paid_center_columns_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨B₀,D₀,D₁,nn,h₀,h₁,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_columns [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ B₀ D₀ D₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      J+1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade (nativeGridFeedbackDepth n failed.stage) →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let field := P₀.original a
        let p := fun z => (z,field.offset z + P₀.samplingRadius • (P₀.key a θ).val)
        let ξ := fun z => field.frequency (p z)
        let b := fun k z => field.angular.right (p z) k
        let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
        let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
        ForcingJet J w O O ξ fee ∧
        ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
        ∀ k, ForcingJet J w O O (site.slope • b k)
          (registeredRightJetPrice n J B₀ (max 1 weightL) fee) ∧
          ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  obtain ⟨B₀,D₀,D₁,nn,h₀,h₁,buy⟩ := OriginalTerminalTemplates.registered_paid_center_columns_at_order
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨B₀,D₀,D₁,nn,h₀,h₁,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices grade

#print axioms OriginalTerminalTemplates.registered_paid_center_columns

set_option maxHeartbeats 50000000 in
/-- The constants depend on the elected book, first jet floor, order
and the prepaid joint Gaussian fee. The failed state and its frames
are quantified only afterwards. -/
theorem OriginalTerminalTemplates.registered_paid_center_parameters_with_prices [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        ∀ d : ℝ, |d| ≤ 1 → ForcingJet J w O O (part.registeredCenterParameters rooms i a θ d) A := by
  obtain ⟨B₀,D₀,D₁,_,_,_,buy⟩ := OriginalTerminalTemplates.registered_paid_center_columns_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  let C := registeredRightJetPrice n J B₀ (max 1 weightL) fee
  refine ⟨registeredCenterParameterPrice J fee C D₀ D₁,le_max_left _ _,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a θ N rate value v width first enough P₀ early joint w O
  have input := buy bank failed smooth hμ hμ₁ P geometry phase wave prices (aux:=aux) grade flight source
    rooms part trace seen i a θ N rate value v width first enough early joint
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  exact part.registered_center_parameters rooms i a θ enough within joint input

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_parameters_at_order [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        ∀ d : ℝ, |d| ≤ 1 → ForcingJet J w O O (part.registeredCenterParameters rooms i a θ d) A := by
  obtain ⟨A,ha₀,buy⟩ := OriginalTerminalTemplates.registered_paid_center_parameters_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,ha₀,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_parameters [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      J+1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade (nativeGridFeedbackDepth n failed.stage) →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        ∀ d : ℝ, |d| ≤ 1 → ForcingJet J w O O (part.registeredCenterParameters rooms i a θ d) A := by
  obtain ⟨A,ha₀,buy⟩ := OriginalTerminalTemplates.registered_paid_center_parameters_at_order
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,ha₀,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices grade

#print axioms OriginalTerminalTemplates.registered_paid_center_parameters

set_option maxHeartbeats 70000000 in
/-- One center table bought at the largest order serves every lower
integral order. The same angular rule and mass are used in all slots. -/
theorem OriginalTerminalTemplates.registered_paid_fine_integrals_with_prices [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let d : {s:ℝ // 0<s} :=
          ⟨Real.sqrt (site.amplitude^(blockExponent failed.stage+2*P.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        part.PhysicalBumps rooms v → 16*(v:ℝ) ≤ part.width i.val →
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        ∀ (rp : 0 < rate) (order j l : ℕ), j+(l+n+1) ≤ J →
        ∀ (Q : OriginalAngularAtoms (part.gaussian rooms order i).law₀)
          (mass : X → ℝ) (B : ℝ), ForcingJet (j+(l+n+1)) w O O mass B →
        let depth := j+(l+n+1)
        let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (depth+1)
        let cap := fun s : Fin n × Fin n =>
          let cost := registeredCommonFee depth (nativeSlotBasis n s.1) (nativeSlotBasis n s.2)
            rate A amp rp
          registeredKernelIntegral n rate
            ((2:ℝ)^depth * ((P₀.density a:ℝ)*B) * ((part.gaussian rooms order i).law₀.real univ * cost))
        let center := ∑ s, cap s
        let mixed := ((l+n+1+1:ℕ):ℝ)*center
        let K := closedBall (rooms i.val).center (part.width i.val)
        let Z := closedBall (0:X) (2/τ)
        0 ≤ center ∧ 0 ≤ mixed ∧ IsCompact Z ∧ ∀ p₀ p₁ : Fin n,
          let H₀ := part.registeredCommonSource rooms order i a Q mass d τ
            (nativeSlotBasis n p₀) (nativeSlotBasis n p₁)
          ContDiff ℝ ∞ H₀ ∧
          (∀ z ∉ K, ∀ y, H₀ (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H₀ (z,y) = 0) ∧
          (∀ k ≤ j, ∀ x : X, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H₀ (t-(d:ℝ) • y,y)) x‖) ≤ center) ∧
          ∀ k ≤ j, ∀ x : X, (∑ m ∈ Finset.range (l+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ m (shiftedBanachSource (frozenSiteTensor H₀ k) d x) y‖) ≤ mixed := by
  obtain ⟨A,one,table⟩ := OriginalTerminalTemplates.registered_paid_center_parameters_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,one,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cutoff failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a N rate value v width first enough P₀ early joint w O d τ bumps wide cut
    rp order j l low Q mass B mp depth amp cap center mixed K Z
  have coarse : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  obtain ⟨tp,smallτ,_,fine,reach⟩ := part.registered_common_fine_flight rooms i P v wide coarse
  have narrow : |(d:ℝ)| ≤ 1 := by
    rw [abs_of_pos d.property]
    exact fine.trans (coarse.trans bumps.choose_spec.1)
  have data (θ : P₀.commonBody) : ForcingJet depth w O O
      (part.registeredCenterParameters rooms i a θ d) A :=
    registered_integral_lower low (table bank failed smooth hμ hμ₁ P geometry phase wave prices (aux:=aux) grade
      flight source rooms part trace seen i a θ N rate value v width first enough early joint d narrow)
  have each (s : Fin n × Fin n) :=
    (part.registered_common_integrals rooms order i a j l d w v fine coarse bumps cut τ rate value A
      tp smallτ rp reach early (nativeSlotBasis n s.1) (nativeSlotBasis n s.2) data).2 Q mass B mp
  have nn (s : Fin n × Fin n) : 0 ≤ cap s := (each s).2.2.2.1
  have cn : 0 ≤ center := Finset.sum_nonneg (fun s _ => nn s)
  refine ⟨cn,mul_nonneg (Nat.cast_nonneg _) cn,isCompact_closedBall _ _,?_⟩
  intro p₀ p₁ H₀
  have bound : cap (p₀,p₁) ≤ center :=
    Finset.single_le_sum (fun s _ => nn s) (Finset.mem_univ (p₀,p₁))
  obtain ⟨reg,off,dead,_,_,slow,fast⟩ := each (p₀,p₁)
  exact ⟨reg,off,dead,fun k hk x => (slow k hk x).trans bound,
    fun k hk x => (fast k hk x).trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))⟩

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_fine_integrals [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let d : {s:ℝ // 0<s} :=
          ⟨Real.sqrt (site.amplitude^(blockExponent failed.stage+2*P.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        part.PhysicalBumps rooms v → 16*(v:ℝ) ≤ part.width i.val →
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        ∀ (rp : 0 < rate) (order j l : ℕ), j+(l+n+1) ≤ J →
        ∀ (Q : OriginalAngularAtoms (part.gaussian rooms order i).law₀)
          (mass : X → ℝ) (B : ℝ), ForcingJet (j+(l+n+1)) w O O mass B →
        let depth := j+(l+n+1)
        let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (depth+1)
        let cap := fun s : Fin n × Fin n =>
          let cost := registeredCommonFee depth (nativeSlotBasis n s.1) (nativeSlotBasis n s.2)
            rate A amp rp
          registeredKernelIntegral n rate
            ((2:ℝ)^depth * ((P₀.density a:ℝ)*B) * ((part.gaussian rooms order i).law₀.real univ * cost))
        let center := ∑ s, cap s
        let mixed := ((l+n+1+1:ℕ):ℝ)*center
        let K := closedBall (rooms i.val).center (part.width i.val)
        let Z := closedBall (0:X) (2/τ)
        0 ≤ center ∧ 0 ≤ mixed ∧ IsCompact Z ∧ ∀ p₀ p₁ : Fin n,
          let H₀ := part.registeredCommonSource rooms order i a Q mass d τ
            (nativeSlotBasis n p₀) (nativeSlotBasis n p₁)
          ContDiff ℝ ∞ H₀ ∧
          (∀ z ∉ K, ∀ y, H₀ (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H₀ (z,y) = 0) ∧
          (∀ k ≤ j, ∀ x : X, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H₀ (t-(d:ℝ) • y,y)) x‖) ≤ center) ∧
          ∀ k ≤ j, ∀ x : X, (∑ m ∈ Finset.range (l+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ m (shiftedBanachSource (frozenSiteTensor H₀ k) d x) y‖) ≤ mixed := by
  obtain ⟨A,ha₀,buy⟩ := OriginalTerminalTemplates.registered_paid_fine_integrals_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,ha₀,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

#print axioms OriginalTerminalTemplates.registered_paid_center_parameters_at_order
#print axioms OriginalTerminalTemplates.registered_paid_fine_integrals


open Installation.FirstJetClass

end RegisteredActualAdmission
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
