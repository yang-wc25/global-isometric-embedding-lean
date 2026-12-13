import CriticalEmbedding.Feedback.ActualKeptPalette

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}
section RegisteredFineReadings
open Matrix Metric
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section RegisteredFineStress
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- One terminal coefficient works even when the centre is outside the ball. -/
def registeredFineTerminalPrice (J m : ℕ) (C B D₀ : ℝ) : ℝ :=
  (2:ℝ)^J*D₀*((2:ℝ)^J*2*(B*(1+(2:ℝ)^J*(C+B))^m))

theorem registered_fine_terminal_mode
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J m : ℕ} {K : Submodule ℝ W}
    {tests : Fin 2 → K} {src : ℕ → SchwartzMap X (K →L[ℝ] ℂ)} {value : ℝ}
    {d w δ : Pos} {U : Set X} (op : IsOpen U)
    (read : RegisteredFineRaw
      (registeredPrimaryRectangles ids N J (m+1) (Fin.last (m+1))) tests (src (m+1))
      ((d:ℝ)^3*value))
    (nv : 0 ≤ value) (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1) (sq : (δ:ℝ) = (d:ℝ)^2)
    (proj : X → W →L[ℝ] W) (c : X) (onKer : ∀ v, proj c v ∈ K) {C B D₀ : ℝ}
    (paid : ForcingJet (J+1) w U U proj C) (frozen : ‖proj c‖ ≤ B)
    (v : W) (carrier : X → ℂ) (phase : ForcingJet (J+1) δ U U carrier D₀) :
    let back := (proj c).codRestrict K onKer
    let q := fun x => back (registeredProjectionSeries (proj x - proj c) v m)
    let price := registeredFineTerminalPrice J m C B D₀
    0 ≤ price ∧
    ForcingJet J δ U U (fun x => -(carrier x * src (m+1) ((d:ℝ)⁻¹ • (x-c)) (q x)))
      ((d:ℝ)^2*‖v‖*(price*value)) := by
  intro back q price
  have ds := narrow.trans small
  have fit : (δ:ℝ) ≤ d := by
    rw [sq,pow_two]
    exact mul_le_of_le_one_right d.2.le ds
  have p : ForcingJet J d U U proj C := by
    apply registered_smaller_width narrow
    simpa only [div_self w.property.ne',max_self,one_pow,one_mul] using
      paid.change_width (v:=w) (Nat.le_succ J) (Subset.refl U) (Subset.refl U)
  have g : ForcingJet J δ U U carrier D₀ := by
    simpa only [div_self δ.property.ne',max_self,one_pow,one_mul] using
      phase.change_width (v:=δ) (Nat.le_succ J) (Subset.refl U) (Subset.refl U)
  have test := (RegisteredFineRaw.terminal_projection (ids:=ids) (N:=N) (J:=J) (ℓ:=m)
    (src:=src) (tests:=tests) read op (Subset.refl U) proj c onKer p frozen v m).2.1
  have jet := ForcingJet.bilinear op (Subset.refl U) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) g (registered_smaller_width fit test)
  have nc := p.budget.2.1
  have nb := (norm_nonneg _).trans frozen
  have nd := g.budget.2.1
  have np : 0 ≤ price := by unfold price registeredFineTerminalPrice; positivity
  refine ⟨np,(ForcingJet.neg op (Subset.refl U) jet).increase ?_⟩
  calc
    _ = (d:ℝ)^3*‖v‖*(price*value) := by unfold price registeredFineTerminalPrice; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one d.property.le ds (by decide : 2 ≤ 3))
        (norm_nonneg _)) (mul_nonneg np nv)

#print axioms registered_fine_terminal_mode

/-- The same first variation supplies both signs of the complex stress.
The factor two is kept outside the sum and paid just once. -/
theorem registered_fine_stress_read
    {J : ℕ} {δ : Pos} {U : Set X} (op : IsOpen U)
    (strain remainder drift : X → ℂ)
    {R T size : ℝ}
    (first : ForcingJet J δ U U remainder (size*R))
    (second : ForcingJet J δ U U drift (size*T))
    (identity : ∀ x ∈ U, strain x = 2*(remainder x - drift x)) :
    ForcingJet J δ U U strain (2*size*(R+T)) := by
  have difference := ForcingJet.sub op (Subset.refl U) first second
  have both := ForcingJet.add op (Subset.refl U) difference difference
  apply ForcingJet.congr op (Subset.refl U) (both.increase (show
      size*R+size*T+(size*R+size*T) ≤ 2*size*(R+T) from le_of_eq (by ring)))
  intro x hx
  rw [identity x hx,two_mul] <;> rfl

#print axioms registered_fine_stress_read

end RegisteredFineStress

end RegisteredFineReadings

section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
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


section RegisteredProfilesCost
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096


/-- The four solved profiles at a single spatial weight. The total
includes all derivatives from zero through the last extra derivative. -/
def RegisteredProfileCosts (J w : ℕ) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (bill : ℝ) : Prop :=
  let amount := fun l => (SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B) +
    (SchwartzMap.seminorm ℝ w l a + SchwartzMap.seminorm ℝ w l b)
  (∑ l ∈ Finset.range (J+2), amount l) ≤ bill ∧
    ∀ l ≤ J+1, amount l ≤ bill ∧
      SchwartzMap.seminorm ℂ w l A ≤ bill ∧ SchwartzMap.seminorm ℂ w l B ≤ bill ∧
      SchwartzMap.seminorm ℝ w l a ≤ bill ∧ SchwartzMap.seminorm ℝ w l b ≤ bill

theorem RegisteredProfileCosts.mono {J w : ℕ} {A B : SchwartzMap X ℂ}
    {a b : SchwartzMap X (StrongDual ℝ X)} {bill cap : ℝ}
    (paid : RegisteredProfileCosts J w A B a b bill) (le : bill ≤ cap) :
    RegisteredProfileCosts J w A B a b cap := by
  refine ⟨paid.1.trans le,?_⟩
  intro l hl
  obtain ⟨row,hA,hB,ha,hb⟩ := paid.2 l hl
  exact ⟨row.trans le,hA.trans le,hB.trans le,ha.trans le,hb.trans le⟩

private theorem registered_profiles_tally (J w : ℕ) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (direct extra bill : ℝ)
    (main : ∀ l ∈ Finset.range (J+2),
      SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B ≤ direct)
    (comp : (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l a) +
      (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l b) ≤ extra)
    (paid : ((J+2:ℕ):ℝ)*direct + extra ≤ bill) :
    RegisteredProfileCosts J w A B a b bill := by
  let amount := fun l => (SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B) +
    (SchwartzMap.seminorm ℝ w l a + SchwartzMap.seminorm ℝ w l b)
  have rows : (∑ l ∈ Finset.range (J+2),
      (SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B)) ≤ ((J+2:ℕ):ℝ)*direct :=
    (Finset.sum_le_sum main).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  have total : (∑ l ∈ Finset.range (J+2), amount l) ≤ bill := by
    simp only [Finset.sum_add_distrib] at rows
    simp only [amount,Finset.sum_add_distrib]
    exact (add_le_add rows comp).trans paid
  refine ⟨total,?_⟩
  intro l hl
  have hA (k : ℕ) := apply_nonneg (SchwartzMap.seminorm ℂ w k) A
  have hB (k : ℕ) := apply_nonneg (SchwartzMap.seminorm ℂ w k) B
  have ha (k : ℕ) := apply_nonneg (SchwartzMap.seminorm ℝ w k) a
  have hb (k : ℕ) := apply_nonneg (SchwartzMap.seminorm ℝ w k) b
  have nonneg (k : ℕ) : 0 ≤ amount k := add_nonneg
    (add_nonneg (hA k) (hB k)) (add_nonneg (ha k) (hb k))
  have one : amount l ≤ bill := (Finset.single_le_sum (f:=amount) (fun k _ => nonneg k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans total
  have complexPart : SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B ≤ bill :=
    (le_add_of_nonneg_right (add_nonneg (ha l) (hb l))).trans one
  have realPart : SchwartzMap.seminorm ℝ w l a + SchwartzMap.seminorm ℝ w l b ≤ bill :=
    (le_add_of_nonneg_left (add_nonneg (hA l) (hB l))).trans one
  exact ⟨one,(le_add_of_nonneg_right (hB l)).trans complexPart,
    (le_add_of_nonneg_left (hA l)).trans complexPart,
    (le_add_of_nonneg_right (hb l)).trans realPart,
    (le_add_of_nonneg_left (ha l)).trans realPart⟩

#print axioms RegisteredProfileCosts
#print axioms RegisteredProfileCosts.mono
#print axioms registered_profiles_tally

/-- The original row window pays the complementary section, and the
shell pays the Gram inverse on the same draw. The two bills occur in
a sum, with a single power of the spectral loss for all four profiles. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
    (shell : cbk.originalOuterShell) (J : ℕ)
    (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (fee₀ : ℕ → ℕ → ℝ)
    (freq invoice : ℝ) :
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
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      ∀ {J₀ : ℕ} {τ R₁ : ℝ}, PurchasedNormalRowBounds N₁ met J₀ P.window τ R₁ invoice →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v := (1+ordinaryPhysicalRowPrice 2 W)^2
      ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (h₀ : ℝ), 0 < h₀ → h₀ ≤ 1 →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * h₀^par.η)
      let ids := registeredFineSlots ids₀
      let request := registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) J
      ∀ (p : ℕ) (src : SchwartzMap X (V →L[ℝ] ℂ))
        (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)),
      let input : Fin 2 → SchwartzMap X ℂ := if p = 0 then ![A,B] else
        fun l => SchwartzMap.postcompCLM (evaluate l) src
      let slots := if p = 0 then fun k l => ({(k,l)} : Finset (ℕ × ℕ)) else ids₀
      let fee := if p = 0 then fun _ _ => (1:ℝ) else fee₀
      let r₀ := SchwartzMap.postcompCLM re src
      let s₀ := SchwartzMap.postcompCLM im src
      let L₀ := mixedStressRangeSection N₁.stress (N₁.row c) ξ
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ V)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) L₀
      ∀ {proj drift ground solve realEq imagEq sectionEq rest : Prop},
      (proj ∧ drift ∧ ground ∧ solve ∧
        (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(if p = 0 then 1 else u)*(if p = 0 then 1 else v)*
            (1+(if p = 0 then 1 else gap)⁻¹)*
            ∑ i : Fin 2, ((slots k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
        realEq ∧ imagEq ∧ sectionEq ∧
        (∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) ∧
        rest) →
      ∀ {value : ℝ}, RegisteredFineReading request tests src value →
      (p = 0 → B = 0 ∧ (request.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ value) →

      ∀ w ≤ J, RegisteredProfileCosts J w A B a b (cap*h₀^(-par.η)*value) := by
  classical
  let full := registeredFineSlots ids₀
  let fee₁ := registeredFineFee fee₀
  let out := Finset.Iic (J+1,J+2)
  have nn : ∀ k l, 0 ≤ fee₁ k l := registered_fine_fee_nonneg fee₀
  obtain ⟨win,_,winPaid⟩ := registered_visit_window_inverse (n:=n) (M:=M) qFrame met invoice
  obtain ⟨Ksec,Kact,ns,nk,sectionPaid⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_prepaid_section_fee
      (parameter:=parameter) (cbk:=cbk) shell win freq J full fee₁ nn
  obtain ⟨Kang,ng,angular⟩ := OriginalTerminalTemplates.registered_outer_shell_partition_price
    (parameter:=parameter) (cbk:=cbk) shell
  obtain ⟨left,nl,leftPaid⟩ := OriginalTerminalTemplates.originalOuterShell.registered_left_price
    (parameter:=parameter) (cbk:=cbk) shell
  let E := 2*max 1 left
  let D₀ := ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)
  let F₀ := 2*∑ z ∈ out, fee₁ z.1 z.2
  let scalar := F₀*Kang*E
  let extra := |(2:ℝ)|⁻¹*Ksec*(D₀+D₀*(Kact*E))
  let cap := ((J+2:ℕ):ℝ)*scalar+extra
  have ne : 0 ≤ E := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  have nd : 0 ≤ D₀ := by unfold D₀; positivity
  have nf : 0 ≤ F₀ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => nn z.1 z.2)
  have nc : 0 ≤ cap := by unfold cap scalar extra; positivity
  refine ⟨cap,nc,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t
    P N₁ room J₀ τ R₁ purchased field addr physical ξ β V tests evaluate re im pair W u v
    stage par h₀ hp ha gap ids request p src A B a b input slots fee r₀ s₀ L₀ H er ei invFee
    proj drift ground solve realEq imagEq sectionEq rest record value read seed w hw
  obtain ⟨_,_,_,_,cost,_,_,_,paid,_⟩ := record
  have gram : twoColumnGram W = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian addr) pair.1 pair.2
      physical.2.2.1 physical.2.2.2.1 physical.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram W).PosDef := gram.symm ▸ physical.2.2.2.2.2.2.1
  have pg : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos (abs_pos.mpr (spectralMinus_neg (gramDet_pos_of_posDef W definite)).ne)
      (Real.rpow_pos_of_pos hp _))

  have tariff := (registered_fine_series_cost ids₀ fee₀ p A B input W pg cost).2.2
  have inputs := registered_fine_first_input request tests src A B p read seed

  have start := read.1
  have tested (l : Fin 2) : ‖evaluate l‖ ≤ left := by
    have up : ‖evaluate l‖ ≤ ‖tests l‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro g
      exact (g.le_opNorm (tests l)).trans_eq (mul_comm _ _)
    exact up.trans (leftPaid bank (rooms i.val) (trace i.val) j c room t l)
  have comp (g : ℂ →L[ℝ] ℝ) : ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) g‖ ≤ ‖g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    exact g.opNorm_comp_le f
  have pulled := registered_primary_rect_inputs full (registeredPrimarySectionSlots full) J
    input r₀ s₀ (fun _ => max 1 left) ‖Complex.reCLM‖ ‖Complex.imCLM‖ value
    (fun l => (inputs l).trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl (tested l)) start))
    (read.2.2.1.trans (mul_le_mul_of_nonneg_right (comp Complex.reCLM) start))
    (read.2.2.2.trans (mul_le_mul_of_nonneg_right (comp Complex.imCLM) start))
  have size : registeredGainSize input (registeredPrimarySectionSlots full J) ≤ E*value := by
    simpa only [Fin.sum_univ_two,E,two_mul] using pulled.2.1
  have ang : u*v*(1+gap⁻¹) ≤ Kang*h₀^(-par.η) := by
    simpa only [zero_add,neg_mul,one_mul] using
      angular bank rooms part trace i j c hc t h₀ 0 par.η hp ha le_rfl par.eta_pos.le
  have loss : 1 ≤ h₀^(-par.η) := by
    rw [Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr (Real.rpow_le_one hp.le ha par.eta_pos.le)
  have pairBound := CriticalEmbedding.Convergence.registered_signed_schwartz_cap out full fee₁ nn
    input A B (mul_nonneg ng (Real.rpow_nonneg hp.le _)) ang (fun k l => by
      simpa only [mul_assoc] using tariff k l)
  have sumBound : (out.sup (schwartzSeminormFamily ℂ X ℂ)) A +
      (out.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ scalar*h₀^(-par.η)*value := by
    apply pairBound.trans
    apply (mul_le_mul_of_nonneg_left size (show 0 ≤ F₀*(Kang*h₀^(-par.η)) by positivity)).trans_eq
    unfold scalar
    ring
  have main (l : ℕ) (hl : l ∈ Finset.range (J+2)) :
      SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B ≤ scalar*h₀^(-par.η)*value := by
    have mem : (w,l) ∈ out := Finset.mem_Iic.mpr
      ⟨Nat.le_succ_of_le hw,(Finset.mem_range.mp hl).le⟩
    exact (add_le_add
      (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ X ℂ) (x:=A) mem)
      (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ X ℂ) (x:=B) mem)).trans sumBound
  have sec := sectionPaid bank rooms part trace rate early i j c hc t (winPaid N₁ purchased c room)
    h₀ par.η hp ha par.eta_pos.le A B input L₀ r₀ s₀ a b tariff rfl paid w hw
  have tail : (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l a) +
      (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l b) ≤ extra*h₀^(-par.η)*value := by
    have lift := (pulled.2.2 w hw).trans (le_mul_of_one_le_right (mul_nonneg nd start) loss)
    have act := mul_le_mul_of_nonneg_left size (show 0 ≤ Kact*h₀^(-par.η) by positivity)
    apply (sec.2.2.1.trans sec.2.2.2).trans
    apply (mul_le_mul_of_nonneg_left
      (add_le_add lift (mul_le_mul_of_nonneg_left act nd))
      (show 0 ≤ |(2:ℝ)|⁻¹*Ksec by positivity)).trans_eq
    unfold extra D₀
    ring
  exact registered_profiles_tally J w A B a b (scalar*h₀^(-par.η)*value) (extra*h₀^(-par.η)*value)
    (cap*h₀^(-par.η)*value) main tail (by unfold cap; apply le_of_eq; ring)

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
end RegisteredProfilesCost


section RegisteredFineConnection
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The fee for each fixed covector uses the divided position receipt.
The moving test is a separate linear factor. -/
def registeredFineAxisPrice (j : W ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ) (cG G₀ : ℝ) (i : Fin n) : ℝ :=
  registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) 1 i

theorem registered_fine_drift_connection (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (F G : X → CriticalEmbedding.E (criticalDim n)) (scale : ℝ) (nz : scale ≠ 0)
    (same : F = scale • G)
    {dim ord J : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E (criticalDim n)}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z U : Set X} {δ : Pos} {μ ℓ Δ cG G₀ R₀ R_B F₀ E₀ T : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (wp : 0 < ℓ) (narrow : (δ:ℝ) ≤ ℓ) (hc : 0 < cG) (hg : 0 ≤ G₀)
    (k : X → W) (test : ForcingJet J δ U U k T) :
    ∀ i : Fin n, ForcingJet J δ U U
      (fun x => (δ:ℝ)*homogeneousStress j F (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x (k x))
      (registeredFineAxisPrice j J cG G₀ i*T) := by
  have localGeo := registered_slot_geometry geo inside sample order wp δ
  have bound : 0 ≤ (max 1 ((δ:ℝ)/ℓ))^(J+1)*|G₀| := by positivity
  have conn := registered_connection_from_geometry j localGeo op Subset.rfl hc bound
    (le_refl (J+1)) (by linarith only [δ.2] : (δ:ℝ) ≤ 2*(δ:ℝ)) k test
  have sameFee : (max 1 ((δ:ℝ)/ℓ))^(J+1)*|G₀| = G₀ := by
    rw [max_eq_left ((div_le_one wp).mpr narrow),one_pow,one_mul,abs_of_nonneg hg]
  intro i
  have jet := conn i
  rw [sameFee] at jet
  have price : registeredFineAxisPrice j J cG G₀ i*T =
      registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T i := by
    unfold registeredFineAxisPrice registeredConnectionCost
    rw [mul_one]
  rw [price]
  apply ForcingJet.congr op Subset.rfl jet
  intro z hz
  let v := EuclideanSpace.basisFun (Fin n) ℝ i
  have agree : homogeneousStress j F (fun _ => v) z = homogeneousStress j G (fun _ => v) z :=
    registered_offset_connection_scale j F G scale nz same op localGeo.smooth localGeo.immersion v hz
  change (δ:ℝ)*homogeneousStress j F (fun _ => v) z (k z) =
    (δ:ℝ)*homogeneousStress j G (fun _ => v) z (k z)
  rw [agree]

/-- Every term in the measured displacement contains exactly one
copy of the moving test, including the terms with a differentiated cut. -/
theorem registered_fine_displacement_scale (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (C T : ℝ) (H : Fin n → ℝ) :
    registeredDisplacementCost j J C T (fun i => H i*T) =
      registeredDisplacementCost j J C 1 H*T := by
  dsimp only [registeredDisplacementCost]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul,Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro l _
    ring

#print axioms registeredFineAxisPrice
#print axioms registered_fine_drift_connection
#print axioms registered_fine_displacement_scale

end RegisteredFineConnection

/-- The inverse carrier scale is exactly cancelled by two of the four
physical powers. This is valid also at zero moment and zero bill. -/
theorem registered_fine_drift_cubic {d δ : Pos} (sq : (δ:ℝ) = (d:ℝ)^2)
    (E R P V g B S t a : ℝ) (hn : 0 ≤ S*((d:ℝ)^3*t))
    (nv : 0 ≤ V) (ng : 0 ≤ g) (na : 0 ≤ a) :
    E*(δ:ℝ)⁻¹*(R*(P*V*g))*(d:ℝ)*B*(S*((d:ℝ)^3*t)/a) ≤
      |E*R*B*P|*V*g*(d:ℝ)^2*(S*t*a⁻¹) := by
  have paid : 0 ≤ S*t := by
    apply le_of_mul_le_mul_left _ (pow_pos d.property 3)
    rw [mul_zero]
    exact hn.trans_eq (by ring)
  calc
    _ = ((d:ℝ)^2)⁻¹*(d:ℝ)^2*(E*R*B*P*V*g*(d:ℝ)^2*(S*t*a⁻¹)) := by
      rw [sq,div_eq_mul_inv]
      ring
    _ = E*R*B*P*V*g*(d:ℝ)^2*(S*t*a⁻¹) := by
      rw [inv_mul_cancel₀ (pow_ne_zero 2 d.property.ne'),one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) nv) ng)
      (sq_nonneg _)) (mul_nonneg paid (inv_nonneg.mpr na))

#print axioms registered_fine_drift_cubic

section RegisteredFineNearDrift
open Metric GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A projection fee for the full operator on the original cell. Dilation
changes the position estimates but leaves this fee unchanged. -/
theorem registered_fine_projection_window (tensor : W ≃ₗ[ℝ] SymmetricSquare X)
    (metric : W ≃L[ℝ] StrongDual ℝ W) (dim J : ℕ) (upper inverse : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {o : «ι»}
      {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
      {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
      {N : NormalMeanChart W dim site.reference (site.chart o) site.σ} {yc : X}
      (P : MaterialHaarRoom law body N yc)
      {ord : ℕ} {Z : Set X} {w : Pos} {Δ cG G₀ R₀ F₀ E₀ : ℝ},
      N.stress = tensor → N.metric = (fun _ => metric) →
      let ob := site.chart o
      let Ω := P.window ∩ ob.target
      Z ⊆ Ω →
      PhysicalSourceRowGeometry N.stress site.slope (site.G ∘ (ob.symm : X → M)) N.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) Ω Z
        w Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord →
      ∀ u : X, ∀ r : ℝ, 0 < r →
      let U := ball u (2*r)
      U ⊆ Z →
      ForcingJet (J+1) w U U (fun z => metricKernelProjection (N.metric z) (N.row z)) C := by
  obtain ⟨C,nn,buy⟩ := registered_visit_projection_price (M:=M) tensor metric dim J upper inverse
  refine ⟨C,nn,?_⟩
  intro «ι» inst site o Host law body N yc P ord Z w Δ cG G₀ R₀ F₀ E₀
    stress constant ob Ω seen geo rows order u r rp U sample
  have raw := registered_visit_unscale_geometry (site:=site) (o:=o)
    (P.openWindow.inter ob.open_target) seen geo
  have inside : U ⊆ P.window := sample.trans (seen.trans inter_subset_left)
  have center : u ∈ P.window := inside (mem_ball_self (by positivity))
  exact buy P u center stress constant raw rows order w.2 U isOpen_ball inside sample

#print axioms registered_fine_projection_window

def registeredFineNearPrice (J m : ℕ) (C B₀ : ℝ) : ℝ :=
  (2:ℝ)^J*C*((2:ℝ)^J*(4*C*B₀))^(m+1)

/-- Centre the difference at the solving point. Each of its m+1
occurrences in the exact remainder contributes a full power of h^gain.
The geometric series itself need not converge. -/
theorem registered_fine_near_drift
    {J : ℕ} {w δ : Pos} {u c : X} {r C B₀ h₀ gain : ℝ}
    {proj : X → W →L[ℝ] W}
    (paid : ForcingJet (J+1) w (ball u (2*r)) (ball u (2*r)) proj C)
    (hit : c ∈ ball u (2*r)) (fits : (δ:ℝ) ≤ r) (narrow : (δ:ℝ) ≤ w)
    (small : (w:ℝ) ≤ 1) (fine : r ≤ B₀*(w:ℝ)*h₀^gain) (v : W) (m : ℕ) :
    let U := ball u (2*r)
    ForcingJet J δ U U proj C ∧
    ForcingJet J δ U U (fun x => proj x - proj c) (4*C*B₀*h₀^gain) ∧
    ForcingJet J δ U U (fun x => -proj x ((⇑(proj x-proj c))^[m+1] v))
      (registeredFineNearPrice J m C B₀*‖v‖*(h₀^gain)^(m+1)) := by
  intro U
  obtain ⟨full,diff,_⟩ := registered_projection_on_ball (d:=δ) paid c c hit (narrow.trans small)
  simp only [max_eq_right narrow,div_self w.property.ne',max_self,one_pow,one_mul,
    sub_self,norm_zero,add_zero] at full diff
  have rp := δ.property.trans_le fits
  have dist₀ : dist u c < 2*r := by rw [dist_comm]; exact mem_ball.mp hit
  have lo : max ((2*r+dist u c)/(w:ℝ)) ((δ:ℝ)/w) ≤ 4*(r/(w:ℝ)) := by
    rw [← mul_div_assoc]
    exact max_le (div_le_div_of_nonneg_right (by linarith only [dist₀]) w.property.le)
      (div_le_div_of_nonneg_right (by linarith only [fits,rp]) w.property.le)
  have rate : r/(w:ℝ) ≤ B₀*h₀^gain :=
    (div_le_iff₀ w.property).mpr (fine.trans_eq (mul_right_comm _ _ _))
  have variation : ForcingJet J δ U U (fun x => proj x - proj c) (4*C*B₀*h₀^gain) := by
    apply diff.increase
    exact (mul_le_mul_of_nonneg_right (lo.trans (mul_le_mul_of_nonneg_left rate (by norm_num)))
      paid.budget.2.1).trans_eq (by ring)
  refine ⟨full,variation,?_⟩
  have jet := (registered_fine_projection_truncation isOpen_ball Subset.rfl proj c full variation v m).2
  apply jet.increase
  apply le_of_eq
  change (2:ℝ)^J*C*(((2:ℝ)^J*(4*C*B₀*h₀^gain))^(m+1)*‖v‖) = _
  rw [← mul_assoc ((2:ℝ)^J) (4*C*B₀) (h₀^gain),mul_pow]
  unfold registeredFineNearPrice
  ring

#print axioms registeredFineNearPrice
#print axioms registered_fine_near_drift

end RegisteredFineNearDrift

section RegisteredFineHomogeneous
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 60000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A common scalar for the two physical covectors before inserting the
physical width, the spatial moment and the actual four-profile bill. -/
def registeredFineCovectorPrice (J : ℕ) (G B₀ : ℝ) : ℝ :=
  let Q := (2:ℝ)^(J+1)
  let H := max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  (Q*B₀*(H*(Q*G*(1+1))) + Q*B₀*(H*(Q*(Q*G*‖Complex.I‖)*(1+1)))) +
    (Q*(H*G)+Q*(H*G))

theorem registered_fine_covector_price_nonneg (J : ℕ) {G B₀ : ℝ}
    (ng : 0 ≤ G) (nb : 0 ≤ B₀) : 0 ≤ registeredFineCovectorPrice J G B₀ := by
  have hh : 0 ≤ max ‖Complex.reCLM‖ ‖Complex.imCLM‖ := (norm_nonneg _).trans (le_max_left _ _)
  dsimp only [registeredFineCovectorPrice]
  positivity

#print axioms registeredFineCovectorPrice
#print axioms registered_fine_covector_price_nonneg

private theorem registered_fine_profile_samples {D₁ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    {J p : ℕ} {U Z : Set X} (c : X) {d δ : Pos} (fit : (δ:ℝ) ≤ d)
    {R value : ℝ} (rp : 0 < R)
    (far : p = 0 ∨ ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖)
    (h : SchwartzMap X D₁) (bound : ∀ l ≤ J, SchwartzMap.seminorm ℝ p l h ≤ value) :
    ForcingJet J δ U Z (fun x => h ((d:ℝ)⁻¹ • (x-c))) (value/R^p) := by
  apply registeredSlotNarrow fit
  rcases far with eq | outside
  · subst p
    rw [pow_zero,div_one]
    have sm : ContDiff ℝ ∞ (h : X → D₁) := h.smooth'
    have unit : ForcingJet J ⟨1,one_pos⟩ univ univ (h : X → D₁) value := by
      refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),
        (apply_nonneg _ _).trans (bound 0 (Nat.zero_le _)),?_⟩
      intro k hk y _
      change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (h : X → D₁) y‖ ≤ value
      rw [one_pow,one_mul]
      apply le_trans _ (bound k hk)
      simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 k h y
    simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
      (registered_fine_terminal_shift unit c d).change_width (v:=d) (le_refl J)
        (subset_univ U) (subset_univ Z)
  exact registered_fine_far_profile c d rp outside h bound

private theorem registered_fine_smul_dual {J : ℕ} {δ : Pos} {U Z : Set X}
    (op : IsOpen U) (sub : Z ⊆ U) {f : X → ℝ} {g : X → StrongDual ℝ X} {C T : ℝ}
    (left : ForcingJet J δ U Z f C) (right : ForcingJet J δ U Z g T) :
    ForcingJet J δ U Z (fun x => f x • g x) ((2:ℝ)^J*T*C) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ (StrongDual ℝ X) (ContinuousLinearMap.id ℝ ℝ)
  have cap : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro t
    change ‖t • v‖ ≤ ‖v‖*‖t‖
    rw [norm_smul,mul_comm]
  exact ForcingJet.bilinear (V:=StrongDual ℝ X) (P:=ℝ) (Q:=StrongDual ℝ X)
    op sub L cap right left

/-- Form the two actual dual fields, with the physical factors d and d².
The same bound works at zero moment and at every exterior moment. -/
theorem registered_fine_covector_jets
    (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade p : ℕ} {δ : Pos} {U Z : Set X} {G B₀ bill R : ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (order : J ≤ grade)
    (fit : (δ:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (right : ‖β‖ ≤ B₀)
    (phase : ForcingJet (J+1) δ U Z carrier G)
    (cost : RegisteredProfileCosts grade p A B a b bill)
    (rp : 0 < R) (far : p = 0 ∨ ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖) :
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let dual := InnerProductSpace.toDual ℝ X
    let price := (d:ℝ)*registeredFineCovectorPrice J G B₀*(bill/R^p)
    ForcingJet (J+1) δ U Z (fun x => dual (cov x).1) price ∧
    ForcingJet (J+1) δ U Z (fun x => dual (cov x).2) price := by
  intro cov dual price
  let Q := (2:ℝ)^(J+1)
  let H := max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  let S₀ := bill/R^p
  let y := fun x : X => (d:ℝ)⁻¹ • (x-c)
  have bound (l : ℕ) (hl : l ≤ J+1) := cost.2 l (hl.trans (Nat.succ_le_succ order))
  have aj := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far A
    (fun l hl => (bound l hl).2.1)
  have bj := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far B
    (fun l hl => (bound l hl).2.2.1)
  have ar := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far a
    (fun l hl => (bound l hl).2.2.2.1)
  have br := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far b
    (fun l hl => (bound l hl).2.2.2.2)
  have mul {f g : X → ℂ} {s t : ℝ}
      (hf : ForcingJet (J+1) δ U Z f s) (hg : ForcingJet (J+1) δ U Z g t) :
      ForcingJet (J+1) δ U Z (fun x => f x*g x) (Q*s*t) :=
    ForcingJet.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) hf hg
  have part (L : ℂ →L[ℝ] ℝ) (le : ‖L‖ ≤ H) {f : X → ℂ} {s : ℝ}
      (h : ForcingJet (J+1) δ U Z f s) :
      ForcingJet (J+1) δ U Z (fun x => L (f x)) (H*s) :=
    (ForcingJet.linear op sub L h).increase (mul_le_mul_of_nonneg_right le h.budget.2.1)
  have beta (i : Fin 2) : ForcingJet (J+1) δ U Z (fun _ => β i) B₀ :=
    (ForcingJet.const _).increase ((norm_le_pi_norm β i).trans right)
  let z := fun x => carrier x*(A (y x)+B (y x))
  let w := fun x => carrier x*Complex.I*(A (y x)-B (y x))
  let lead := Q*B₀*(H*(Q*G*(S₀+S₀))) + Q*B₀*(H*(Q*(Q*G*‖Complex.I‖)*(S₀+S₀)))
  let tail := Q*S₀*(H*G)+Q*S₀*(H*G)
  have primary (L : ℂ →L[ℝ] ℝ) (le : ‖L‖ ≤ H) :
      ForcingJet (J+1) δ U Z (fun x => L (z x) • β 0 + L (w x) • β 1) lead :=
    ForcingJet.add op sub
      (registered_fine_smul_dual op sub (part L le (mul phase (ForcingJet.add op sub aj bj))) (beta 0))
      (registered_fine_smul_dual op sub (part L le
        (mul (mul phase (ForcingJet.const Complex.I)) (ForcingJet.sub op sub aj bj))) (beta 1))
  have re := part Complex.reCLM (le_max_left _ _) phase
  have im := part Complex.imCLM (le_max_right _ _) phase
  have realPart := ForcingJet.sub op sub
    (registered_fine_smul_dual op sub re ar) (registered_fine_smul_dual op sub im br)
  have imagPart := ForcingJet.add op sub
    (registered_fine_smul_dual op sub re br) (registered_fine_smul_dual op sub im ar)
  have joint {f g : X → StrongDual ℝ X}
      (main : ForcingJet (J+1) δ U Z f lead) (other : ForcingJet (J+1) δ U Z g tail) :
      ForcingJet (J+1) δ U Z (fun x => (d:ℝ) • f x + (d:ℝ)^2 • g x) price := by
    apply (ForcingJet.add op sub (ForcingJet.scale op sub (d:ℝ) main)
      (ForcingJet.scale op sub ((d:ℝ)^2) other)).increase
    rw [abs_of_pos d.property,abs_of_nonneg (sq_nonneg _)]
    have sq : (d:ℝ)^2 ≤ d := by
      rw [pow_two]
      exact mul_le_of_le_one_right d.property.le small
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right sq other.budget.2.1)).trans_eq ?_
    unfold price registeredFineCovectorPrice lead tail S₀ Q H
    ring
  constructor
  · apply ForcingJet.congr op sub (joint (primary Complex.reCLM (le_max_left _ _)) realPart)
    intro x _
    change dual ((d:ℝ) • ((z x).re • dual.symm (β 0) + (w x).re • dual.symm (β 1)) +
      (d:ℝ)^2 • dual.symm ((carrier x).re • a (y x) - (carrier x).im • b (y x))) = _
    simp only [map_add,map_smul,LinearIsometryEquiv.apply_symm_apply] <;> rfl
  · apply ForcingJet.congr op sub (joint (primary Complex.imCLM (le_max_right _ _)) imagPart)
    intro x _
    change dual ((d:ℝ) • ((z x).im • dual.symm (β 0) + (w x).im • dual.symm (β 1)) +
      (d:ℝ)^2 • dual.symm ((carrier x).re • b (y x) + (carrier x).im • a (y x))) = _
    simp only [map_add,map_smul,LinearIsometryEquiv.apply_symm_apply] <;> rfl

#print axioms registered_fine_profile_samples
#print axioms registered_fine_smul_dual
#print axioms registered_fine_covector_jets

/-- Apply the gate to the dual coordinates before differentiating the
field, so the derivative of the gate is included in the same charge. -/
private theorem registered_fine_gated_stress
    (j : W ≃ₗ[ℝ] SymmetricSquare X) (G : X → CriticalEmbedding.E (criticalDim n)) (k : X → W)
    (χ : X → ℝ) (v : X → X)
    {J : ℕ} {δ : Pos} {U Z : Set X} {C T A : ℝ} {H : Fin n → ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (test : ForcingJet J δ U Z k T)
    (connection : ∀ i, ForcingJet J δ U Z
      (fun x => (δ:ℝ)*homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x (k x)) (H i))
    (cut : ForcingJet (J+1) δ U Z χ C)
    (field : ForcingJet (J+1) δ U Z (fun x => InnerProductSpace.toDual ℝ X (v x)) A) :
    ForcingJet J δ U Z (fun x => homogeneousStress j G (fun z => χ z • v z) x (k x))
      ((δ:ℝ)⁻¹*(registeredDisplacementCost j J C T H*A)) := by
  let axes := EuclideanSpace.basisFun (Fin n) ℝ
  let ev := fun i => ContinuousLinearMap.apply ℝ ℝ (axes i)
  let dual := InnerProductSpace.toDual ℝ X
  let a := fun i z => χ z * dual (v z) (axes i)
  have slot (i : Fin n) : ForcingJet (J+1) δ U Z (a i) ((2:ℝ)^(J+1)*C*‖ev i‖*A) := by
    apply (ForcingJet.product op sub cut (ForcingJet.linear op sub (ev i) field)).increase
    exact le_of_eq (by ring)
  have eq : primaryRealCovector (fun z i => a i z) = fun z => χ z • v z := by
    funext z
    apply dual.injective
    rw [map_smul]
    have hcoord := congrArg (fun g : StrongDual ℝ X => χ z • g) (primaryDerivative_coordinates (dual (v z)))
    simp only [primaryRealCovector,a,axes,dual,map_sum,map_smul,mul_smul,Finset.smul_sum] at hcoord ⊢
    exact hcoord.symm
  have full := registered_coordinate_stress j G k op sub test connection a slot
  rw [eq] at full
  have raw := ForcingJet.scale op sub (δ:ℝ)⁻¹ full
  rw [abs_of_pos (inv_pos.mpr δ.property)] at raw
  apply ForcingJet.congr op sub raw
  intro x _
  change _ = (δ:ℝ)⁻¹ • ((δ:ℝ)*homogeneousStress j G (fun z => χ z • v z) x (k x))
  rw [smul_eq_mul,inv_mul_cancel_left₀ δ.property.ne']

#print axioms registered_fine_gated_stress

/-- Both homogeneous stresses at the actual projected drift. -/
theorem registered_fine_homogeneous_jet
    (j : W ≃ₗ[ℝ] SymmetricSquare X) (G : X → CriticalEmbedding.E (criticalDim n)) (k : X → W)
    (χ : X → ℝ) (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade p : ℕ} {δ : Pos} {U Z : Set X} {C T D₀ B₀ bill R : ℝ} {H : Fin n → ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (order : J ≤ grade)
    (fit : (δ:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (right : ‖β‖ ≤ B₀)
    (test : ForcingJet J δ U Z k T)
    (connection : ∀ i, ForcingJet J δ U Z
      (fun x => (δ:ℝ)*homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x (k x)) (H i))
    (cut : ForcingJet (J+1) δ U Z χ C)
    (phase : ForcingJet (J+1) δ U Z carrier D₀)
    (cost : RegisteredProfileCosts grade p A B a b bill)
    (rp : 0 < R) (far : p = 0 ∨ ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖) :
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let hom := fun x => (homogeneousStress j G (fun y => χ y • (cov y).1) x (k x) : ℂ) +
      Complex.I * (homogeneousStress j G (fun y => χ y • (cov y).2) x (k x) : ℂ)
    ForcingJet J δ U Z hom ((‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖)*(δ:ℝ)⁻¹*
      registeredDisplacementCost j J C T H*(d:ℝ)*registeredFineCovectorPrice J D₀ B₀*(bill/R^p)) := by
  intro cov hom
  obtain ⟨left,second⟩ := registered_fine_covector_jets c d β carrier A B a b op sub order fit small
    right phase cost rp far
  have realPart := registered_fine_gated_stress j G k χ (fun x => (cov x).1)
    op sub test connection cut left
  have imagPart := registered_fine_gated_stress j G k χ (fun x => (cov x).2)
    op sub test connection cut second
  apply (ForcingJet.add op sub (ForcingJet.linear op sub Complex.ofRealCLM realPart)
    (ForcingJet.linear op sub (Complex.I • Complex.ofRealCLM) imagPart)).increase
  exact le_of_eq (by ring)

#print axioms registered_fine_homogeneous_jet

/-- The stress reads just the value and first derivative of the gated
covector. Outside the gate the entire field vanishes locally. -/
theorem registered_fine_homogeneous_support
    (j : W ≃ₗ[ℝ] SymmetricSquare X) (G : X → CriticalEmbedding.E (criticalDim n))
    (k : X → W) (χ : X → ℝ) (cov : X → X × X) :
    tsupport (fun x => (homogeneousStress j G (fun y => χ y • (cov y).1) x (k x) : ℂ) +
      Complex.I * (homogeneousStress j G (fun y => χ y • (cov y).2) x (k x) : ℂ)) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x live
  by_contra off
  have zero (v : X → X) : homogeneousStress j G (fun y => χ y • v y) x = 0 := by
    let F := fun y => χ y • v y
    have gone : F =ᶠ[𝓝 x] (fun _ => (0:X)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y hy
      change χ y = 0 at hy
      simp only [F,hy,zero_smul]
    have val : F x = 0 := gone.eq_of_nhds
    have der : fderiv ℝ F x = 0 := gone.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:X) x).fderiv)
    have form : packetLeviCivitaForm G F x = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro w
      change inner ℝ (fderiv ℝ F x u) w + inner ℝ (fderiv ℝ F x w) u -
        2 * inner ℝ (primaryChristoffel G x u w) (F x) = 0
      simp only [val,der,ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right,
        mul_zero,add_zero,sub_zero]
    change homogeneousStress j G F x = 0
    simp only [homogeneousStress,form,map_zero,smul_zero]
  apply live
  change (homogeneousStress j G (fun y => χ y • (cov y).1) x (k x) : ℂ) +
      Complex.I * (homogeneousStress j G (fun y => χ y • (cov y).2) x (k x) : ℂ) = 0
  rw [zero (fun y => (cov y).1),zero (fun y => (cov y).2)]
  simp

#print axioms registered_fine_homogeneous_support

/-- Each weighted summand in the exterior drift estimate, including
all derivatives at points outside the gate support. -/
theorem registered_fine_homogeneous_weighted
    (j : W ≃ₗ[ℝ] SymmetricSquare X) (G : X → CriticalEmbedding.E (criticalDim n)) (k : X → W)
    (χ : X → ℝ) (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade p : ℕ} {δ : Pos} {U Z : Set X} {C T D₀ B₀ bill : ℝ} {H : Fin n → ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (order : J ≤ grade)
    (fit : (δ:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (right : ‖β‖ ≤ B₀)
    (test : ForcingJet J δ U Z k T)
    (connection : ∀ i, ForcingJet J δ U Z
      (fun x => (δ:ℝ)*homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x (k x)) (H i))
    (cut : ForcingJet (J+1) δ U Z χ C)
    (phase : ForcingJet (J+1) δ U Z carrier D₀)
    (cost : RegisteredProfileCosts grade p A B a b bill) :
    let y := fun x : X => (d:ℝ)⁻¹ • (x-c)
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let hom := fun x => (homogeneousStress j G (fun z => χ z • (cov z).1) x (k x) : ℂ) +
      Complex.I * (homogeneousStress j G (fun z => χ z • (cov z).2) x (k x) : ℂ)
    let fee := (‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖)*(δ:ℝ)⁻¹*
      registeredDisplacementCost j J C T H*(d:ℝ)*registeredFineCovectorPrice J D₀ B₀
    tsupport hom ⊆ tsupport χ ∧ ContDiffOn ℝ ∞ hom U ∧ 0 ≤ fee*bill ∧
      ∀ l ≤ J, ∀ x ∈ Z,
        ‖y x‖^p * ((δ:ℝ)^l * ‖iteratedFDeriv ℝ l hom x‖) ≤ fee*bill := by
  intro y cov hom fee
  have rest {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      {f : X → E₁} {m : ℕ} {V₁ : Set X} {P : ℝ} (incl : V₁ ⊆ Z)
      (jet : ForcingJet m δ U Z f P) : ForcingJet m δ U V₁ f P := by
    simpa only [div_self δ.property.ne',max_self,one_pow,one_mul] using
      jet.change_width (v:=δ) (le_refl m) (Subset.refl U) incl
  have localPay (V₁ : Set X) (incl : V₁ ⊆ Z) (R : ℝ) (rp : 0 < R)
      (far : p = 0 ∨ ∀ x ∈ V₁, R ≤ ‖y x‖) :
      ForcingJet J δ U V₁ hom (fee*(bill/R^p)) :=
    registered_fine_homogeneous_jet j G k χ c d β carrier A B a b op (incl.trans sub)
      order fit small right (rest incl test) (fun i => rest incl (connection i))
      (rest incl cut) (rest incl phase) cost rp far
  have empty := localPay ∅ (empty_subset _) 1 one_pos (Or.inr (by simp))
  have nonneg : 0 ≤ fee*bill := by simpa only [one_pow,div_one] using empty.budget.2.1
  have support : tsupport hom ⊆ tsupport χ := registered_fine_homogeneous_support j G k χ cov
  refine ⟨support,empty.smooth,nonneg,?_⟩
  intro l hl x hx
  by_cases live : x ∈ tsupport χ
  · have here : {x} ⊆ Z := singleton_subset_iff.mpr hx
    by_cases zero : p = 0
    · have jet := localPay {x} here 1 one_pos (Or.inl zero)
      simpa only [zero,pow_zero,one_mul,div_one] using jet.budget.2.2 l hl x (mem_singleton _)
    by_cases atOrigin : ‖y x‖ = 0
    · rw [atOrigin,zero_pow zero,zero_mul]
      exact nonneg
    have yp : 0 < ‖y x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm atOrigin)
    have jet := localPay {x} here ‖y x‖ yp (Or.inr (by
      intro z hz
      rw [mem_singleton_iff.mp hz]))
    refine (mul_le_mul_of_nonneg_left (jet.budget.2.2 l hl x (mem_singleton _))
      (pow_nonneg yp.le p)).trans_eq ?_
    have nz : ‖y x‖^p ≠ 0 := (pow_pos yp p).ne'
    field_simp [nz] <;> ring
  have gone : hom =ᶠ[𝓝 x] (fun _ => (0:ℂ)) :=
    notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport hom from fun h => live (support h))
  rw [(gone.iteratedFDeriv ℝ l).eq_of_nhds]
  cases l with
  | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using nonneg
  | succ l =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℂ),Pi.zero_apply,norm_zero,mul_zero,mul_zero]
    exact nonneg

#print axioms registered_fine_homogeneous_weighted

end RegisteredFineHomogeneous

end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
