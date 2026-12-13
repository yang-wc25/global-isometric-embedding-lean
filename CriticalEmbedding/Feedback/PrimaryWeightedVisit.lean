import CriticalEmbedding.Feedback.JointGaugeMoments
import CriticalEmbedding.Feedback.OriginalRegisterReading
import CriticalEmbedding.Feedback.QuadraticTotals
import CriticalEmbedding.Feedback.RegisteredTickets

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000
open GaussianPrimary Metric
open scoped MeasureTheory
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
section OriginalRegisterReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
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
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 18000
section RegisteredSignedSectionPrices
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section RegisteredPrimaryWeightedVisit
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 72000000 in
/-- A single recurrence for the actual two tests and real and imaginary
sections. Spend m moments on the whole remainder and f on the cutoff.
Only values in the support enter the proof, including in the far case. -/
theorem MaterialHaarRoom.registered_primary_weighted_visit_scaled
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j))
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C : ℝ}
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (tests : Fin 2 → (N₁.row c).ker) {T shift : I → ℝ}
    (G : X → Target) (a₀ : ℝ) (ha₀ : a₀ ≠ 0)
    (equal₀ : F₁ ∘ (chart.symm : X → M) = a₀ • G) {σ₂ : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₂ G N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : ∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) 1))
    (neg : ∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i))
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (h₀ gain ρ B₀ W Ksec Kact : ℝ) (hp : 0 < h₀) (ha : h₀ ≤ 1) (np : 0 < ρ)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact)
    (N m f : ℕ) (split : m+f = N)
    (buy : gain ≤ (N:ℝ)*par.β) (budget : (ρ^N)⁻¹ ≤ B₀)
    (wide : (gate:ℝ) ≤ B₀*(width:ℝ)*h₀^gain*(ρ*h₀^(-par.β))^m)
    (variation : ∀ i, |shift i| ≤ 4*T i*B₀*h₀^gain*(ρ*h₀^(-par.β))^m)
    (exterior : ∀ y : X, c+(d:ℝ) • y ∈ tsupport χ → (ρ*h₀^(-par.β))^m ≤ ‖y‖^m)
    (flat : ∀ y : X, c+(d:ℝ) • y ∈ tsupport χ →
      ‖y‖ < ρ*h₀^(-par.β) → χ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1)
    (held : tsupport χ ⊆ U) (compact : HasCompactSupport χ)
    (r₀ s₀ : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    (value : ℝ) (start : 0 ≤ value)
    (F : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (read : ∀ y q, F y q = -P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun i z => metricKernelProjection (N₁.metric z) (N₁.row z) (basis i).val
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    let sectionFee := fun p => |(2:ℝ)|⁻¹ * invFee *
      ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i ei) +
        ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i er)
    let R := ρ*h₀^(-par.β)
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    let extra := registeredPrimarySectionSlots ids
    let request := registeredPrimaryRequest ids extra J
    let action := Kact*h₀^(-par.η)*registeredGainSize input (extra J)
    let E := ∑ i, max 1 ‖evaluate i‖
    let D₀ := ((J+2:ℕ):ℝ)*(‖im‖+‖re‖)
    let unit := fun i =>
      let rates := registeredGainRates N₁.stress ξ β J K C (T i) cG row
      let factor := max (max B₀ (ρ^N)⁻¹) (max (4*T i*B₀) B₀)
      (rates.1*(|(2:ℝ)|⁻¹*Ksec*
        (D₀+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E)*factor
    price*(1+gap⁻¹) ≤ W*h₀^(-par.η) →
    (∀ i, (request.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤ max 1 ‖evaluate i‖*value) →
    (request.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker))) r₀ ≤ ‖re‖*value →
    (request.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker))) s₀ ≤ ‖im‖*value →
    (∀ w ≤ J, sectionFee w ≤ |(2:ℝ)|⁻¹*Ksec *
      (registeredPrimaryDirect w J r₀ s₀ + ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action)) →
    (∀ i, ForcingJet J d U U (k i) (T i)) →
    (∀ i, ForcingJet J d U U (fun z => k i z-(basis i).val) (shift i)) →
    ∀ rect : Finset (ℕ × ℕ), rect.sup Prod.fst+N ≤ J → rect.sup Prod.snd ≤ J →
    let factor := ∑ i, ‖attach i‖ * ((rect.card:ℝ)*unit i)
    let outgoing := (factor*h₀^(-par.η)*h₀^gain)*value
    0 ≤ factor ∧ 0 ≤ outgoing ∧
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * outgoing) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * outgoing ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * outgoing := by
  classical
  intro field addr ξ β k out req size price row sectionFee R
    attach evaluate re im extra request action E D₀ unit
    bound slots realPart imagPart sectionBound test moving rect moments orders factor outgoing
  have fr : 0 < R := mul_pos np (Real.rpow_pos_of_pos hp _)
  have sumFee : 0 ≤ ∑ i ∈ out, fee i.1 i.2 := Finset.sum_nonneg fun i _ => hfee _ _
  have angle : 0 ≤ price*(1+gap⁻¹) := by unfold price; positivity
  have ne : 0 ≤ E := Finset.sum_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have nd : 0 ≤ D₀ := by unfold D₀; positivity
  have sec (w : ℕ) : 0 ≤ sectionFee w := by
    apply le_trans _ (registered_section_rectangle a b er ei (le_refl invFee) sectionPaid w J)
    exact add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
  have inputPaid := registered_primary_rect_inputs ids extra J input r₀ s₀
    (fun i => max 1 ‖evaluate i‖) ‖re‖ ‖im‖ value slots realPart imagPart
  let g := registeredMomentGate gate R f fr
  let kernel := fun i x b₁ =>
    registeredKernelFee N₁.stress ξ β J d width g K C (T i) (shift i) cG row x price gap b₁
  have each (i : I) : 0 ≤ unit i ∧
      registeredGainStep (kernel i) J Ksec Kact h₀ par.η E D₀ ≤
        unit i*h₀^(-par.η)*h₀^gain*R^m :=
    registered_fine_gate_step_rate N₁.stress ξ β J d width gate K C (T i)
      cG row price gap Ksec Kact h₀ par.η W E D₀ gain B₀ ρ par.β (shift i)
      N m f split hp ha par.eta_pos.le ns nk ne nd angle bound np (test i).budget.2.1
      fits small buy budget wide (variation i)
  have nf : 0 ≤ factor := Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (each i).1)
  have no : 0 ≤ outgoing := by unfold outgoing; positivity
  refine ⟨nf,no,?_⟩
  let L := fun y => -(F y).toLinearMap
  have eq (y : X) (q : (N₁.row c).ker) : L y q = P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ := by
    change -(F y q) = _
    rw [read,neg_neg]
  have smooth (i : I) : ContDiffOn ℝ ∞ (fun y => L y (basis i)) univ :=
    (((ContinuousLinearMap.apply ℝ ℂ (basis i)).contDiff.comp F.smooth').neg).contDiffOn
  let supportY := (fun y : X => c+(d:ℝ) • y) ⁻¹' tsupport χ
  have finite : IsCompact supportY := registered_harmonic_support_compact c d.2 χ compact
  have off (y : X) (_ : y ∈ (univ : Set X)) (hy : y ∉ supportY) (i : I) : L y (basis i) = 0 :=
    (eq y _).trans (P.registered_remainder_off j c y t _ d A B a b χ hy)
  obtain ⟨F₁',_,same,_,_,paid⟩ := registered_harmonic_next_input isOpen_univ finite
    (subset_univ _) basis tests L smooth off
  have back : F₁' = F := by
    apply DFunLike.ext
    intro y
    apply ContinuousLinearMap.ext
    intro q
    rw [same y (mem_univ _),eq,read]
  rw [back] at paid
  let charge := fun i => (rect.card:ℝ)*unit i*h₀^(-par.η)*h₀^gain*value
  have cp (i : I) : 0 ≤ charge i := by
    have nu := (each i).1
    unfold charge
    positivity
  have combined : outgoing = ∑ i, ‖attach i‖ * charge i := by
    unfold outgoing factor charge
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [combined]
  apply paid rect charge cp
  intro i p l hit y hy
  have hp₁ : p ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) hit
  have hw : p+m+f ≤ J := by omega
  have hw₀ : p+m ≤ J := by omega
  have hl : l ≤ J := (Finset.le_sup (f:=Prod.snd) hit).trans orders
  have weighted := P.registered_primary_weighted_kernel_scaled j c t (basis i) A B a b χ
    G a₀ ha₀ equal₀ geo op inside sample order ell hc fit small fits cut hk (pos i) (neg i)
    ids fee hfee input er ei sectionPaid hu hv pg cost (p+m) f l hw hl y (held hy)
    fr (flat y hy) (test i) (moving i)
  have pricePaid := registered_primary_weighted_step_price N₁.stress ξ β R f fr J (p+m)
    d width gate K C (T i) (shift i) cG row price gap ids extra input r₀ s₀
    Ksec Kact h₀ par.η E D₀ value (sectionFee (p+m)) ns nk hp (sec (p+m))
    (sectionBound (p+m) hw₀) ⟨inputPaid.1,inputPaid.2.1,inputPaid.2.2 _ hw₀⟩
  rw [show (fun z => L z (basis i)) =
    (fun z => P.ordinaryDoubleKernelRemainder j c z t (basis i) d A B a b χ) from funext fun z => eq z _]
  have card : (1:ℝ) ≤ rect.card := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨(p,l),hit⟩)
  have count : unit i ≤ (rect.card:ℝ)*unit i :=
    le_mul_of_one_le_left (each i).1 card
  apply le_of_mul_le_mul_right _ (pow_pos fr m)
  rw [mul_right_comm (‖y‖^p)]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exterior y hy) (pow_nonneg (norm_nonneg y) p))
    (norm_nonneg _)).trans
  rw [← pow_add]
  apply weighted.trans
  apply pricePaid.trans
  apply (mul_le_mul_of_nonneg_right (each i).2 start).trans
  rw [mul_right_comm _ (R^m) value]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count (Real.rpow_nonneg hp.le _))
      (Real.rpow_nonneg hp.le _)) start) (pow_nonneg fr.le _)

#print axioms MaterialHaarRoom.registered_primary_weighted_visit_scaled

set_option maxHeartbeats 72000000 in
theorem MaterialHaarRoom.registered_primary_weighted_visit
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j))
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C : ℝ}
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (tests : Fin 2 → (N₁.row c).ker) {T shift : I → ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : ∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) 1))
    (neg : ∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i))
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (h₀ gain ρ B₀ W Ksec Kact : ℝ) (hp : 0 < h₀) (ha : h₀ ≤ 1) (np : 0 < ρ)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact)
    (N m f : ℕ) (split : m+f = N)
    (buy : gain ≤ (N:ℝ)*par.β) (budget : (ρ^N)⁻¹ ≤ B₀)
    (wide : (gate:ℝ) ≤ B₀*(width:ℝ)*h₀^gain*(ρ*h₀^(-par.β))^m)
    (variation : ∀ i, |shift i| ≤ 4*T i*B₀*h₀^gain*(ρ*h₀^(-par.β))^m)
    (exterior : ∀ y : X, c+(d:ℝ) • y ∈ tsupport χ → (ρ*h₀^(-par.β))^m ≤ ‖y‖^m)
    (flat : ∀ y : X, c+(d:ℝ) • y ∈ tsupport χ →
      ‖y‖ < ρ*h₀^(-par.β) → χ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1)
    (held : tsupport χ ⊆ U) (compact : HasCompactSupport χ)
    (r₀ s₀ : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    (value : ℝ) (start : 0 ≤ value)
    (F : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (read : ∀ y q, F y q = -P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun i z => metricKernelProjection (N₁.metric z) (N₁.row z) (basis i).val
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    let sectionFee := fun p => |(2:ℝ)|⁻¹ * invFee *
      ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i ei) +
        ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i er)
    let R := ρ*h₀^(-par.β)
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    let extra := registeredPrimarySectionSlots ids
    let request := registeredPrimaryRequest ids extra J
    let action := Kact*h₀^(-par.η)*registeredGainSize input (extra J)
    let E := ∑ i, max 1 ‖evaluate i‖
    let D₀ := ((J+2:ℕ):ℝ)*(‖im‖+‖re‖)
    let unit := fun i =>
      let rates := registeredGainRates N₁.stress ξ β J K C (T i) cG row
      let factor := max (max B₀ (ρ^N)⁻¹) (max (4*T i*B₀) B₀)
      (rates.1*(|(2:ℝ)|⁻¹*Ksec*
        (D₀+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E)*factor
    price*(1+gap⁻¹) ≤ W*h₀^(-par.η) →
    (∀ i, (request.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤ max 1 ‖evaluate i‖*value) →
    (request.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker))) r₀ ≤ ‖re‖*value →
    (request.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker))) s₀ ≤ ‖im‖*value →
    (∀ w ≤ J, sectionFee w ≤ |(2:ℝ)|⁻¹*Ksec *
      (registeredPrimaryDirect w J r₀ s₀ + ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action)) →
    (∀ i, ForcingJet J d U U (k i) (T i)) →
    (∀ i, ForcingJet J d U U (fun z => k i z-(basis i).val) (shift i)) →
    ∀ rect : Finset (ℕ × ℕ), rect.sup Prod.fst+N ≤ J → rect.sup Prod.snd ≤ J →
    let factor := ∑ i, ‖attach i‖ * ((rect.card:ℝ)*unit i)
    let outgoing := (factor*h₀^(-par.η)*h₀^gain)*value
    0 ≤ factor ∧ 0 ≤ outgoing ∧
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * outgoing) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * outgoing ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * outgoing := by
  exact P.registered_primary_weighted_visit_scaled j c t A B a b χ
    basis tests (T:=T) (shift:=shift)
    (F₁ ∘ (chart.symm : X → M)) 1 one_ne_zero (one_smul ℝ (F₁ ∘ (chart.symm : X → M))).symm geo
    op inside sample order ell hc fit small fits cut hk pos neg
    ids fee hfee input er ei sectionPaid hu hv pg cost
    par h₀ gain ρ B₀ W Ksec Kact hp ha np ns nk N m f split buy budget wide variation
    exterior flat held compact r₀ s₀ value start F read

#print axioms MaterialHaarRoom.registered_primary_weighted_visit

section RegisteredPrimaryFixedPrice
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 18000000

/-- Choose the basis used in the actual kernel coordinates, with precisely
n vectors, independently of subsequent estimates on its entries. -/
def MaterialHaarRoom.registered_visit_basis
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (c : X) (hc : c ∈ P.window) :
    OrthonormalBasis (Fin n) ℝ (N₁.row c).ker :=
  let dim : Module.finrank ℝ (N₁.row c).ker = n :=
    (P.menu c hc).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  (stdOrthonormalBasis ℝ (N₁.row c).ker).reindex (finCongr dim)

theorem registered_visit_attach_le_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : OrthonormalBasis (Fin n) ℝ V) (i : Fin n) :
    ‖ContinuousLinearMap.smulRightL ℝ V ℂ (e.toBasis.coord i).toContinuousLinearMap‖ ≤ 1 := by
  apply (registered_gain_attach _).trans
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(e.toBasis.repr x i : ℂ)‖ ≤ 1*‖x‖
  rw [Complex.norm_real,e.coe_toBasis_repr_apply,one_mul]
  exact (PiLp.norm_apply_le (e.repr x) i).trans_eq (e.repr.norm_map x)

private theorem registered_visit_apply_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (x : V) :
    ‖ContinuousLinearMap.apply ℝ W x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (f.le_opNorm x).trans_eq (mul_comm _ _)

/-- The common projection price works on every member of this basis.
Both the drift and the constant jet use that very same price. -/
theorem registered_visit_projection {J : ℕ} {d w gate : Pos}
    {C R : ℝ} {u c : X} {proj : X → S →L[ℝ] S} {θ : X → ℝ}
    (paid : ForcingJet (J+1) w (ball u (2*(gate:ℝ))) (ball u (2*(gate:ℝ))) proj C)
    (held : tsupport θ ⊆ ball u (2*(gate:ℝ)))
    (rp : 0 < R) (flat : ∀ y : X, ‖y‖ < R → θ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1)
    (fits : (d:ℝ) ≤ gate) (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1)
    (V : Submodule ℝ S) (e : OrthonormalBasis (Fin n) ℝ V)
    (fixed : ∀ q : V, proj c q.val = q.val) :
    let U := ball u (2*(gate:ℝ))
    ∀ i : Fin n,
      ForcingJet J d U U (fun z => proj z (e.toBasis i).val) C ∧
      ForcingJet J d U U (fun z => proj z (e.toBasis i).val-(e.toBasis i).val)
        (C*(4*((gate:ℝ)/w))) := by
  intro U i
  have tested := registered_primary_projection_from_flat paid held rp flat fits narrow small
    (e.toBasis i).val (fixed _)
  have norm : ‖(e.toBasis i).val‖ = 1 := e.norm_eq_one i
  have cap := (registered_visit_apply_bound (W:=S) (e.toBasis i).val).trans_eq norm
  have test := mul_le_of_le_one_left paid.budget.2.1 cap
  exact ⟨tested.2.2.1.increase test,tested.2.2.2.increase
    (mul_le_mul_of_nonneg_right test (mul_nonneg (by norm_num)
      (div_nonneg gate.property.le w.property.le)))⟩

/-- Scalar part of the exact per-basis charge in the weighted visit. -/
def registeredVisitUnit (j : S ≃ₗ[ℝ] SymmetricSquare X) (J N : ℕ)
    (K C T cG row Ksec Kact W B₀ ρ : ℝ) (ξ : StrongDual ℝ X)
    (β : Fin 2 → StrongDual ℝ X) (E D₀ : ℝ) : ℝ :=
  let rates := registeredGainRates j ξ β J K C T cG row
  let factor := max (max B₀ (ρ^N)⁻¹) (max (4*T*B₀) B₀)
  (rates.1*(|(2:ℝ)|⁻¹*Ksec*
    (D₀+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E)*factor

/-- A single price precedes every centre, amplitude, kernel and choice of
orthonormal basis. Both tests and both real parts are included. -/
theorem registered_visit_factor_uniform
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (J N : ℕ) (rect : Finset (ℕ × ℕ))
    (K C T cG G₀ Ksec Kact W B₀ ρ freq right left : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X),
      ‖ξ‖ ≤ freq → ‖β‖ ≤ right →
    ∀ (V : Submodule ℝ S) (e : OrthonormalBasis (Fin n) ℝ V) (tests : Fin 2 → V),
      (∀ i, ‖tests i‖ ≤ left) → ∀ (d : Pos) (ℓ : ℝ), 0 < ℓ → (d:ℝ) ≤ ℓ →
      let basis := e.toBasis
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ V ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let E := ∑ i, max 1 ‖evaluate i‖
      let D₀ := ((J+2:ℕ):ℝ)*(‖im‖+‖re‖)
      let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
      let unit := registeredVisitUnit j J N K C T cG row Ksec Kact W B₀ ρ ξ β E D₀
      (∑ i, ‖attach i‖ * ((rect.card:ℝ)*unit)) ≤ fee := by
  classical
  let A := StrongDual ℝ X × (Fin 2 → StrongDual ℝ X) × ℝ × ℝ
  let Dmax := ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)
  let Z : Set A := closedBall 0 freq ×ˢ closedBall 0 right ×ˢ Icc 0 (2*max 1 left) ×ˢ Icc 0 Dmax
  have compact : IsCompact Z := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))
  let unit := fun z : A => registeredVisitUnit j J N K C T cG |G₀| Ksec Kact W B₀ ρ
    z.1 z.2.1 z.2.2.1 z.2.2.2
  have smooth : Continuous unit := by
    have hξ : Continuous (fun z : A => ‖z.1‖) := continuous_fst.norm
    have hβ : Continuous (fun z : A => z.2.1) := continuous_fst.comp continuous_snd
    have he : Continuous (fun z : A => z.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hd : Continuous (fun z : A => z.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hc (i : Fin 2) : Continuous (fun z : A =>
        ‖contractionKernelCovectorOperator j.toLinearMap (z.2.1 i)‖) :=
      ((contractionKernelCovectorOperator j.toLinearMap).continuous.comp
        ((continuous_apply i).comp hβ)).norm
    dsimp only [unit,registeredVisitUnit,registeredGainRates,registeredCutCost]
    repeat' first
      | exact continuous_const
      | exact hξ
      | exact hc 0
      | exact hc 1
      | exact he
      | exact hd
      | apply Continuous.abs
      | apply Continuous.add
      | apply Continuous.mul
  obtain ⟨U,high⟩ := compact.bddAbove_image smooth.continuousOn
  refine ⟨(n:ℝ)*((rect.card:ℝ)*|U|),by positivity,?_⟩
  intro ξ β hf hr V e tests ht d ℓ lp fit basis attach evaluate re im E D₀ row amount
  have emax : E ≤ 2*max 1 left := by
    calc
      E ≤ ∑ _i : Fin 2, max 1 left := Finset.sum_le_sum fun i _ =>
        max_le_max le_rfl ((registered_visit_apply_bound (W:=ℂ) (tests i)).trans (ht i))
      _ = _ := by simp [nsmul_eq_mul]
  have dmax : D₀ ≤ Dmax := by
    have bounded (f : ℂ →L[ℝ] ℝ) : ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) f‖ ≤ ‖f‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro g
      exact f.opNorm_comp_le g
    exact mul_le_mul_of_nonneg_left (add_le_add (bounded _) (bounded _)) (Nat.cast_nonneg _)
  let z : A := (ξ,β,E,D₀)
  have mem : z ∈ Z := by
    refine ⟨?_,?_,⟨Finset.sum_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _)),emax⟩,⟨?_,dmax⟩⟩
    · simpa only [mem_closedBall,dist_zero_right] using hf
    · simpa only [mem_closedBall,dist_zero_right] using hr
    · change 0 ≤ D₀
      unfold D₀
      positivity
  have eq : amount = unit z := by
    have same : row = |G₀| := by
      unfold row
      rw [max_eq_left ((div_le_one lp).mpr fit),one_pow,one_mul]
    unfold amount
    rw [same] <;> rfl
  have top : amount ≤ |U| := by
    rw [eq]
    exact (show unit z ≤ U from high ⟨z,mem,rfl⟩).trans (le_abs_self _)
  calc
    _ ≤ ∑ _i : Fin n, (rect.card:ℝ)*|U| := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left top (Nat.cast_nonneg _))
        (norm_nonneg (attach i))).trans
          (mul_le_of_le_one_left (by positivity) (registered_visit_attach_le_one e i))
    _ = _ := by simp [nsmul_eq_mul]

#print axioms MaterialHaarRoom.registered_visit_basis
#print axioms registeredVisitUnit
#print axioms registered_visit_apply_bound
#print axioms registered_visit_attach_le_one
#print axioms registered_visit_projection
#print axioms registered_visit_factor_uniform

end RegisteredPrimaryFixedPrice

section RegisteredPrimaryPrepaid
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 24000000

/-- Read the actual frequency from the purchased Gaussian tuple and
both right columns from the radial bill. -/
theorem MaterialHaarRoom.registered_visit_symbols
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    {rad floor cap K : ℝ} (bought : P.PolynomialGaussianBounds rad floor cap)
    (radius : P.samplingRadius ≤ rad) (right : P.RightPrice K)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j)) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    ‖field.frequency addr‖ ≤ cap ∧ ‖field.angular.right addr‖ ≤ K := by
  intro field addr
  have tuple := (bought c hc j P.samplingRadius ⟨P.radius_pos.le,radius⟩ t 1).2
  have cols := (right c hc j t).2
  have nn : 0 ≤ K := (norm_nonneg _).trans ((le_max_left _ _).trans cols)
  constructor
  · simp only [MaterialHaarRoom.sheetPolynomial,one_smul,Prod.norm_def] at tuple
    exact (le_max_left _ _).trans tuple
  · apply (pi_norm_le_iff_of_nonneg nn).2
    intro i
    fin_cases i
    · exact (le_max_left _ _).trans cols
    · exact (le_max_right _ _).trans cols

/-- The projection price is chosen before every chart, centre, scale
and site. Only the upper bound for the product of row costs enters.
A positive metric is already witnessed by any admissible centre. -/
theorem registered_visit_projection_price (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (dim J : ℕ) (upper inverse : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
      {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
      {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S dim F₁ chart σ₁}
      {yc : X} (P : MaterialHaarRoom law body N₁ yc) (c : X), c ∈ P.window →
    ∀ {ord : ℕ} {Z : Set X} {ℓ Δ cG G₀ R₀ F₀ E₀ : ℝ},
      N₁.stress = tensor → N₁.metric = (fun _ => metric) →
      PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) (P.window ∩ chart.target)
        Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → ∀ ell : 0 < ℓ,
      ∀ U : Set X, IsOpen U → U ⊆ P.window → U ⊆ Z →
        ForcingJet (J+1) (⟨ℓ,ell⟩ : Pos) U U
          (fun z => metricKernelProjection (N₁.metric z) (N₁.row z)) C := by
  by_cases positive : ∀ v : S, v ≠ 0 → 0 < metric v v
  · obtain ⟨Mrow,_,rows⟩ := exists_physical_material_row_jet_price (k:=dim)
      tensor (J+1) |upper| (abs_nonneg _)
    obtain ⟨C,nn,buy⟩ := Endpoint.exists_physical_projection_positive_jet_price
      (n:=n) (q:=dim) metric positive Mrow inverse (J+1)
    refine ⟨C,nn,?_⟩
    intro Host law body F₁ chart σ₁ N₁ yc P c center ord Z ℓ Δ cG G₀ R₀ F₀ E₀
      stress same geo bound order ell U op room sample
    let w : Pos := ⟨ℓ,ell⟩
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let B := physicalMaterialShapeRow N₁.stress σ₁ G N₁.frame str
    have inside : U ⊆ P.window ∩ chart.target :=
      fun _ hz => ⟨room hz,N₁.inside (P.inDomain (room hz))⟩
    have localGeo : PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str U U w 1 (J+1)
        cG G₀ |upper| inverse F₀ E₀ := by
      refine ⟨geo.smooth.mono inside,fun z hz => geo.immersion z (inside hz),
        fun z hz => geo.gram z (sample hz),fun i hi z hz => geo.position i (hi.trans order) z (sample hz),
        geo.rowSmooth.mono inside,fun z hz => geo.onto z (inside hz),fun z hz => geo.reading z (inside hz),
        fun z hz => geo.normal z (inside hz),fun i => (geo.components i).mono inside,?_,
        geo.frameSmooth.mono inside,geo.strengthSmooth.mono inside,fun z hz => geo.inverse z (sample hz),
        fun i hi z hz => geo.frameJets i (hi.trans order) z (sample hz)⟩
      intro i lo hi z hz
      rw [mul_one]
      exact (geo.rows i lo (hi.trans order) z (sample hz)).trans (bound.trans (le_abs_self _))
    rw [← stress] at rows
    have price := rows w U U σ₁ 1 cG G₀ inverse F₀ E₀ G N₁.frame str op Subset.rfl le_rfl localGeo
    have paid := buy w U U B op Subset.rfl localGeo.onto localGeo.rowSmooth price.1 localGeo.inverse
    apply ForcingJet.congr op Subset.rfl paid
    intro z hz
    have row := normalChart_physical_shape N₁ z (P.inDomain (room hz))
      (geo.smooth.contDiffAt ((P.openWindow.inter chart.open_target).mem_nhds (inside hz)))
    simp only [B,G,str,row,same]
  · refine ⟨0,le_rfl,?_⟩
    intro Host law body F₁ chart σ₁ N₁ yc P c center ord Z ℓ Δ cG G₀ R₀ F₀ E₀ stress same
    apply False.elim
    apply positive
    simpa only [same] using N₁.positive c (P.inDomain center)

#print axioms MaterialHaarRoom.registered_visit_symbols
#print axioms registered_visit_projection_price
end RegisteredPrimaryPrepaid

section RegisteredPrimaryOldCellUse
open scoped Classical
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 36000000

/-- Both branches use one price fixed before the tests are chosen.
Only the difference jet needs to see the position of the center. -/
theorem registered_visit_projection_old_cell {J : ℕ} {d w : Pos}
    {C r : ℝ} {u c : X} {proj : X → S →L[ℝ] S}
    (paid : ForcingJet (J+1) w (ball u (2*r)) (ball u (2*r)) proj C)
    (fits : (d:ℝ) ≤ r) (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1)
    (V : Submodule ℝ S) (e : OrthonormalBasis (Fin n) ℝ V)
    (fixed : ∀ q : V, proj c q.val = q.val) :
    let U := ball u (2*r)
    let T := max C 1
    let shift := T*(if c ∈ U then 4*(r/(w:ℝ)) else 2)
    ∀ i : Fin n,
      ForcingJet J d U U (fun z => proj z (e.toBasis i).val) T ∧
      ForcingJet J d U U (fun z => proj z (e.toBasis i).val-(e.toBasis i).val) shift := by
  intro U T shift i
  let q := (e.toBasis i).val
  let ev := ContinuousLinearMap.apply ℝ S q
  have tested := registered_old_cell_projection (d:=d) (c:=c) (u:=u) (r:=r)
    paid fits narrow (narrow.trans small) q (fixed (e.toBasis i))
  have unit : ‖q‖ = 1 := e.norm_eq_one i
  have cap : ‖ev‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    exact (f.le_opNorm q).trans_eq (by rw [unit,mul_one,one_mul])
  have price : max (‖ev‖*C) ‖q‖ ≤ T :=
    max_le_max (mul_le_of_le_one_left paid.budget.2.1 cap) unit.le
  have nn : 0 ≤ (if c ∈ U then 4*(r/(w:ℝ)) else 2) := by
    split
    · exact mul_nonneg (by norm_num) (div_nonneg (d.property.le.trans fits) w.property.le)
    · norm_num
  exact ⟨tested.2.1.increase price,tested.2.2.increase (mul_le_mul_of_nonneg_right price nn)⟩

#print axioms registered_visit_projection_old_cell

/-- At a sampled centre use the physical projection price and the
orthonormal kernel frame in the very same factor. The upper bounds for
the two Gaussian inputs and for the physical rows stay outside the site. -/
theorem registered_visit_factor_actual_old_cell_scaled
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (dim J N : ℕ) (rect : Finset (ℕ × ℕ))
    (K C cG G₀ upper inverse Ksec Kact W B₀ ρ freq right left : ℝ) :
    ∃ T fee : ℝ, 0 ≤ T ∧ 0 ≤ fee ∧
    ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
      {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
      {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S dim F₁ chart σ₁}
      {yc : X} (P : MaterialHaarRoom law body N₁ yc)
      (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
      {rad floor : ℝ}, P.PolynomialGaussianBounds rad floor freq → P.samplingRadius ≤ rad →
      P.RightPrice right →
    ∀ {ord : ℕ} {Z : Set X} {ℓ Δ cG₁ G₁ R₀ F₀ E₀ : ℝ},
      N₁.stress = tensor → N₁.metric = (fun _ => metric) →
      PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) (P.window ∩ chart.target)
        Z ℓ Δ ord cG₁ G₁ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → 0 < ℓ → ℓ ≤ 1 →
    ∀ {d : Pos} {r : ℝ} {u : X},
      (d:ℝ) ≤ r → (d:ℝ) ≤ ℓ →
      let U := ball u (2*r)
      U ⊆ P.window → U ⊆ Z →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c hc t)
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      (∀ i, ‖field.angular.left addr i‖ ≤ left) →
      let basis := (P.registered_visit_basis c hc).toBasis
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ V ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let E := ∑ i, max 1 ‖evaluate i‖
      let D₀ := ((J+2:ℕ):ℝ)*(‖im‖+‖re‖)
      let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
      let unit := registeredVisitUnit N₁.stress J N K C T cG row Ksec Kact W B₀ ρ
        (field.frequency addr) (field.angular.right addr) E D₀
      let k := fun i z => metricKernelProjection (N₁.metric z) (N₁.row z) (basis i).val
      (∑ i, ‖attach i‖ * ((rect.card:ℝ)*unit)) ≤ fee ∧
      (∀ i, ForcingJet J d U U (k i) T) ∧
      (∀ i, ForcingJet J d U U (fun z => k i z-(basis i).val)
        (T*(if c ∈ U then 4*(r/ℓ) else 2))) := by
  obtain ⟨Cproj,cn,paid⟩ := registered_visit_projection_price (M:=M) tensor metric dim J upper inverse
  let T := max Cproj 1
  have tn : 0 ≤ T := cn.trans (le_max_left _ _)
  obtain ⟨fee,nn,price⟩ := registered_visit_factor_uniform tensor J N rect K C T cG G₀
    Ksec Kact W B₀ ρ freq right left
  refine ⟨T,fee,tn,nn,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j c hc t rad floor early fit rightPaid
    ord Z ℓ Δ cG₁ G₁ R₀ F₀ E₀ stress constant geo rows order lp small d r u
    fits narrow U inside sample field addr physical V tests test
    basis attach evaluate re im E D₀ row unit k
  obtain ⟨hf,hr⟩ := P.registered_visit_symbols early fit rightPaid j c hc t
  have radius : 0 < r := d.property.trans_le fits
  have anchor : u ∈ P.window := inside (mem_ball_self (by positivity))
  have proj := paid P u anchor stress constant geo rows order lp U isOpen_ball inside sample
  have each := registered_visit_projection_old_cell (d:=d) (w:=⟨ℓ,lp⟩) (r:=r) (u:=u) (c:=c)
    proj fits narrow small V
    (P.registered_visit_basis c hc) (fun q =>
      metricKernelProjection_of_mem (N₁.metric c) (N₁.row c) q.val q.property)
  refine ⟨?_,fun i => (each i).1,fun i => (each i).2⟩
  unfold unit
  rw [stress]
  exact price _ _ hf hr V (P.registered_visit_basis c hc) tests test d ℓ lp narrow

#print axioms registered_visit_factor_actual_old_cell_scaled

theorem registered_visit_factor_actual_old_cell
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (dim J N : ℕ) (rect : Finset (ℕ × ℕ))
    (K C cG G₀ upper inverse Ksec Kact W B₀ ρ freq right left : ℝ) :
    ∃ T fee : ℝ, 0 ≤ T ∧ 0 ≤ fee ∧
    ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
      {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
      {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S dim F₁ chart σ₁}
      {yc : X} (P : MaterialHaarRoom law body N₁ yc)
      (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
      {rad floor : ℝ}, P.PolynomialGaussianBounds rad floor freq → P.samplingRadius ≤ rad →
      P.RightPrice right →
    ∀ {ord : ℕ} {Z : Set X} {ℓ Δ R₀ F₀ E₀ : ℝ},
      N₁.stress = tensor → N₁.metric = (fun _ => metric) →
      PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) (P.window ∩ chart.target)
        Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → 0 < ℓ → ℓ ≤ 1 →
    ∀ {d : Pos} {r : ℝ} {u : X},
      (d:ℝ) ≤ r → (d:ℝ) ≤ ℓ →
      let U := ball u (2*r)
      U ⊆ P.window → U ⊆ Z →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c hc t)
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      (∀ i, ‖field.angular.left addr i‖ ≤ left) →
      let basis := (P.registered_visit_basis c hc).toBasis
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ V ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let E := ∑ i, max 1 ‖evaluate i‖
      let D₀ := ((J+2:ℕ):ℝ)*(‖im‖+‖re‖)
      let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
      let unit := registeredVisitUnit N₁.stress J N K C T cG row Ksec Kact W B₀ ρ
        (field.frequency addr) (field.angular.right addr) E D₀
      let k := fun i z => metricKernelProjection (N₁.metric z) (N₁.row z) (basis i).val
      (∑ i, ‖attach i‖ * ((rect.card:ℝ)*unit)) ≤ fee ∧
      (∀ i, ForcingJet J d U U (k i) T) ∧
      (∀ i, ForcingJet J d U U (fun z => k i z-(basis i).val)
        (T*(if c ∈ U then 4*(r/ℓ) else 2))) := by
  obtain ⟨T,fee,tn,nn,pay⟩ := registered_visit_factor_actual_old_cell_scaled (M:=M)
    tensor metric dim J N rect K C cG G₀ upper inverse Ksec Kact W B₀ ρ freq right left
  refine ⟨T,fee,tn,nn,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j c hc t rad floor early fit rightPaid
    ord Z ℓ Δ R₀ F₀ E₀ stress constant geo
  exact pay P j c hc t early fit rightPaid stress constant geo

#print axioms registered_visit_factor_actual_old_cell

section RegisteredPhysicalWindowInverse
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 18000000

/-- The actual purchased window covers centres outside the old mask
as well. Transfer its right inverse to the Euclidean one at fixed cost. -/
theorem registered_visit_window_inverse (dim : ℕ) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (invoice : ℝ) :
    ∃ inverse : ℝ, 0 ≤ inverse ∧
      ∀ {F₁ : M → Target} {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ}
        (N₁ : NormalMeanChart S dim F₁ chart σ₁) {ord : ℕ} {Z : Set X} {t rows : ℝ},
      PurchasedNormalRowBounds N₁ metric ord Z t rows invoice →
      ∀ c ∈ Z,
        ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
          (N₁.row c)‖ ≤ inverse := by
  let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  obtain ⟨C,nn,transfer⟩ := exists_metricRowRightInverse_transfer_price
    (W:=CriticalEmbedding.E dim) riesz (fun _ h => real_inner_self_pos.mpr h)
  refine ⟨(1+C)*|invoice|,mul_nonneg (add_nonneg zero_le_one nn) (abs_nonneg _),?_⟩
  intro F₁ chart σ₁ N₁ ord Z t rows paid c hc
  obtain ⟨_,right,bound,_⟩ := paid.1 c hc
  have price := (transfer (N₁.row c) (metricRowRightInverse metric (N₁.row c)) right).2.2
  exact price.trans (mul_le_mul_of_nonneg_left (bound.trans (le_abs_self _))
    (add_nonneg zero_le_one nn))

#print axioms registered_visit_window_inverse
end RegisteredPhysicalWindowInverse

section RegisteredPhysicalSampleInverse
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 18000000

/-- At a sampled centre, the ordinary right-inverse bill needed for
the compact tube is exactly a field of the physical row geometry. -/
theorem MaterialHaarRoom.registered_visit_inverse
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    {ord : ℕ} {Z : Set X} {ℓ Δ cG G₀ R₀ inverse F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀)
    (c : X) (hc : c ∈ P.window) (sample : c ∈ Z) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (N₁.row c)‖ ≤ inverse := by
  have mem : c ∈ P.window ∩ chart.target := ⟨hc,N₁.inside (P.inDomain hc)⟩
  have eq := normalChart_physical_shape N₁ c (P.inDomain hc)
    (geo.smooth.contDiffAt ((P.openWindow.inter chart.open_target).mem_nhds mem))
  simpa only [eq] using geo.inverse c sample

#print axioms MaterialHaarRoom.registered_visit_inverse
end RegisteredPhysicalSampleInverse

section RegisteredPhysicalLeft
open CriticalEmbedding.ThirdBatch06
open MeasureTheory Metric Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
open Matrix GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 42000000

/-- Recover an element of the span of two tests by applying a left
inverse to its measured column. The span is given by its annihilator. -/
private theorem registered_left_recovery
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (q : Fin 2 → V) (read : V →ₗ[ℝ] (Fin n → ℂ))
    (ind : LinearIndependent ℝ (read ∘ q)) (v : V)
    (hit : ∀ f : StrongDual ℝ V, (∀ i, f (q i) = 0) → f v = 0)
    (zero : read v = 0) : v = 0 := by
  classical
  let B := Fintype.linearCombination ℝ (read ∘ q)
  let T := (Fintype.linearCombination ℝ q).comp (B.leftInverse.comp read)
  have onTest (i : Fin 2) : T (q i) = q i := by
    have eq := LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr ind.fintypeLinearCombination_injective) (Pi.single i (1:ℝ))
    have coord : B.leftInverse (read (q i)) = Pi.single i 1 := by
      simpa only [B,Fintype.linearCombination_apply_single,one_smul,Function.comp_apply] using eq
    simp only [T,LinearMap.comp_apply,coord,Fintype.linearCombination_apply_single,one_smul]
  have onV : T v = 0 := by simp only [T,LinearMap.comp_apply,zero,map_zero]
  let f := InnerProductSpace.toDual ℝ V v
  let g := f - f.comp T.toContinuousLinearMap
  have vanishes (i : Fin 2) : g (q i) = 0 := by
    change f (q i)-f (T (q i))=0
    rw [onTest,sub_self]
  have endEq := hit g vanishes
  change f v-f (T v)=0 at endEq
  rw [onV,map_zero,sub_zero] at endEq
  by_contra nz
  exact (real_inner_self_pos.mpr nz).ne' endEq

/-- The first measured matrix and the two left-null equations fix
each test. No normalization of an independently chosen frame is used. -/
theorem MaterialHaarRoom.registered_left_unique
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (other : Fin 2 → S) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
      (fderiv ℝ N₁.row c) ξ β
    Module.finrank ℝ sym.ker=2 →
    (∀ i, other i ∈ (N₁.row c).ker ∧ ∀ y, mixedStressCovector N₁.stress ξ y (other i) = 0) →
    (pair other).1 = (pair (field.angular.left addr)).1 → field.angular.left addr = other := by
  classical
  intro field addr ξ β sym pair rank null same
  let V := (N₁.row c).ker
  let Q := field.angular.left addr
  have data := field.angular.physical addr (field.inside c hc t)
  let q := fun i => (⟨Q i,(data.2.1 i).1⟩ : V)
  let q' := fun i => (⟨other i,(null i).1⟩ : V)
  let cols := registeredProfileColumns N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) ξ β
  let read : V →ₗ[ℝ] (Fin n → ℂ) := LinearMap.pi fun i => (cols.1 i).toLinearMap
  have first (k : Fin n) (i : Fin 2) : read (q i) k = (pair Q).1 k i :=
    (registeredProfileColumns_read N₁.stress (N₁.metric c) P.basis (N₁.row c)
      (fderiv ℝ N₁.row c) ξ β Q (fun i => (data.2.1 i).1) k i).1
  have second (k : Fin n) (i : Fin 2) : read (q' i) k = (pair Q).1 k i := by
    rw [show (pair Q).1 = (pair other).1 from same.symm]
    exact (registeredProfileColumns_read N₁.stress (N₁.metric c) P.basis (N₁.row c)
      (fderiv ℝ N₁.row c) ξ β other (fun i => (null i).1) k i).1
  have ind : LinearIndependent ℝ (read ∘ q) := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff relation
    let v := fun i => (coeff i : ℂ)
    have xv : (pair Q).1 *ᵥ v = 0 := by
      funext k
      have row := congrFun relation k
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,first,
        Complex.real_smul] at row
      simpa only [Matrix.mulVec,dotProduct,v,mul_comm,Pi.zero_apply] using row
    have gram : (phaseRowGram (pair Q).1 (pair Q).2).PosDef := data.2.2.2.2.2.2.1
    have cancel : (phaseRowGram (pair Q).1 (pair Q).2) *ᵥ v = 0 := by
      rw [phaseRowGram_eq_weighted (field.angular.hessian addr) (pair Q).1 (pair Q).2
        data.2.2.1 data.2.2.2.1,← Matrix.mulVec_mulVec,xv,Matrix.mulVec_zero]
    have eq : v = 0 := gram.mulVec_injective (cancel.trans (Matrix.mulVec_zero _).symm)
    exact fun i => Complex.ofReal_eq_zero.mp (congrFun eq i)
  obtain ⟨T,hit,_⟩ := P.pure_draw_complementary_section j c hc t rank
  funext i
  have eq : q i - q' i = 0 := by
    apply registered_left_recovery q read ind
    · intro f hf
      have h := (hit f).mp hf
      rw [← h,map_sub]
      change mixedStressCovector N₁.stress ξ (T f) (Q i) -
        mixedStressCovector N₁.stress ξ (T f) (other i) = 0
      exact sub_eq_zero.mpr (((data.2.1 i).2 (T f)).trans ((null i).2 (T f)).symm)
    · rw [map_sub]
      exact sub_eq_zero.mpr (funext fun k => (first k i).trans (second k i).symm)
  exact congrArg Subtype.val (sub_eq_zero.mp eq)

private theorem registered_right_diagonal {ξ b c : StrongDual ℝ X} (nz : ξ ≠ 0)
    (diag : ∀ u, ξ u*b u = ξ u*c u) : b = c := by
  obtain ⟨u,hu⟩ : ∃ u, ξ u ≠ 0 := by
    by_contra! h
    exact nz (ContinuousLinearMap.ext h)
  have first := mul_left_cancel₀ hu (diag u)
  apply ContinuousLinearMap.ext
  intro v
  by_cases hv : ξ v = 0
  · have h := diag (u+v)
    simp only [map_add,hv,add_zero,first] at h
    exact add_left_cancel (mul_left_cancel₀ hu h)
  exact mul_left_cancel₀ hv (diag v)

#print axioms registered_left_recovery
#print axioms MaterialHaarRoom.registered_left_unique
#print axioms registered_right_diagonal
end RegisteredPhysicalLeft

section RegisteredPhysicalLeftRadial
open MeasureTheory Metric GlobalEmbedding.Upgrade Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
open Matrix GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 50000000

/-- Joint recovery uses the actual angular data. The ground vectors fix
both right columns. The first matrix then fixes both left columns. -/
theorem MaterialHaarRoom.registered_radial_left
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X) (Q : Fin 2 → S)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (raw : NativePhysicalSampleAt N₁.stress (N₁.metric c) P.basis (N₁.row c)
      (fderiv ℝ N₁.row c) ξ b Q H) (α : ℝ) (ha : 1 ≤ α) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let sym := mixedStressPencil N₁.stress (N₁.row c) (field.frequency addr)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
      (fderiv ℝ N₁.row c)
    Module.finrank ℝ sym.ker=2 →
    (field.frequency addr = α • ξ) →
    (∀ i, field.angular.realGround i addr = radialGroundGain n α • N₁.groundVector c ξ (b i)) →
    (pair (field.frequency addr) (field.angular.right addr) (field.angular.left addr)).1 =
      (pair ξ b Q).1 →
    ∀ i, ‖field.angular.left addr i‖ ≤ α^2*‖Q i‖ := by
  intro field addr sym pair rank freq ground matrix
  have data := field.angular.physical addr (field.inside c hc t)
  let gain := radialGroundGain n α/α
  have pos := zero_lt_one.trans_le ha
  have gp : 0 < gain := div_pos (radialGroundGain_pos n pos) pos
  have nz : ξ ≠ 0 := (registered_native_polarizations raw).1
  have right : field.angular.right addr = (fun i => gain • b i) := by
    funext i
    apply registered_right_diagonal (ξ:=ξ) nz
    intro u
    let R := registeredGroundDiagonal N₁ c u
    have diag : R (field.angular.realGround i addr) =
        field.frequency addr u*field.angular.right addr i u :=
      registered_ground_diagonal N₁ c (P.inDomain hc) (data.1 i) u
    have old : R (N₁.groundVector c ξ (b i)) = ξ u*b i u :=
      registered_ground_diagonal N₁ c (P.inDomain hc) (raw.1 i) u
    rw [ground,map_smul,old,freq,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at diag
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ pos.ne'
    calc
      _ = radialGroundGain n α*(ξ u*b i u) := (mul_assoc _ _ _).symm.trans diag.symm
      _ = _ := by unfold gain; field_simp <;> ring
  have radial := (native_sample_radial N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) ξ b Q H raw α gain pos gp.ne').1
  have eq : field.angular.left addr = (fun i => gain⁻¹ • Q i) := by
    apply P.registered_left_unique j c hc t _ rank
    · rw [freq]
      exact radial.2.1
    · change (pair (field.frequency addr) (field.angular.right addr) (fun i => gain⁻¹ • Q i)).1 = _
      apply Eq.trans _ matrix.symm
      rw [freq,right]
      exact congrArg Prod.fst (native_pair_radial N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ b Q α gain gp.ne')
  have one : 1 ≤ Real.sqrt (Real.sqrt (α^n)) := by
    have h₁ : 1 ≤ Real.sqrt (α^n) := by simpa using Real.sqrt_le_sqrt (one_le_pow₀ ha n)
    simpa using Real.sqrt_le_sqrt h₁
  have bound : gain⁻¹ ≤ α^2 := by
    rw [← one_div]
    apply (div_le_iff₀ gp).mpr
    apply one.trans_eq
    unfold gain radialGroundGain
    field_simp <;> ring
  intro i
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp)]
  exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)

#print axioms MaterialHaarRoom.registered_radial_left
end RegisteredPhysicalLeftRadial
end RegisteredPrimaryOldCellUse
end RegisteredPrimaryWeightedVisit

open CriticalEmbedding.NewBatch08

private theorem registered_signed_packet_sum (J : ℕ) (f : SchwartzMap X (StrongDual ℝ X)) :
    schwartzPacketPrice 0 (J+1) f ≤
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i f := by
  unfold schwartzPacketPrice
  rw [pow_zero,one_mul]
  apply Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
  rintro ⟨p,l⟩ hi
  have low : p ≤ 0 := (Finset.mem_Iic.mp hi).1
  have high : l ≤ J+1 := (Finset.mem_Iic.mp hi).2
  have eq := Nat.eq_zero_of_le_zero low
  subst p
  exact Finset.single_le_sum (fun _ _ => apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le high))

/-- The two tail inputs of the slow profile estimate. Multiplying
the exact inverse bill by the original width restores the power
y/2 on the direct term and y/2 - η on the angular term. -/
theorem registered_signed_packet_tail (J : ℕ) (a b : SchwartzMap X (StrongDual ℝ X))
    (h₀ y η direct Ksec Kact size sectionFee : ℝ) (hp : 0 < h₀)
    (paid : (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l a) +
        (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l b) ≤ sectionFee)
    (bound : sectionFee ≤ |(2:ℝ)|⁻¹*Ksec*(direct +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*h₀^(-η)*size))) :
    let width := Real.sqrt (h₀^y)
    let price := |(2:ℝ)|⁻¹*Ksec*(h₀^(y/2)*direct +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*Kact*h₀^(y/2-η)*size)
    width*schwartzPacketPrice 0 (J+1) a ≤ price ∧ width*schwartzPacketPrice 0 (J+1) b ≤ price := by
  intro width price
  have scale : width = h₀^(y/2) := by
    unfold width
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    congr 1
    ring
  have upper : width*sectionFee ≤ price := by
    apply (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)).trans_eq
    unfold price
    rw [scale,sub_eq_add_neg,Real.rpow_add hp]
    ring
  have first := (registered_signed_packet_sum J a).trans
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      apply_nonneg (SchwartzMap.seminorm ℝ 0 i) b)).trans paid)
  have second := (registered_signed_packet_sum J b).trans
    ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      apply_nonneg (SchwartzMap.seminorm ℝ 0 i) a)).trans paid)
  exact ⟨(mul_le_mul_of_nonneg_left first (Real.sqrt_nonneg _)).trans upper,
    (mul_le_mul_of_nonneg_left second (Real.sqrt_nonneg _)).trans upper⟩

#print axioms registered_signed_packet_tail

end RegisteredSignedSectionPrices

/-- A single globally indexed primary. The matrix election uses exactly
the same keys as the two original radial packets and both phase tables. -/
theorem registered_joined_radial_window [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N sheets degree slots:ℕ) (C₀:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds radius rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (carried : ∀ o:L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee) :
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let bill := fee*price + value*price^3
    let priceOne : 1 ≤ price := (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun k => (site.closed k).isCompact) site.inside 2).choose_spec.1.trans
        (le_max_right _ _)
    let priceNN := zero_le_one.trans priceOne
    let billNN : 0 ≤ bill := add_nonneg (mul_nonneg feeNN priceNN) (mul_nonneg vNN (pow_nonneg priceNN 3))
    let entry := (registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ
      site.atlas.radius_pos billNN).2.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo := span*h₀^(e/2-par.β)
    let big := factor*Real.sqrt (h₀^e)
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let own := fun a : Key => owner a.2.1.val
    let ref := fun (a k : Key) => site.chart (own k) ((site.chart (own a)).symm (center a))
    let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
    let sheet := fun a : Key => (trace a.2.1.val).registered_sheet (anchors:=fullBank) a.2.2.1.1
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n b ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∀ (packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C₀ par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      let geometry := fun t => Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      let reach := fun t : Fin 2 => Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
      let W := registered_band_weight U
      let I := Σ t : Fin 2, Fin (U t).weight.count
      let decode : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
      let picked := fun l : Fin W.weight.count => geometry (decode l).1 (decode l).2
      let rooms := fun l : Fin W.weight.count => room (decode l).1 (decode l).2
      let fine := fun l : Fin W.weight.count => decide (x (decode l).1 ≠ e)
      let waves := chargedWavelengthRegister (fun l => if fine l then h₀^(e+2*par.β) else h₀^e) later
      let rate₀ := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
      W.weight.field = (U 0).weight.field + (U 1).weight.field ∧
      (∀ l, W.label l = Finsupp.single (Sum.inl l.val) 1) ∧
      (∀ l : Fin W.weight.count, W.weight.wavelength l = waves (Sum.inl l.val)) ∧
      ∃ number : Key ≃ Fin W.weight.count,
        (∀ a, decode (number a) = ⟨a.1,ticket a⟩) ∧
      ∃ (src : Fin W.weight.count → FixedGaussianMaterial site)
        (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) waves) W),
        P.countRate = 2*rate₀.coefficient ∧ P.loss = rate₀.loss*⟨par.β,par.beta_pos.le⟩ ∧
        Eᵣ.ChargedBufferedLayout Rᵣ P src picked rooms ∧
        (∀ l, ‖(picked l).2.2‖ ≤ value) ∧
        (∀ a : Key, rooms (number a) = a.2.1 ∧ (src (number a)).center = center a ∧
          P.body (number a) ⊆ Metric.closedBall (center a) (reach a.1) ∧
          center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) ∧
          (picked (number a)).1 = own a) ∧
        ∀ (origins:L→Model) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          let z₀ := nativeGridCenter (origins o) b idx
          let hit := fun a : Key => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm y ∈ (site.chart (P.source (number a))).symm '' P.body (number a)
          let J := fun a : Key => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
          ∀ a k, hit a → hit k →
            k ∈ zone a ∧ ref a a = center a ∧
            ‖(picked (number k)).2.2.comp (J k) - (rf a k (draw k)).comp (J a)‖ ≤ h₀^par.detLoss/4) := by
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  obtain ⟨one,posEntry,entryOne,all⟩ := registered_radial_ticket_window (fullBank:=fullBank)
    Rᵣ Eᵣ trace order p N sheets degree slots C₀ par x band step spacing w widthEq within bumps wide
    siteSmall sheetBound cut rate value positive early admitted arity selected A δ₀ fee hA hδ feeNN vNN
    compare carried hJ joint
  refine ⟨one,posEntry,entryOne,?_⟩
  intro low
  obtain ⟨hp,hw,b,bigEq,path,fits,collar,mesh,coord,read⟩ := all low
  refine ⟨hp,hw,b,bigEq,path,fits,collar,mesh,coord,?_⟩
  intro idv chartRead rf packets other later index atoms prim U lay room ticket geometry draw reach
    W I decode picked rooms fine waves rate₀
  obtain ⟨enumerate,encoded,src,cover,layout,baseData,pair⟩ :=
    read packets (fun _ => other) (fun _ => later)
  let number : Key ≃ Fin W.weight.count := enumerate.trans decode.symm
  have decodeNumber (a : Key) : decode (number a) = ⟨a.1,ticket a⟩ :=
    (decode.apply_symm_apply (enumerate a)).trans (encoded a)
  refine ⟨registered_band_weight_field U,fun _ => rfl,?_,number,decodeNumber,?_⟩
  · intro l
    have expEq : (if fine l then h₀^(e+2*par.β) else h₀^e) = h₀^(x (decode l).1) := by
      by_cases h : x (decode l).1 = e
      · simp [fine,h]
      · have second := (band (decode l).1).resolve_left h
        have hf : fine l = true := decide_eq_true h
        rw [if_pos hf,second]
    have sq : (d (decode l).1:ℝ)^2 = h₀^(x (decode l).1) :=
      Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
    change (d (decode l).1:ℝ)^2 = _
    simp only [sq,waves,chargedWavelengthRegister,dif_pos l.isLt,expEq]
  let joined := fun l : Fin W.weight.count => src (decode l).1 (decode l).2
  obtain ⟨P,sourceEq,bodyEq,rateEq,lossEq,buffered⟩ :=
    registered_band_cover Rᵣ Eᵣ U src geometry room
      (fun t => chargedPhaseRegister (src t) other)
      (fun t => chargedWaveRegister (U t).weight.count (d t) later) cover
      rate₀.coefficient (rate₀.loss*⟨par.β,par.beta_pos.le⟩) layout
      (chargedPhaseRegister joined other) waves
  have geomEq (a : Key) : picked (number a) = geometry a.1 (ticket a) := by
    exact congrArg (fun p : I => geometry p.1 p.2) (decodeNumber a)
  have labelEq (a : Key) : P.source (number a) = (cover a.1).source (ticket a) := by
    rw [sourceEq]
    exact congrArg (fun p : I => (cover p.1).source p.2) (decodeNumber a)
  have supportEq (a : Key) : P.body (number a) = (cover a.1).body (ticket a) := by
    rw [bodyEq]
    exact congrArg (fun p : I => (cover p.1).body p.2) (decodeNumber a)
  refine ⟨joined,P,rateEq,lossEq,buffered,?_,?_,?_⟩
  · intro l
    obtain ⟨a,rfl⟩ := number.surjective l
    rw [geomEq]
    exact (baseData a).2.2.2.2.2
  · intro a
    have roomEq : rooms (number a) = room a.1 (ticket a) := by
      exact congrArg (fun p : I => room p.1 p.2) (decodeNumber a)
    have srcEq : joined (number a) = src a.1 (ticket a) := by
      exact congrArg (fun p : I => src p.1 p.2) (decodeNumber a)
    rw [roomEq,srcEq,supportEq,geomEq]
    obtain ⟨p₁,p₂,p₃,p₄,p₅,_⟩ := baseData a
    exact ⟨p₁,p₂,p₃,p₄,p₅⟩
  intro origins o idx active z₀ hit J a k ha hk
  simp only [hit,labelEq,supportEq] at ha hk
  rw [geomEq]
  exact pair origins o idx active a k ha hk

#print axioms registered_joined_radial_window
end OriginalRegisterReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
