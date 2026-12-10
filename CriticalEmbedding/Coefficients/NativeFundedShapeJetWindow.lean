import CriticalEmbedding.Coefficients.NativeFundedPayerRows
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Endpoint.NativePaymentValidity
import CriticalEmbedding.Endpoint.NativeTerminalGeometry

import CriticalEmbedding.Coefficients.NativeFundedRecipeShapeInputs
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows

/-! The two tubes in this file are in the product operator norm of the
entire stress operator and its spatial derivative. All paid and spare
rows occur in each tube. The material frame is continued by projection
when the actual installed map is smoothed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  CriticalEmbedding.Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket
open scoped Topology ContDiff BigOperators InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section FourPart

variable {n m q : ℕ} {Reg Ord Res Ax Mode Site Donor Copy S : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)]
  [∀ x, CompleteSpace (Fib x)]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)

/-- Buy the size of the old-frame gain first. After the history is
fixed, choose both permissible late errors. The window then uses its
own acceleration, firsts, receiving axes, old position and material
frame. A constant from centering the genuine terminal position has no
effect on either part of the measured first jet. -/
theorem exists_funded_realized_jet_room
    (J : ℕ) (hJ : 1≤J) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (init : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω)
    (hp : ∀ i,ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (he : ∀ i,ContDiffOn ℝ ∞ (materialEventPhase T base i) Ω) (hi : ∀ i,0 ≤ init i)
    (radius : ℝ) (hr : 0<radius) :
    ∃ Cmin≥(1:ℝ), ∀ C≥Cmin, ∀ hist : ShapePrices, ∃ η>(0:ℝ), ∃ δ>(0:ℝ),
    ∀ (wt : Ord→X→ℝ) (amp energy : X→ℝ) (ro : Ord→ℝ) (rp rt : ℝ),
    let data := {base with ordinaryWeight:=wt,pulseAmplitude:=amp,pulseEnergy:=energy,
      ordinaryRatio:=ro,pulseRatio:=rp,terminalRatio:=rt}
    ∀ (a b : Res → (x : X) → Fin 2 → Fib x), T.PreservesEnergy a b →
    let Tact := {T with cosAccel:=a,sinAccel:=b}
    ∀ (start : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (L : ∀ x,WithLp 2 (Eu (m+1) × Fib x) →ₗᵢ[ℝ] Y) (recv : Ax→Fin (m+1))
      (pay : Donor→Fin m) (phase strength : Fin (m+1)→X→ℝ) (old : X→Y) (V obs : Set X),
    let w := workingShapeWindow (withNativeTangentLift
      (carriedTerminalWindow Tact data L recv pay phase strength old start)) V obs
    ∀ (frame : OldFrame n (criticalDim n) q) (A : ℝ),
      w.C=C → w.μ=A*rt → w.μ≤η → w.eOld+w.t+w.μ≤δ →
      ShapeInputs J K Ω init hist w frame →
    ∀ (F : X→Y) (offset : Y), EqOn F (fun x => (w.old+w.Z) x-offset) V →
      let oldShape := physicalMaterialShapeRow j w.μ F (terminalCarrierFrame w frame)
        (terminalHeldStrength frame w.C)
      let model := terminalModelShape j w frame
      ∀ y∈obs, DifferentiableAt ℝ oldShape y ∧ DifferentiableAt ℝ model y ∧
        dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) < radius/2 ∧
        ∀ target : (S →L[ℝ] Eu q) × (X →L[ℝ] (S →L[ℝ] Eu q)),
          dist (physicalShapeJetAt model y) target ≤ radius/4 →
          dist (physicalShapeJetAt oldShape y) target < 3*radius/4 := by
  obtain ⟨K₀,hK₀,fit⟩ := exists_fourPart_terminalPhysicalShape_budget
    (κ:=Donor) (G:=Copy) (q:=q) J hJ j T base init K Ω hK hΩ hKΩ hp he hi
  let gain := ‖terminalTensorStressRead (q:=q) j‖
  obtain ⟨c,hc,guard⟩ := exists_terminalShape_guard_prices (ρ:=radius/2) (gain:=gain)
    (K₀:=K₀) (half_pos hr) (ContinuousLinearMap.opNorm_nonneg (terminalTensorStressRead (q:=q) j)) hK₀.le
  refine ⟨c,hc,?_⟩
  intro C hC hist
  obtain ⟨η,hη,k,hk,run⟩ := fit C (hc.trans hC) hist
  obtain ⟨δ,hδ,late⟩ := guard C hC k hk.le
  refine ⟨η,hη,δ,hδ,?_⟩
  intro wt amp energy ro rp rt data a b keep Tact start L recv pay phase strength old V obs w
    frame A sameC sameμ small wlate inputs F offset centered oldShape model y hy
  let axis := fun i x => terminalNamedAxis (L x) (recv i)
  have evaluated := run wt amp energy ro rp rt w frame A a b (fun x => terminalWeakReader (L x))
    axis (fun i => strength (recv i)) (fun i => phase (recv i)) keep rfl rfl rfl sameC sameμ
    small (fun x _ i => terminalNamedAxis_norm (L (w.point x)) (recv i.val)) inputs
  obtain ⟨realDiff,modelDiff,paid⟩ := evaluated.2.1 y hy
  have eqjet : EqOn (physicalShapeJetAt oldShape)
      (physicalShapeJetAt (terminalPhysicalShape j w frame)) V :=
    ReachedShape.translated_material_shape_jet j w.μ F (w.old+w.Z) offset V
      inputs.valid.openDomain centered (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
  have eqshape : EqOn oldShape (terminalPhysicalShape j w frame) V :=
    fun z hz => congrArg Prod.fst (eqjet hz)
  have hv : y∈V := inputs.valid.observed hy
  have oldDiff : DifferentiableAt ℝ oldShape y :=
    (realDiff.hasFDerivAt.congr_of_eventuallyEq
      (eqshape.eventuallyEq_of_mem (inputs.valid.openDomain.mem_nhds hv))).differentiableAt
  have nonneg : 0≤w.eOld+w.t+w.μ :=
    add_nonneg (add_nonneg inputs.valid.oldError_nonneg inputs.valid.t_nonneg) inputs.valid.μ_pos.le
  have guard₀ := late (w.eOld+w.t+w.μ) 0 nonneg wlate (by positivity)
  have close : dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y)<radius/2 := by
    rw [eqjet hv]
    exact paid.trans_lt (by simpa only [gain,add_zero] using guard₀)
  refine ⟨oldDiff,modelDiff,close,?_⟩
  intro target htarget
  exact (dist_triangle (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) target).trans_lt
    (by linarith only [close,htarget])

end FourPart

section Smooth

variable {n q : ℕ} {S M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Shape" => S →L[ℝ] Eu q
local notation "Table" => (Shape) × (X →L[ℝ] (Shape))

/-- The smoothing tolerance is chosen from the same radius before the
reached correction and the smoothing scale. The continued normal frame
and the spatial derivative are those of the actual smoothed immersion. -/
theorem exists_funded_smoothed_jet_room (g : CriticalEmbedding.Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (R radius : ℝ) (hr : 0<radius) :
    ∃ cap>(0:ℝ), cap≤1 ∧ ∀ (c : «ι»→X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ μ : ℝ,0<μ → μ≤1 → ∀ (F W : M→Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖atlas.lowPosition c s W hW‖≤cap → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤atlas.radius →
    ∀ «D» : SymmetricTensorSection (I:=IM) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) atlas.part atlas.chart atlas.cutoff W «D»
    let current := installedPosition F pair.1 ((s:ℝ)*μ)
    ∀ (i : «ι») (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
    let chart := atlas.chart i
    let f := nativePosition (F ∘ (chart.symm : X→M)) (c i) s
    let fbar := nativePosition (current ∘ (chart.symm : X→M)) (c i) s
    (∀ y∈O, ‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
    ∀ (frame : X→Eu q→L[ℝ] Y) (strength : X→Eu q→L[ℝ] Eu q),
    let ν := physicalShapeColumns frame strength
    (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
      ‖ν k y‖≤R ∧ ‖fderiv ℝ (ν k) y‖≤R) →
    let actual := physicalMaterialShapeRow j μ f frame strength
    let smoothed := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
    ∀ y∈O, DifferentiableAt ℝ actual y → ∀ target : Table,
      dist (physicalShapeJetAt actual y) target ≤ 3*radius/4 →
      dist (physicalShapeJetAt smoothed y) target < radius := by
  obtain ⟨cap,hcap,unit,pay⟩ := ReachedShape.smoothed_material_shape_jet_window g atlas q j R
    (radius/4) (by positivity)
  refine ⟨cap,hcap,unit,?_⟩
  intro c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» pair current i O ho sub chart f fbar jets
    frame strength ν columns actual smoothed y hy differentiable target old
  have nearby := pay c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» i O ho sub
    jets frame strength columns y hy differentiable
  exact (dist_triangle (physicalShapeJetAt smoothed y) (physicalShapeJetAt actual y) target).trans_lt
    (by linarith only [nearby,old])

end Smooth

#print axioms exists_funded_realized_jet_room
#print axioms exists_funded_smoothed_jet_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-! The supported ordinary payer is the same row of the complete
post-pulse frame, including at boundary points of its charged copies. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Filter Manifold Matrix Bundle GlobalEmbedding.Paper
open NativeStress Continuation DenseRewrittenFunding DenseFundedCharacters Incidence Incidence.OldRows
  Incidence.OldClassification Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.SharpBaseline Incidence.PhysicalRegister Incidence.ActualCopies
  Incidence.DetectorElection Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  Installation.TerminalShapeBudget Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
  Installation.ElectedHarmonics Stress Endpoint
open scoped Classical ContDiff Topology BigOperators InnerProductSpace AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

section Invoice

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable {Ord : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The fraction is one on the full closed payer support in the
elected chart. This also covers unit strength, when the charged
strength by itself contains no information about the fraction. -/
theorem funded_payer_cutoff_on_support {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (d ds σ : Site → M → ℝ)
    (outer : ∀ s, tsupport (d s) ⊆ interior {x | ds s x=1})
    (smooth : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s))
    (layer : ∀ s, tsupport (d s) ⊆ interior {x | σ s x=1} ∧ tsupport (σ s) ⊆ interior {x | ds s x=1})
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M
      (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (Φ : M → Ax → ℝ)
    (strength : ℝ) (pulseStrength : M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n))
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) (physical : Eu n → Eu N) :
    let inv := (e.symm : Eu n → M)
    let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) data
    ∀ (initial : Window (Register n) (Label data) (Fin «D».beforePulse) (Fin 2) n N N)
      (price : plan.Entry → ℝ) (width : plan.Entry → Installation.TerminalMetricBudget.Scale),
      let v := carriedTerminalWindow F data L id id (fun i => (fun x => Φ x i) ∘ inv)
        (fun i => paidHistoryStrength «D» σ strength pulseStrength i ∘ inv)
        physical {initial with C:=strength,plan:=plan,amplitudePrice:=price,amplitudeWidth:=width}
      MapsTo v.point v.domain e.target →
      ∀ j y, y ∈ v.domain ∩ tsupport (v.b j) →
        donorFraction σ upperSiteLabel j.castSucc (inv (v.point y))=1 := by
  classical
  intro inv V data F plan initial price width v chart j y hy
  let strengthAt (i : Ax) := paidHistoryStrength «D» σ strength pulseStrength i ∘ inv
  have invoice := whole_invoice_inner_fraction «D» z choices raw sf d ds σ outer
    (fun s => (layer s).2) ψ sub C V F base inv L strengthAt ε
  have aff : Continuous v.point := continuous_const.add (continuous_const.smul continuous_id)
  have localInv : ContinuousAt inv (v.point y) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (chart hy.1))
  let fraction := fun t => donorFraction σ upperSiteLabel j.castSucc (inv (v.point t))
  have cont : ContinuousAt fraction y :=
    (donorFraction_smooth σ smooth upperSiteLabel j.castSucc).continuous.continuousAt.comp
      (localInv.comp aff.continuousAt)
  by_contra neq
  have outside : ({(1:ℝ)}ᶜ : Set ℝ) ∈ 𝓝 (fraction y) :=
    (isClosed_singleton : IsClosed ({1} : Set ℝ)).isOpen_compl.mem_nhds neq
  have nearFraction : {t | fraction t≠1} ∈ 𝓝 y := cont.tendsto outside
  obtain ⟨t,off,paid⟩ := (mem_closure_iff_nhds.mp hy.2) _ nearFraction
  obtain ⟨entry,name,part,amp⟩ := donor_has_invoice v.plan (v.main.amplitude v.receiverSize)
    (fun evt => v.main.carrier evt v.center v.scale) v.point j t paid
  have full := (invoice entry.1 (v.point t) amp).2 entry.2.1 part entry.2.2
  change donorFraction σ upperSiteLabel (v.plan.payName entry).castSucc (inv (v.point t)) = 1 at full
  exact off (by simpa only [name,fraction] using full)

end Invoice

section FrameIdentity

open Installation.NativeCircleJets Installation.NativeCircleStage
  Installation.DonorGramJets Reference GlobalEmbedding.Paper.SymmetricSquareNorms

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM₀) f

variable («D» : NativeInventory (𝓘(ℝ,CriticalEmbedding.E n)) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ)
  (θ : Fin 2 → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak mem₄

variable (radii : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
    ((realize (n := n)
      (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight)
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))
      (Reference.referenceGraph u height h₀) radii slopes rp up) j).F
    ((realize (n := n)
      (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight)
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))
      (Reference.referenceGraph u height h₀) radii slopes rp up) (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ i.castSucc

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] (normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) f) x)
  (same : recipeInitialColumns names (Reference.referenceGraph u height h₀) S
    (Installation.FiniteInstallationFamily.InitialColumns.weak
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))) =
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x))))
  (horizontal : ∀ x (j : (Fin ((2*n-1)-n))), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    ((graphRegisteredResidual (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hu hh hi door weak
      ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x))) x
      (basis x ((EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ) j))).val)
local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*Installation.FiniteInstallationFamily.Recipe.pulsePhase data₁ x)

include same horizontal in
/-- The four fields inserted by the shape recipe are the literal
funded old map, named phase, reciprocal strength and carried axis.
An arbitrary fixed isometric reindexing includes the critical target's
actual block ordering. The native domain and observations may already
have been restricted to a positive chart core. -/
theorem funded_payer_window_is_recipe {p : ℕ} {Ord : Type*}
    (targetIso : Target ≃ₗᵢ[ℝ] Eu p) (inv : Model → M)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Model
      (fun x => Nrm (inv x)))
    (H : SlowDebit.FourPartData Ord (OldLabel n) Rows (PublicMode n)
      (RetainedSite n («D».beforePulse+1)) Model)
    (start : Window (Register n) (Label H) (Fin «D».beforePulse) (Fin 2) n p p)
    (V K : Set Model) :
    let L := fun x => targetIso.toLinearIsometry.comp (splitAt (inv x))
    let physical := fun x => targetIso (Installation.FiniteInstallationFamily.State.F endState (inv x))
    let v := withNativeTangentLift (carriedTerminalWindow T H L id id
      (terminalHistoryPhase data₁ inv) (terminalHistoryStrength data₁ graphCols prior rp inv)
      physical {start with C:=strength})
    let w := workingShapeWindow v V K
    let F := recipeTerminalFrame names data₁ fraction inv w.point
      (fun y => targetIso.toLinearIsometry.comp (carried (inv (w.point y))))
      (fun x => targetIso (pulseVector x))
    recipeMaterialWindow w physical F (fun j => names.symm (.inl j)) = w := by
  intro L physical v w F
  apply funded_carried_payer_window w names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    fraction inv targetIso graph₀ S graphCols same endState endCarry pulseVector rfl
  · intro j
    change (data₁).phase j ∘ inv = terminalHistoryPhase data₁ inv j.castSucc
    simp only [terminalHistoryPhase, Fin.lastCases_castSucc]
  · intro j y
    change (data₁).amplitude j (inv (w.point y)) =
      terminalHistoryStrength data₁ graphCols prior rp inv j.castSucc (w.point y)
    simp only [terminalHistoryStrength, Fin.lastCases_castSucc, Function.comp_apply]
  · intro j y
    let x := inv (w.point y)
    have split := realizedTerminalSplit_registeredWeak data₁ f u height h₀ hu hh hi door weak
      mem₄ bound₄ unit₄ radii slopes rp up gap x
    exact congrArg (fun z : Target => targetIso z) (split.2 (some j)).symm

end FrameIdentity
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths