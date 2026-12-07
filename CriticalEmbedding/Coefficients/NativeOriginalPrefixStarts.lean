import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance

/-! Reference phases and masks buy the initial chart constants before the
ordinary width ratios. The responding graph enters these charts through
its own smooth embedding, quantitative metric discrepancy and actual
normal columns. The absolute cutoff may then depend on the graph. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B q y i => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit D raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable D raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse


variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin D.beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=H₁.family a x v w)

variable {b D raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe D raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight D height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth D hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


open Installation.NativeAccelerationJets Installation.PolarGap Installation.PulseStageMetricBudget
  Convergence Convergence.Smoothing
local notation "paid" => criticalHistoryColumns D h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
variable {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
  (K : ι → Set Model) (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆(atlas.chart i).target)
local notation "pull" a => ((atlas.chart a).symm : Model → M)
local notation "chartData" a => (innerData).inChart (atlas.chart a)
local notation "chartCols" a => (paid).inChart (atlas.chart a)

private theorem early_finite_chart_values {I L : Type*} [Fintype I] [Fintype L]
    (E : I → Set Model) (hE : ∀ i,IsCompact (E i)) (f : I → L → Model → ℝ)
    (hc : ∀ i j,ContinuousOn (f i j) (E i)) :
    ∃ b≥(1:ℝ),∀ i j x,x∈E i → f i j x≤b := by
  classical
  have bounded (p : I×L) : ∃ v : ℝ,∀ x∈E p.1,f p.1 p.2 x≤v := by
    obtain ⟨v,h⟩ := (hE p.1).bddAbove_image (hc p.1 p.2)
    exact ⟨v,fun x hx => h ⟨x,hx,rfl⟩⟩
  choose v hv using bounded
  let total := ∑ p : I×L,|v p|
  have pos : 0≤total := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+total,by linarith,?_⟩
  intro i j x hx
  have term : |v (i,j)|≤total := Finset.single_le_sum (f := fun p => |v p|)
    (fun p _ => abs_nonneg (v p)) (Finset.mem_univ _)
  linarith only [hv (i,j) x hx,le_abs_self (v (i,j)),term]

include compact inside in
/-- The material value and phase-derivative bound used in every
ordinary start. The later amplitudes of the individual stages and
the horizontal response do not enter the calculation. -/
theorem inner_recipe_initial_price
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε) :
    ∃ R≥(1:ℝ),∀ i j x,x∈K i →
      |(chartData i).amplitude j x|≤R ∧ ‖fderiv ℝ ((chartData i).phase j) x‖≤R := by
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have pullSmooth (i) := contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)
  have aa (i j) : ContDiffOn ℝ ∞ ((chartData i).amplitude j) (atlas.chart i).target :=
    ((physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc).comp_contMDiffOn (pullSmooth i)).contDiffOn
  have ph (i j) : ContDiffOn ℝ ∞ ((chartData i).phase j) (atlas.chart i).target :=
    ((φ j.castSucc).comp_contMDiffOn (pullSmooth i)).contDiffOn
  obtain ⟨v,hv,one⟩ := early_finite_chart_values K compact
    (fun i j x => |(chartData i).amplitude j x|) (fun i j => ((aa i j).continuousOn.abs).mono (inside i))
  obtain ⟨d,_,two⟩ := early_finite_chart_values K compact
    (fun i j x => ‖fderiv ℝ ((chartData i).phase j) x‖)
    (fun i j => (((ph i j).fderiv_of_isOpen (atlas.chart i).open_target (by simp)).continuousOn.norm).mono (inside i))
  exact ⟨max v d,hv.trans (le_max_left _ _),fun i j x hx =>
    ⟨(one i j x hx).trans (le_max_left _ _),(two i j x hx).trans (le_max_right _ _)⟩⟩

include place hh in
/-- The reserve metric comparison follows at each tangent vector from
the actual physical graph in the response. -/
theorem original_graph_reserve_le_metric (x : M) (v : TangentSpace IM x) :
    g₀.inner x v v ≤ g.inner x v v := by
  let P := referenceGraph u height s
  have sm := contMDiff_referenceGraph place.smooth hh s
  have whole := place.tensor x v v
  change g.inner x v v-inducedMetric (I := IM) ((criticalGraphCoordinates n h₇).toLinearIsometry ∘ P) x v v=
    g₀.inner x v v-inducedMetric (I := IM) u x v v at whole
  rw [inducedMetric_linear_isometry _ (sm.mdifferentiableAt (by simp))] at whole
  change g.inner x v v-inducedMetric (I := IM) (referenceGraph u height s) x v v=_ at whole
  rw [inducedMetric_referenceGraph (place.smooth.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))] at whole
  have nonneg : 0≤inducedMetric (I := IM) height x v v := real_inner_self_nonneg
  linarith only [whole,mul_nonneg (sq_nonneg s) nonneg]

/-- One actual start in the original critical target, for all the
smaller radii of the same map. -/
def OriginalPrefixStartAt (J : ℕ) (a : ι) (O : Set Model) (r : Scale) (upper lower R error : ℝ) : Prop :=
  OrdinaryStart J (chartData a) (chartCols a)
    (fun j x => (innerData).weight j ((pull a) x) • (paid).weak j ((pull a) x))
    (physical ∘ (pull a)) O r (A/(r:ℝ)) upper lower R error

-- Initial metric prices depend on the atlas, the fixed phases and its first value bound.
include compact inside hh in
/-- Purchase two ellipticity constants before the ratios, amplitude,
or horizontal approximation. The supplied reference and the solved
phase remain fixed when the ordinary and pulse ratios are selected. -/
theorem original_prefix_start_prices (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε) :
    ∃ R≥(1:ℝ),∃ upper>0,∃ lower>0,
      ∀ (ratios : Fin D.beforePulse → ℝ) (rp rt A price η : ℝ) (u : M → Amb),
      let H := Hdebit ε ratios rp rt strength
      ∀ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family A) A price η u,
      ∀ (κ error : ℝ),0<A → 0≤η → 0<error → κ+η≤1/2 → (∀ x v,|H.family A x v v|≤κ*g.inner x v v) →
        ∃ cutoff>0,cutoff≤1 ∧ ∀ r : Scale,(r:ℝ)≤cutoff → ∀ i (O : Set Model),IsOpen O → O⊆K i →
          OriginalPrefixStartAt (place := pl) atlas J i O r upper lower (max upper R+1) error := by
  obtain ⟨R,hR,phaseVal⟩ := inner_recipe_initial_price (weight := weight) atlas K compact inside regular ranged hs solved
  obtain ⟨upper,hU,lower,hL,buy⟩ := exists_initial_ordinary_starts (m := D.beforePulse) (k := 4) J g
    atlas.chart atlas.smoothChart K (fun i => (atlas.chart i).target) compact (fun i => (atlas.chart i).open_target)
    inside (fun _ => Subset.rfl) R hR
  refine ⟨R,hR,upper,hU,lower,hL,?_⟩
  intro ratios rp rt A price η u H pl κ error apos etaNN positive small value
  let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let bank := criticalHistoryColumns D h₇
    (actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member₄)
  have axes := actualHeightColumns_vertical_contMDiff (inventory_target_size D h₇) innerData f u physicalHeight s
    pl.smooth (inventoryHeight_smooth D hh) pl.immersive pl.door weak member₄
  have weighted (j : Fin 4) : ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => (innerData).weight j x • bank.weak j x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn (inventory_target_size D h₇)
      innerData f u physicalHeight s refSmooth refImm pl.smooth pl.immersive pl.door weak member₄
      univ j (fields.2.2.2.2.2 j).contMDiffOn)
  have bankOK : bank.Valid (n := n) innerData F :=
    (critical_history_valid D h₇ innerData _ u height s).mpr
      (actualGraphColumns_valid innerData f u physicalHeight s pl.smooth (inventoryHeight_smooth D hh)
        pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
  have rem (x : M) (v : TangentSpace IM x) (nz : v≠0) :
      0<originalResidual g F x v v-H.family A x v v ∧ originalResidual g F x v v-H.family A x v v<η*g.inner x v v := by
    have p := pl.error x v nz
    exact ⟨p.1,p.2.trans_le (mul_le_mul_of_nonneg_left (original_graph_reserve_le_metric (hh := hh) pl x v) etaNN)⟩
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have applyChart (i : ι) := contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)
  exact buy g (H.family A) κ η A error apos positive small (fun _ _ => le_rfl) value F innerData bank
    pl.graph_smooth pl.graph_immersive rem bankOK axes.1 axes.2
    (fun i j => ((weighted j).comp_contMDiffOn (applyChart i)).contDiffOn)
    (fun i j => ((physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc).comp_contMDiffOn
      (applyChart i)).contDiffOn)
    (fun i j => ((φ j.castSucc).comp_contMDiffOn (applyChart i)).contDiffOn)
    (fun i j x hx => (phaseVal i j x hx).1) (fun i j x hx => (phaseVal i j x hx).2)

#print axioms original_prefix_start_prices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
