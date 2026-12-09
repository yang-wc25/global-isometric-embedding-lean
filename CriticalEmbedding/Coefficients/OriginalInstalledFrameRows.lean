import CriticalEmbedding.Coefficients.OriginalPulsePacketElection

/-! # The actual old-frame shape model in original tensor coordinates

The measured target is obtained from the post-pulse normal transport
of the vertical polar on the initial graph. Its saved old phase is
evaluated in the slow chart and its gain in the terminal scale chart.
Both the old shape and the packet reader are the installation operators.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Stress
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

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalInstalledFrameRowsCompactAngle : CompactSpace Real.Angle := by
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

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x

section OldRows

variable {N q : ℕ}

/-- Extract the actual coordinate of the transported orthonormal
reader before any terminal approximation errors are added. -/
theorem oldFrame_reader_coordinate (F : OldFrame n N q) (strength : ℝ) (y : Model)
    (v : CriticalEmbedding.E N) (i : Fin q) :
    (F.reader strength y v) i = F.gain strength i y *
      inner ℝ (F.frame y ((EuclideanSpace.basisFun (Fin q) ℝ) i)) v := by
  classical
  let B := EuclideanSpace.basisFun (Fin q) ℝ
  rw [← EuclideanSpace.basisFun_inner _ _ (F.reader strength y v) i]
  rw [OldFrame.reader,ContinuousLinearMap.sum_apply,inner_sum,Finset.sum_eq_single i]
  · change inner ℝ (B i) (inner ℝ (F.frame y (B i)) v • (F.gain strength i y • B i)) = _
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,B.norm_eq_one,one_pow]
    ring
  · intro j _ hj
    change inner ℝ (B i) (inner ℝ (F.frame y (B j)) v • (F.gain strength j y • B j)) = 0
    rw [real_inner_smul_right,real_inner_smul_right,B.orthonormal.inner_eq_zero hj.symm]
    ring
  · simp

/-- The actual two-input old model, expressed in the registered target
coordinate. The pulse is read at its current position while the two
phase differentials are evaluated at the slow point. -/
theorem oldFrame_model_coordinate (F : OldFrame n N q) (strength : ℝ) (point : Model → Model)
    (y v w : Model) (i : Fin q) :
    (F.model strength point y v w) i =
      (F.gain strength i y * F.modelWeight strength i y) *
      (fderiv ℝ (F.phase i) (point y) v * fderiv ℝ (F.phase i) (point y) w) := by
  classical
  let B := EuclideanSpace.basisFun (Fin q) ℝ
  let ξ (j : Fin q) := fderiv ℝ (F.phase j) (point y)
  rw [← EuclideanSpace.basisFun_inner _ _ (F.model strength point y v w) i]
  simp only [OldFrame.model,ContinuousLinearMap.sum_apply,inner_sum]
  rw [Finset.sum_eq_single i]
  · change inner ℝ (B i) (ξ i v • (ξ i w • ((F.gain strength i y * F.modelWeight strength i y) • B i))) = _
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,B.norm_eq_one,one_pow,mul_one]
    ring
  · intro j _ hj
    change inner ℝ (B i) (ξ j v • (ξ j w • ((F.gain strength j y * F.modelWeight strength j y) • B j))) = 0
    simp only [real_inner_smul_right,B.orthonormal.inner_eq_zero hj.symm,mul_zero]
  · simp

/-- Contract an array of physically observed chart products with the
coefficients of an arbitrary original symmetric tensor. The apparent
double sum uses the same diagonal and off-diagonal convention as
`originalStressSynthesis`. -/
def installedFrameContraction {c x : M} (b : Basis (Fin n) ℝ Model) (hx : x∈(extChartAt IM c).source)
    (A : Model → Model → CriticalEmbedding.E q) : Old x →ₗ[ℝ] (Fin q → ℝ) :=
  let P (j k : Fin n) : (Fin ((n+1).choose 2) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (stressCoordinateIndex n (Sym2.mk j k))
  LinearMap.pi fun i => (∑ j, ∑ k, (P j k).smulRight ((A (b j) (b k)) i)).comp
    (originalStressCoordinates b hx).toLinearMap

theorem installedFrameContraction_eq {c x : M} (b : Basis (Fin n) ℝ Model) (hx : x∈(extChartAt IM c).source)
    (A : Model → Model → CriticalEmbedding.E q) (L : Old x →ₗ[ℝ] (Fin q → ℝ))
    (read : ∀ j k i, (A (b j) (b k)) i = L (stressProductProbe x
      (materialChartBasis b hx j) (materialChartBasis b hx k)) i) :
    installedFrameContraction b hx A = L := by
  classical
  ext Q i
  obtain ⟨a,rfl⟩ := (originalStressCoordinates b hx).symm.surjective Q
  change (∑ j, ∑ k, (LinearMap.proj (stressCoordinateIndex n (Sym2.mk j k)) :
    (Fin ((n+1).choose 2) → ℝ) →ₗ[ℝ] ℝ).smulRight ((A (b j) (b k)) i))
      (originalStressCoordinates b hx ((originalStressCoordinates b hx).symm a)) =
    L ((originalStressCoordinates b hx).symm a) i
  rw [LinearEquiv.apply_symm_apply,originalStressCoordinates_synthesis,originalStressSynthesis_apply]
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read,materialStressEntries] <;> rfl

end OldRows

section Graph

variable (strength : ℝ) (weight : Fin 4 → M → ℝ)
local notation "data₀" => originalPulseRecipe «D» raw z m ρ θ ds ε strength weight

variable (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)
  (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)

local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₀ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₀ f u height h₀ hu hh hi door weak hw hw₁ hunit
local notation "graphSteps" => realize (n := n) data₀ graphCols graph₀ radii slopes rp up

variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
  let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)

local notation "graphPulse" => incomingPulseMark data₀ graphCols graph₀ (graphSteps «D».beforePulse)
  graphValid (realize_carries data₀ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "endState" => graphSteps («D».beforePulse+1)
local notation "endCarry" => realize_carries data₀ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "graphWeak" x:max => originalGraphWeakColumn (f := f) «D» u height h₀ hu hh hi door x
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

/-- The graph's vertical partial isometry takes values in the initial
normal of exactly this graph, as is needed to transport it through the
recursive installation. -/
def paidGraphVertical (x : M) :
    CriticalEmbedding.E («D».beforePulse+1) →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x :=
  let T := actualGraphSlope u height h₀ hi x
  let J := horizontalPolarReader f u door x
  let S := normalSpace (I := IM) graph₀ x
  let A := graphVerticalReader T
  let h : ∀ z, A z ∈ S := by
    intro z
    have hmem := graphSplitReader_mem T J (WithLp.toLp 2 (z,(0 : Nrm x)))
    rw [graphSplitReader_parts,map_zero,add_zero] at hmem
    have space : S = (Reference.graphTangentPlane T)ᗮ :=
      actualGraphNormal_eq (n := n) (d := 2*n-1) (m := «D».beforePulse) u height h₀ hu hh hi x
    exact (congrArg (fun U : Submodule ℝ Target => A z ∈ U) space).mpr hmem
  (A.toLinearMap.codRestrict S h).isometryOfInner (fun v w => A.inner_map_map v w)

/-- Generate the complete paid portion of the physical old frame on a
native terminal chart, including the pulse gain and both old stages'
physical phases. -/
def installedPaidFrame (inv : Model → M) (point : Model → Model) :
    OldFrame n ((2*n-1)+(«D».beforePulse+1)) («D».beforePulse+1) where
  frame y := LinearIsometry.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    ((endCarry).normalIsometry (inv (point y)))
    (paidGraphVertical (f := f) «D» u height h₀ hu hh hi door (inv (point y)))
  kind i := if i = Fin.last «D».beforePulse then .pulse else .ordinary
  cutoff i y := if i = Fin.last «D».beforePulse then 0 else donorFraction ds target₀ i (inv (point y))
  pulseAmplitude _ y := (data₀).pulseAmplitude (inv (point y))
  pulseAcceleration _ y := pulseK data₀ graphCols (graphSteps «D».beforePulse)
    (inv (point y),(rp:ℝ)⁻¹ * (data₀).pulsePhase (inv (point y)))
  phase i := (Fin.lastCases (data₀).pulsePhase (data₀).phase i) ∘ inv

local notation "frame₀" inv:max point:max => installedPaidFrame «D» raw z m ρ θ ds ε strength weight u height h₀ hu hh hi
  door weak hw hw₁ hunit radii slopes rp up gap inv point

private theorem paidFrame_phase (inv : Model → M) (point : Model → Model) (i : Fin («D».beforePulse+1)) :
    (frame₀ inv point).phase i =
      (fun x => solvedScalarFamily layout₀ ds base₀ ε x i) ∘ inv := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [installedPaidFrame,originalPulseRecipe]

private theorem paidFrame_axis (inv : Model → M) (point : Model → Model) (i : Fin («D».beforePulse+1)) (y : Model) :
    (frame₀ inv point).frame y ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i) =
      (endState).read (Fin.lastCases (graphCols).spare (graphCols).measured i) (inv (point y)) := by
  let x := inv (point y)
  change (endState).G x (graphVerticalReader (actualGraphSlope u height h₀ hi x)
    ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i)) = (endState).G x _
  rw [graphVerticalReader_basis]
  apply congrArg ((endState).G x)
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [actualGraphColumns,x]

private theorem paidFrame_gain (inv : Model → M) (point : Model → Model) (i : Fin («D».beforePulse+1)) (y : Model) :
    (frame₀ inv point).gain strength i y = paidSlotGain «D» ds strength i (inv (point y)) := by
  by_cases h : i = Fin.last «D».beforePulse <;>
    simp [OldFrame.gain,installedPaidFrame,paidSlotGain,h,physicalLeftMultiplier]

/-- The ordinary gain is strictly positive because the elected selector
takes values in [0,1] everywhere. Only the spare receives the incoming
physical pulse norm. -/
private theorem paidFrame_gain_weight (inv : Model → M) (point : Model → Model)
    (hs : 1 ≤ strength) (range : ∀ site, Set.range (ds site) ⊆ Icc 0 1)
    (i : Fin («D».beforePulse+1)) (y : Model) :
    let F := frame₀ inv point
    F.gain strength i y * F.modelWeight strength i y =
      pulseDiagonal (Fin.last «D».beforePulse) (graphPulse (inv (point y))).val i := by
  intro F
  by_cases h : i = Fin.last «D».beforePulse
  · subst i
    simp [F,installedPaidFrame,OldFrame.gain,OldFrame.modelWeight,pulseDiagonal,incomingPulseMark,
      originalPulseRecipe]
  · have hpos := physicalLeftMultiplier_pos ds range target₀ (by linarith : 0<strength) i (inv (point y))
    have hg : F.gain strength i y = physicalLeftMultiplier ds target₀ strength i (inv (point y)) := by
      rw [paidFrame_gain,paidSlotGain,if_neg h]
    have tag : F.kind i=.ordinary := by simp [F,installedPaidFrame,h]
    simp only [OldFrame.modelWeight,tag,hg,mul_inv_cancel₀ hpos.ne',pulseDiagonal,if_neg h]

theorem paid_phase_read (c : M) (r : Model) (hr : r∈(extChartAt IM c).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) (v : Model) :
    let e := extChartAt IM c
    let hx := e.map_target hr
    fderiv ℝ (φ ∘ e.symm) r v = mvfderiv IM φ (e.symm r) ((chart_tangent_equiv hx).choose.symm v) := by
  exact material_chart_read c hr φ hφ v

set_option maxRecDepth 4096 in
/-- An equality of the actual TB07 old-frame model plus its reader on
the terminal acceleration with the original coupled row. The ambient
frame, its physical coefficients and its phase differentials are
calculated from the same initial graph and the same applied history. -/
theorem installedPaidFrame_model_reader (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1 ≤ strength) (range : ∀ site, Set.range (ds site) ⊆ Icc 0 1)
    (unit : ∀ site, ∀ x ∈ tsupport (d site), physicalDonorWeight ds target₀ strength (target₀ site) x = 1)
    (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
    (a : NormalCoefficientParameters n) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (i : Fin («D».beforePulse+1)) :
    let inv := (extChartAt IM c).symm
    let point (b : Model) := center+(s:ℝ) • b
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let pulse := graphPulse
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse x)
    let G := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let T := selectedPacketTable «D» raw z seed inv (pulse ∘ inv) a
    let H := materialChartDebit (originalHistoryDebit «D» raw z m ρ sf θ d ds ε δ C code strength weight
      graphCols graph₀ ordinaryRatio pulseRatio terminalRatio) inv
    let place (b : Model) : Nrm (inv b) →ₗᵢ[ℝ] Target :=
      LinearIsometry.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
        ((endCarry).normalIsometry (inv b)) (graphWeak (inv b))
    let axis (j : Fin («D».beforePulse+1)) (b : Model) :=
      (endState).read (Fin.lastCases (graphCols).spare (graphCols).measured j) (inv b)
    let F := frame₀ inv point
    let acc := installedAcceleration T H place axis center s y v w
    (F.model strength point y v w + F.reader strength y acc) i = G i (tangent v) (tangent w) := by
  intro inv point r x hx tangent pulse mark G T H place axis F acc
  let φ := fun (b : M) => solvedScalarFamily layout₀ ds base₀ ε b i
  have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ :=
    (ContinuousLinearMap.proj i : (Fin («D».beforePulse+1) → ℝ) →L[ℝ] ℝ).contMDiff.comp hsolved
  have chart (z : Model) : fderiv ℝ (F.phase i) r z = mvfderiv IM φ x (tangent z) := by
    rw [paidFrame_phase]
    exact paid_phase_read c r hy φ smooth z
  have old : (F.model strength point y v w) i =
      pulseDiagonal (Fin.last «D».beforePulse) (pulse x).val i *
        originalSquare (I := IM) x (mvfderiv IM φ x) (stressProductProbe x (tangent v) (tangent w)) := by
    rw [oldFrame_model_coordinate,paidFrame_gain_weight,originalSquare_product]
    · change _ * (fderiv ℝ (F.phase i) r v * fderiv ℝ (F.phase i) r w) = _
      rw [chart,chart]
    · exact hs
    · exact range
  have fresh : (F.reader strength y acc) i =
      paidSlotGain «D» ds strength i x * inner ℝ (axis i r) acc := by
    rw [oldFrame_reader_coordinate,paidFrame_gain,paidFrame_axis]
  have h := graphPulse_measuredGamma («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀) (hu := hu) (hh := hh)
    (hi := hi) (door := door) (weak := weak) (hw := hw) (hw₁ := hw₁) (hunit := hunit)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    hf unit ordinaryRatio pulseRatio terminalRatio a c center s y v w hy i
  change (F.model strength point y v w) i + (F.reader strength y acc) i = _
  rw [old,fresh]
  let p := (data₀).pulseAmplitude x *
    ‖pulseK data₀ graphCols (graphSteps «D».beforePulse) (x,(rp:ℝ)⁻¹*(data₀).pulsePhase x)‖
  change pulseDiagonal (Fin.last «D».beforePulse) p i *
      originalSquare (I := IM) x (mvfderiv IM φ x) (stressProductProbe x (tangent v) (tangent w)) +
      paidSlotGain «D» ds strength i x * inner ℝ (axis i r) acc = G i (tangent v) (tangent w) at h
  have hp : p = (pulse x).val := one_mul _
  rw [hp] at h
  exact h

/-- Equality of linear operators on the original tensor fiber, for
the complete physically read chart tensor. In particular its kernel
is the same original stress subspace used by the pencil election. -/
theorem installedPaidFrame_original_stress (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1 ≤ strength) (range : ∀ site, Set.range (ds site) ⊆ Icc 0 1)
    (unit : ∀ site, ∀ x ∈ tsupport (d site), physicalDonorWeight ds target₀ strength (target₀ site) x = 1)
    (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
    (b : Basis (Fin n) ℝ Model) (a : NormalCoefficientParameters n) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point (b : Model) := center+(s:ℝ) • b
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let pulse := graphPulse
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse x)
    let T := selectedPacketTable «D» raw z seed inv (pulse ∘ inv) a
    let H := materialChartDebit (originalHistoryDebit «D» raw z m ρ sf θ d ds ε δ C code strength weight
      graphCols graph₀ ordinaryRatio pulseRatio terminalRatio) inv
    let place (b : Model) : Nrm (inv b) →ₗᵢ[ℝ] Target :=
      LinearIsometry.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
        ((endCarry).normalIsometry (inv b)) (graphWeak (inv b))
    let axis (j : Fin («D».beforePulse+1)) (b : Model) :=
      (endState).read (Fin.lastCases (graphCols).spare (graphCols).measured j) (inv b)
    let F := frame₀ inv point
    let measured (v w : Model) := F.model strength point y v w +
      F.reader strength y (installedAcceleration T H place axis center s y v w)
    installedFrameContraction b hx measured = nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark := by
  intro inv point r x hx pulse mark T H place axis F measured
  apply installedFrameContraction_eq
  intro j k i
  have row := installedPaidFrame_model_reader («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀) (hu := hu) (hh := hh)
    (hi := hi) (door := door) (weak := weak) (hw := hw) (hw₁ := hw₁) (hunit := hunit)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    hf hsolved hs range unit ordinaryRatio pulseRatio terminalRatio a c center s y (b j) (b k) hy i
  exact row.trans (native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark
    (materialChartBasis b hx j) (materialChartBasis b hx k) i).symm

end Graph

open RewrittenPrefix

variable (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

/-- The solving radius comes from the same quantitative paid window.
It can be required before choosing the coupling that will be used in
the actual old-frame calculation. -/
theorem paidWindow_smooth_solve (win : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g
    (materialPulseLower 4) (materialPulseUpper 4) δ C code) :
    ∃ a>0, ∀ t : ℝ, |t|≤a →
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ t) ∧
      ∀ x, couplingOperator ((layout₀).operator ds) (t,x) (solvedScalarFamily layout₀ ds base₀ t x) = base₀ x := by
  obtain ⟨_,_,paid⟩ := win
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,hsolve,_⟩ := paid
  exact ⟨a,ha,fun t ht => ⟨(hsolve t ht).1,(hsolve t ht).2.1⟩⟩

/-- Selecting the coupling once inside the paid solving and geometry
windows supplies the smoothness of all the actual old phases. The
Fourier deformation ball and the late integer remain the same. -/
theorem elect_smooth_pulse_geometry (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (win : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g
      (materialPulseLower 4) (materialPulseUpper 4) δ C code)
    (geometry : ∀ upper : ℝ, 0 < upper → ∃ t ∈ Ioo 0 upper,
      ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds t δ C code b g weight rad)
    (upper : ℝ) (hu : 0 < upper) :
    ∃ t ∈ Ioo 0 upper, ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds t δ C code b g weight rad ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ t) ∧
      ∀ x, couplingOperator ((layout₀).operator ds) (t,x) (solvedScalarFamily layout₀ ds base₀ t x) = base₀ x := by
  obtain ⟨a,ha,solve⟩ := paidWindow_smooth_solve «D» raw z m ρ sf θ d ds δ C code b g win
  obtain ⟨t,ht,paid⟩ := geometry (min upper a) (lt_min hu ha)
  have small : |t| ≤ a := by
    rw [abs_of_pos ht.1]
    exact ht.2.le.trans (min_le_right _ _)
  exact ⟨t,⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,paid,solve t small⟩

/-- The chosen integer, code, cutoff program and prescribed metric
can be used directly in the TB07 old-frame identity at the coupling
selected above. Only the graph and physical widths are supplied later. -/
theorem electedFrame_receipt (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw v ρ sf θ sw K O d ds η)
    (win : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g
      (materialPulseLower 4) (materialPulseUpper 4) δ C code)
    (geometry : ∀ upper : ℝ, 0 < upper → ∃ t ∈ Ioo 0 upper,
      ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds t δ C code b g weight rad)
    (upper : ℝ) (hu : 0 < upper) :
    ∃ t ∈ Ioo 0 upper, ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds t δ C code b g weight rad ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ t) ∧
      (∀ x, couplingOperator ((layout₀).operator ds) (t,x) (solvedScalarFamily layout₀ ds base₀ t x) = base₀ x) ∧
      (∀ site, Set.range (ds site) ⊆ Icc 0 1) ∧
      ∀ strength : ℝ, 1 ≤ strength →
        ∀ site, ∀ x∈tsupport (d site), physicalDonorWeight ds target₀ strength (target₀ site) x = 1 := by
  obtain ⟨t,ht,pay,smooth,solves⟩ := elect_smooth_pulse_geometry «D» raw z seed m ρ sf θ d ds δ C code b g
    weight rad win geometry upper hu
  obtain ⟨κ,hκ,geo,geom,weightAt,term⟩ := pay
  exact ⟨t,ht,⟨κ,hκ,geo,geom,weightAt,term⟩,smooth,solves,sites.layout.selector_range,weightAt⟩

#print axioms installedPaidFrame_original_stress
#print axioms installedPaidFrame_model_reader
#print axioms elect_smooth_pulse_geometry
#print axioms electedFrame_receipt

end CriticalEmbedding.Coefficients.NativeStress
