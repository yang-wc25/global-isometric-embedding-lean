import CriticalEmbedding.Coefficients.EnergyChartCovers

/-! Smooth charts of the actual nonpolar marked incidence on independent
energy spheres. The equations are regular even at low coefficient ranks.
The exceptional images are counted in tangent coordinates of the incidence. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 50000
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows Incidence.FundedGraph AngularPolynomial ClosedIncidence
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

private theorem smooth_parameter_insertion {E P K Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (A : P →L[ℝ] Q) :
    ContDiff ℝ ∞ (fun q : (E × P) × K => ((q.1.1,A q.1.2),q.2)) := by
  have ef : ContDiff ℝ ∞ (fun q : (E × P) × K => q.1) := contDiff_fst
  have e : ContDiff ℝ ∞ (fun q : (E × P) × K => q.1.1) := contDiff_fst.comp ef
  have p : ContDiff ℝ ∞ (fun q : (E × P) × K => q.1.2) := contDiff_snd.comp ef
  have a : ContDiff ℝ ∞ (fun q : (E × P) × K => A q.1.2) := A.contDiff.comp p
  exact (e.prodMk a).prodMk contDiff_snd

private theorem onto_product_of_first {E P K Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : (E × P) × K → Y) (p : P) (k : K)
    (sm : DifferentiableAt ℝ S ((0,p),k))
    (vertical : Surjective (fderiv ℝ (fun v : E => S ((v,p),k)) 0)) :
    Surjective (fderiv ℝ S ((0,p),k)) := by
  let L := (ContinuousLinearMap.inl ℝ (E × P) K).comp (ContinuousLinearMap.inl ℝ E P)
  have df : HasFDerivAt (fun v : E => (v,p)) (ContinuousLinearMap.inl ℝ E P) 0 :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : E) p
  have dl : HasFDerivAt (fun u : E × P => (u,k)) (ContinuousLinearMap.inl ℝ (E × P) K) (0,p) :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) ((0,p) : E × P) k
  have di : HasFDerivAt (fun v : E => ((v,p),k)) L 0 := dl.comp 0 df
  have cmp : fderiv ℝ (fun v : E => S ((v,p),k)) 0 = (fderiv ℝ S ((0,p),k)).comp L :=
    (sm.hasFDerivAt.comp (0 : E) di).fderiv
  intro y
  obtain ⟨v,hv⟩ := vertical y
  exact ⟨L v,(DFunLike.congr_fun cmp v).symm.trans hv⟩

private theorem nonpolar_kernel_dimension {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ} (hn : 100 ≤ n)
    (L : (X × ProjectorModel n (n-1)) →L[ℝ] (Fin (2*n-1) → ℝ)) (onto : Surjective L) :
    Module.finrank ℝ L.toLinearMap.ker + (n+1-n/20) = Module.finrank ℝ X := by
  have dim := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_fin_fun,
    Module.finrank_prod, projector_model_dimension] at dim
  omega

private theorem incidence_coordinates_of_vertical
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (hn : 100≤n) (p : P) (k : ProjectorModel n (n-1))
    (S : (E×P)×ProjectorModel n (n-1) → (Fin (2*n-1) → ℝ))
    (O I : Set ((E×P)×ProjectorModel n (n-1))) (op : IsOpen O)
    (center : ((0,p),k)∈O) (inc : ((0,p),k)∈I) (sm : ContDiffOn ℝ ∞ S O)
    (rootEq : ∀ q∈O,S q=0 ↔ q∈I)
    (vertical : Surjective (fderiv ℝ (fun v : E => S ((v,p),k)) 0)) :
    let q₀ : (E×P)×ProjectorModel n (n-1) := ((0,p),k)
    ∃ H : ResidualCoordinates S q₀ O,
      IsOpen O ∧ Surjective (fderiv ℝ (fun v : E => S ((v,p),k)) 0) ∧
      Module.finrank ℝ (fderiv ℝ S q₀).toLinearMap.ker+(n+1-n/20)=Module.finrank ℝ (E×P) ∧
      (∀ q∈H.chart.source,q∈I ↔ (H.chart q).2=0) ∧
      (∀ t,(t,0)∈H.chart.target → H.chart.symm (t,0)∈I) := by
  intro q₀
  have onto : Surjective (fderiv ℝ S q₀) :=
    onto_product_of_first S p k ((sm.contDiffAt (op.mem_nhds center)).differentiableAt (by simp)) vertical
  obtain ⟨H⟩ := residualCoordinates S q₀ O op center sm ((rootEq _ center).mpr inc) onto
  have inChart : ∀ q∈H.chart.source,q∈I ↔ (H.chart q).2=0 := by
    intro q hq
    rw [H.normal_coordinate]
    exact (rootEq q (H.source_le hq)).symm
  refine ⟨H,op,vertical,nonpolar_kernel_dimension (X := E×P) hn (fderiv ℝ S q₀) onto,inChart,?_⟩
  intro t ht
  apply (inChart _ (H.chart.map_target ht)).mpr
  rw [H.chart.right_inv ht]

private theorem assemble_incidence_chart
    {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (hn : 100≤n) (p : P) (k : ProjectorModel n (n-1))
    (S : F → (E×P)×ProjectorModel n (n-1) → (Fin (2*n-1) → ℝ))
    (I : Set ((E×P)×ProjectorModel n (n-1))) (inc : ((0,p),k)∈I)
    (data : ∃ fr O, IsOpen O ∧ ((0,p),k)∈O ∧ ContDiffOn ℝ ∞ (S fr) O ∧
      (∀ q∈O,S fr q=0 ↔ q∈I) ∧
      Surjective (fderiv ℝ (fun v : E => S fr ((v,p),k)) 0)) :
    let q₀ : (E×P)×ProjectorModel n (n-1) := ((0,p),k)
    ∃ fr O, ∃ H : ResidualCoordinates (S fr) q₀ O,
      IsOpen O ∧ Surjective (fderiv ℝ (fun v : E => S fr ((v,p),k)) 0) ∧
      Module.finrank ℝ (fderiv ℝ (S fr) q₀).toLinearMap.ker+(n+1-n/20)=Module.finrank ℝ (E×P) ∧
      (∀ q∈H.chart.source,q∈I ↔ (H.chart q).2=0) ∧
      (∀ t,(t,0)∈H.chart.target → H.chart.symm (t,0)∈I) := by
  obtain ⟨fr,O,op,hq,sm,he,hv⟩ := data
  exact ⟨fr,O,incidence_coordinates_of_vertical (E := E) (P := P)
    hn p k (S fr) O I op hq inc sm he hv⟩

private theorem nonpolar_projection_cover {X L Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph X (L × Y)) (sm : ContDiffOn ℝ ∞ e e.source)
    (atZero : ∃ q, q∈e.source ∧ e q = ((0 : L),(0 : Y))) (I B : Set X)
    (eq : ∀ q∈e.source,q∈I ↔ (e q).2=0)
    (inc : ∀ t,(t,0)∈e.target → e.symm (t,0)∈I)
    (fee cod dim : ℕ) (hdim : Module.finrank ℝ L + cod = dim)
    (cover : smoothImagesIn (I ∩ B) I (fun d => d+fee+cod≤dim)) :
    let V : Set L := {t | (t,0)∈e.target}
    IsOpen V ∧ 0∈V ∧ smoothImagesIn {t : L | t∈V ∧ e.symm (t,0)∈B} V
      (fun d => d+fee≤Module.finrank ℝ L) := by
  intro V
  obtain ⟨q₀,hq₀,hzero⟩ := atZero
  have center : ((0 : L),(0 : Y))∈e.target := hzero ▸ e.map_source hq₀
  let project (q : X) : L := (e q).1
  have sp : ContDiffOn ℝ ∞ project e.source :=
    contDiff_fst.contDiffOn.comp sm (mapsTo_univ _ _)
  have covered := cover.local_image e.open_source project sp
  refine ⟨e.open_target.preimage (continuous_id.prodMk continuous_const),center,covered.mono ?_ ?_ ?_⟩
  · rintro t ⟨hV,hbad⟩
    refine ⟨e.symm (t,0),⟨⟨inc t hV,hbad⟩,e.map_target hV⟩,?_⟩
    exact congrArg Prod.fst (e.right_inv hV)
  · rintro _ ⟨q,⟨hinc,hq⟩,rfl⟩
    change ((e q).1,0)∈e.target
    rw [← (eq q hq).mp hinc,Prod.mk.eta]
    exact e.map_source hq
  · intro d hd
    exact Nat.le_of_add_le_add_right (hd.trans hdim.ge)

private theorem carry_incidence_cover {X Y F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (S : F → X → Y) (q₀ : X) (I B : Set X) (vertical : F → Prop) (fee cod dim : ℕ)
    (charts : ∃ (fr : F) (O : Set X) (H : ResidualCoordinates (S fr) q₀ O),
      IsOpen O ∧ vertical fr ∧
      Module.finrank ℝ (fderiv ℝ (S fr) q₀).toLinearMap.ker+cod=dim ∧
      (∀ q∈H.chart.source,q∈I ↔ (H.chart q).2=0) ∧
      (∀ t,(t,0)∈H.chart.target → H.chart.symm (t,0)∈I))
    (cover : smoothImagesIn (I ∩ B) I (fun d => d+fee+cod≤dim)) :
    ∃ (fr : F) (O : Set X) (H : ResidualCoordinates (S fr) q₀ O),
      let L := (fderiv ℝ (S fr) q₀).toLinearMap.ker
      let V : Set L := {t | (t,0)∈H.chart.target}
      IsOpen V ∧ 0∈V ∧ Module.finrank ℝ L+cod=dim ∧
      (∀ q∈H.chart.source,q∈I ↔ (H.chart q).2=0) ∧
      smoothImagesIn {t : L | t∈V ∧ H.chart.symm (t,0)∈B} V
        (fun d => d+fee≤Module.finrank ℝ L) := by
  obtain ⟨fr,O,H,_,_,dimEq,eq,inc⟩ := charts
  obtain ⟨op,zero,images⟩ := nonpolar_projection_cover H.chart H.to_smooth
    ⟨q₀,H.center,H.at_center⟩ I B eq inc fee cod dim dimEq cover
  exact ⟨fr,O,H,op,zero,dimEq,eq,images⟩

/-- Nonpolar four-column heights give arbitrary first readings with all
radii fixed. The specified polynomial offset stays fixed as well. -/
theorem energyProduct_nonpolar_read_onto {n w : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : OldLine n → ℝ) (hR : ∀ i,0<R i) (a : EnergySphereProduct (V := EnergyColumnSpace V) R)
    (row : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V) (hl : l≠0)
    (r : OldLine n → FourEnergy) (hr : ∀ i,r i≠0) (off : Fin w → ℝ)
    (j : OldLine n) (k : ℕ) (hk : k≤Fintype.card (OldLine n)-1) (κ : ℝ) (hκ : 0<κ)
    (floor : ∀ s : Finset (OldLine n),s.card=k → ∀ v,κ*‖v‖^2≤∑ i∈s,(row i v)^2)
    (np : ∀ i,i≠j → a.val i-physicalAxis l (r i) (a.val i)≠0) :
    Surjective (fderiv ℝ (fun t => columnFirstRead row l r (energyHemisphereFamily R a.val t)+off) 0) := by
  let B i := (energyColumnEquiv (V := V)).symm (a.val i)
  have columns (i) : fourEnergyColumns (B i)=a.val i := (energyColumnEquiv (V := V)).apply_symm_apply _
  have eligible (i : OldLine n) (hi : i≠j) :
      heightRieszColumns l (r i)∉Submodule.span ℝ {fourEnergyColumns (B i)} := by
    rw [columns]
    exact nonpolar_riesz_not_in_span hl (hr i) (np i hi)
  let read : FourColumnFamily n V →L[ℝ] (Fin w → ℝ) := columnFirstRead row l r
  have derivative : HasFDerivAt (fun t : EnergyTangentProduct a.val => read (energyHemisphereFamily R a.val t))
      (read.comp (energyProductInclusion a.val)) 0 :=
    read.hasFDerivAt.comp 0 (energyHemisphere_derivative R hR a.val)
  have deriv : fderiv ℝ (fun t : EnergyTangentProduct a.val => read (energyHemisphereFamily R a.val t)+off) 0 =
      read.comp (energyProductInclusion a.val) := (derivative.add_const off).fderiv
  intro y
  obtain ⟨H,_,tan,hit⟩ := exists_nonpolar_readings_with_fixed_coefficient row j k hk κ hκ floor
    B l r eligible 0 (map_zero _) ((dualEntries w).symm y)
  let v : EnergyTangentProduct a.val := fun i => ⟨fourEnergyColumns (H i),by
    change inner ℝ (a.val i) (fourEnergyColumns (H i))=0
    rw [← columns i]
    exact tan i⟩
  have hH : scalarIncidenceVariation row l r H=(dualEntries w).symm y :=
    LinearMap.ext fun u => (scalarIncidenceVariation_apply row l r H u).trans (hit u)
  refine ⟨v,?_⟩
  calc
    _ = read (energyProductInclusion a.val v) := DFunLike.congr_fun deriv v
    _ = read (fun i => fourEnergyColumns (H i)) := congrArg read (funext fun _ => rfl)
    _ = dualEntries w (scalarIncidenceVariation row l r H) := columnFirstRead_on_columns row l r H
    _ = y := (congrArg (dualEntries w) hH).trans ((dualEntries w).apply_symm_apply y)

open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow (I := I₀) (M := M) (n := n) «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (n := n) (M := M) (f := f) (lo := lo) (hi := hi) x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

variable (R : OldLine n → ℝ) (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
local notation "Tg" => EnergyTangentProduct a.val
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))

local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (pol : P →L[ℝ] (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (idx : ProjectorChartIndex n (n-1) (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R pol
local notation "AtMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Chart" => originalProjectorChart z.oldRows basis idx
local notation "Rep" => energyHemisphereFamily R a.val

local notation "InChart" => chartNonpolarIncidence (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a basis pol idx

local notation "Joint" => ((Tg×P)×Model)

/-- Original equations on the same actual polynomial slice and projector
chart. The cases of the zero map and identity map give the small and large
incidence, respectively. -/
def nonpolarChartEquations (fr : Fr) (q : Joint) : FC :=
  spherePolynomialEquation (f := f) «D» raw z sf ds x s c b R a basis idx.pivot fr ((q.1.1,pol q.1.2),q.2)

local notation "Eqn" => nonpolarChartEquations (f := f) «D» raw z sf ds x s c b R a basis pol idx

private theorem nonpolar_chart_open (hR : ∀ i,0<R i) :
    IsOpen {q : Joint | ∀ i,Rep q.1.1 i-(Chart q.2).val.2.2 i (Rep q.1.1 i)≠0} := by
  let l (q : Joint) := chartLeft basis idx.pivot q.2.2
  let angle (q : Joint) := AngleLift q.2.1
  have hl : Continuous l := (chartLeft_smooth basis idx.pivot).continuous.comp (continuous_snd.comp continuous_snd)
  have hr : Continuous angle := continuous_pi fun i => Real.Angle.continuous_coe.comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have ha : Continuous (fun q : Joint => Rep q.1.1) :=
    (energyHemisphere_smooth R hR a.val).continuous.comp (continuous_fst.comp continuous_fst)
  exact isOpen_nonpolar_chart z.oldRows l angle (fun q : Joint => Rep q.1.1) hl
    (fun q => chartLeft_ne basis idx.pivot q.2.2) hr ha

private theorem nonpolar_chart_smooth
    (hR : ∀ i,0<R i) (fr : Fr) (U : Set Host)
    (smooth : ∀ j,ContDiffOn ℝ ∞ (fr j) U)
    (read : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) :
    ContDiffOn ℝ ∞ (Eqn fr) ((fun q : Joint => yAt q.2.1) ⁻¹' U) := by
  let pin (q : Joint) : Par×Model := ((q.1.1,pol q.1.2),q.2)
  have insertSmooth := smooth_parameter_insertion (E := Tg) (P := P) («K» := Model) (Q := Pol) pol
  have hpin : ContDiff ℝ ∞ pin := by
    exact insertSmooth
  have sm := spherePolynomialEquation_smooth (f := f) «D» raw z sf ds x s c b R a basis
    idx.pivot hR fr U smooth read
  exact sm.comp hpin.contDiffOn (fun _ h => h)

private theorem nonpolar_chart_vertical_onto
    (hn : 100≤n) (hR : ∀ i,0<R i) (fr : Fr) (p : P) (k : Model)
    (sp : ∀ t : Finset (OldLine n),t.card=(31*n+9)/10 →
      Submodule.span ℝ (range fun i : t => (Row fr i.val (yAt k.1)).toLinearMap)=⊤)
    (np : ∀ i,Rep (0 : Tg) i - (Chart k).val.2.2 i (Rep (0 : Tg) i)≠0) :
    Surjective (fderiv ℝ (fun v : Tg => Eqn fr ((v,p),k)) 0) := by
  let cost := (31*n+9)/10
  let j : OldLine n := Sum.inl ⟨0,by omega⟩
  have cap : cost≤Fintype.card (OldLine n)-1 := by
    simp only [cost,OldLine,Fintype.card_sum,Fintype.card_fin]
    omega
  let row i := (Row fr i (yAt k.1)).toLinearMap
  let left := chartLeft basis idx.pivot k.2
  let r := integerEnergyValue z.oldRows (AngleLift k.1)
  obtain ⟨κ',hk',floor⟩ := finite_spanning_floors (fun i => Row fr i (yAt k.1)) cost sp
  have nonpolar (i) : a.val i-physicalAxis left (r i) (a.val i)≠0 := by
    have h := np i
    change Rep 0 i-physicalAxis left (r i) (Rep 0 i)≠0 at h
    have atZero : Rep 0 i=a.val i := congrFun (energyHemisphere_zero R hR a.val) i
    exact (congrArg (fun u => u-physicalAxis left (r i) u≠0) atZero).mp h
  have vertical_eq : (fun v : Tg => Eqn fr ((v,p),k)) =
      (fun v : Tg => columnFirstRead row left r (Rep v)+Offset fr k.1 left (pol p)) := by
    funext v
    rfl
  rw [vertical_eq]
  exact energyProduct_nonpolar_read_onto R hR a row left (chartLeft_ne basis idx.pivot k.2) r
      (angular_column_nonzero z.oldRows _) (Offset fr k.1 left (pol p)) j cost cap κ' hk' floor (fun i _ => nonpolar i)

set_option diagnostics true in
set_option maxHeartbeats 3200000 in
private theorem nonpolar_regular_data (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (p : P) (k : Model) (mem : ((0,p),k)∈InChart) :
    ∃ (fr : Fr) (O : Set Joint),
      IsOpen O ∧ ((0,p),k)∈O ∧ ContDiffOn ℝ ∞ (Eqn fr) O ∧
      (∀ q∈O,Eqn fr q=0 ↔ q∈InChart) ∧
      Surjective (fderiv ℝ (fun v : Tg => Eqn fr ((v,p),k)) 0) := by
  let q₀ : Joint := ((0,p),k)
  have localFrame := frames x x (mem_extChartAt_source (I := I₀) x) k.1 s
  let U : Set Host := localFrame.choose
  have openU : IsOpen U := localFrame.choose_spec.1
  have atU : yAt k.1 ∈ U := localFrame.choose_spec.2.1
  have here := localFrame.choose_spec.2.2.2
  let fr : Fr := here.choose
  have smooth : ∀ j,ContDiffOn ℝ ∞ (fr j) U := here.choose_spec.1
  have ker := here.choose_spec.2.1
  have read : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U := here.choose_spec.2.2.1
  have spans := here.choose_spec.2.2.2.2.1
  let S := Eqn fr
  let foot (q : Joint) := yAt q.2.1
  let active : Set Joint := {q | ∀ i,Rep q.1.1 i-(Chart q.2).val.2.2 i (Rep q.1.1 i)≠0}
  let O : Set Joint := (foot ⁻¹' U) ∩ (Prod.snd ⁻¹' (Chart).source) ∩ active
  have openO : IsOpen O := ((openU.preimage (continuous_const.prodMk
    ((continuous_fst.comp continuous_snd).prodMk continuous_const))).inter ((Chart).open_source.preimage continuous_snd)).inter
      (nonpolar_chart_open (P := P) (f := f) z x R a basis idx hR)
  have center : q₀∈O := ⟨⟨atU,mem.1⟩,mem.2.1⟩
  have sm : ContDiffOn ℝ ∞ S O :=
    (nonpolar_chart_smooth (M := M) (n := n) (f := f) «D» raw z sf ds x s c b R a basis pol idx
      hR fr U smooth read).mono (fun _ h => h.1.1)
  have rootEq (q : Joint) (hq : q∈O) : S q=0 ↔ q∈InChart := by
    have eq := root_frame_iff (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr
      q.2.1 (chartLeft basis idx.pivot q.2.2) (pol q.1.2) (Rep q.1.1) (ker _ hq.1.1).2
    have physical := fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
      (Rep q.1.1) (pol q.1.2) q.2.1 (chartLeft basis idx.pivot q.2.2) (chartLeft_ne basis idx.pivot q.2.2)
    exact ⟨fun zero => ⟨hq.1.2,hq.2,physical.mpr (eq.mp zero)⟩,fun h => eq.mpr (physical.mp h.2.2)⟩
  have verticalOnto : Surjective (fderiv ℝ (fun v : Tg => S ((v,p),k)) 0) :=
    nonpolar_chart_vertical_onto (M := M) (n := n) (f := f)
      «D» raw z sf ds x s c b R a basis pol idx hn hR fr p k
      (fun t ht => spans t ht.ge) mem.2.1
  exact ⟨fr,O,openO,center,sm,rootEq,verticalOnto⟩

set_option diagnostics true in
set_option maxHeartbeats 4600000 in
/-- At every nonpolar marked point, all of the original first equations
are independent on the sphere variables. The zero set in the genuine
marked incidence is precisely the tangent-coordinate slice. -/
theorem nonpolar_incidence_coordinates (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (p : P) (k : Model) (mem : ((0,p),k)∈InChart) :
    let q₀ : Joint := ((0,p),k)
    let cod := n+1-n/20
    ∃ (fr : Fr) (O : Set Joint) (H : ResidualCoordinates (Eqn fr) q₀ O),
      IsOpen O ∧ Surjective (fderiv ℝ (fun v : Tg => Eqn fr ((v,p),k)) 0) ∧
      Module.finrank ℝ (fderiv ℝ (Eqn fr) q₀).toLinearMap.ker+cod=Module.finrank ℝ (Tg×P) ∧
      (∀ q∈H.chart.source,q∈InChart ↔ (H.chart q).2=0) ∧
      (∀ t,(t,0)∈H.chart.target → H.chart.symm (t,0)∈InChart) := by
  exact assemble_incidence_chart (E := Tg) (P := P) (F := Fr) hn p k Eqn InChart mem
    (nonpolar_regular_data (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε
      x s c b R a basis pol idx metric hn hR κ frames hf hsol p k mem)

/-- In coordinates of the actual incidence each exceptional image costs
at least n+6-c dimensions, for both the small and enlarged polynomial
slices. The comparison is against the dimension of the incidence itself. -/
theorem nonpolar_exceptional_chart_cover (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (p : P) (k : Model) (mem : ((0,p),k)∈InChart) :
    let q₀ : Joint := ((0,p),k)
    let cod := n+1-n/20
    let exceptional : Set Joint := {q | (Rep q.1.1,q.1.2)∈Bad}
    ∃ (fr : Fr) (O : Set Joint) (H : ResidualCoordinates (Eqn fr) q₀ O),
      let L := (fderiv ℝ (Eqn fr) q₀).toLinearMap.ker
      let V : Set L := {t | (t,0)∈H.chart.target}
      IsOpen V ∧ 0∈V ∧ Module.finrank ℝ L+cod=Module.finrank ℝ (Tg×P) ∧
      (∀ q∈H.chart.source,q∈InChart ↔ (H.chart q).2=0) ∧
      smoothImagesIn {t : L | t∈V ∧ H.chart.symm (t,0)∈exceptional} V
        (fun d => d+(n+6-cod)≤Module.finrank ℝ L) := by
  intro q₀ cod exceptional
  have charts := nonpolar_incidence_coordinates (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R a basis pol idx metric hn hR κ frames hf hsol p k mem
  have cover := (exceptional_in_real_coordinates (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R a basis pol idx metric hn hR κ frames hf hsol).2
  exact carry_incidence_cover (X := Joint) (Y := FC) (F := Fr)
    Eqn q₀ InChart exceptional
    (fun fr => Surjective (fderiv ℝ (fun v : Tg => Eqn fr ((v,p),k)) 0))
    (n+6-cod) cod (Module.finrank ℝ (Tg×P)) charts cover

#print axioms energyProduct_nonpolar_read_onto
#print axioms nonpolar_incidence_coordinates
#print axioms nonpolar_exceptional_chart_cover

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
