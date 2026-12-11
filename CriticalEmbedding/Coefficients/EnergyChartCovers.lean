import CriticalEmbedding.Coefficients.FullEnergyRegularLocus

/-! Transfer of the counted exceptional charts to coordinates of the
actual independent spheres and the original projector mark. The domain
dimensions do not change when an open coordinate patch is imposed. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows Incidence.FundedGraph AngularPolynomial
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

theorem smoothImagesIn.local_image {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S T U : Set X} {fee : ℕ → Prop}
    (cover : smoothImagesIn S T fee) (op : IsOpen U) (f : X → Y) (sm : ContDiffOn ℝ ∞ f U) :
    smoothImagesIn (f '' (S ∩ U)) (f '' (T ∩ U)) fee := by
  obtain ⟨A,hA,charts,hits⟩ := cover
  let pack (e : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → X)) :
      Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → Y) :=
    ⟨e.1,e.2.1 ∩ e.2.2 ⁻¹' U,f ∘ e.2.2⟩
  refine ⟨pack '' A,hA.image pack,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    obtain ⟨price,dom,smooth,inT⟩ := charts e he
    refine ⟨price,smooth.continuousOn.isOpen_inter_preimage dom op,
      sm.comp (smooth.mono inter_subset_left) (fun _ h => h.2),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨e.2.2 z,⟨inT ⟨z,hz.1,rfl⟩,hz.2⟩,rfl⟩
  · rintro y ⟨x,⟨inS,inU⟩,rfl⟩
    obtain ⟨e,he,z,hz,eq⟩ := mem_iUnion₂.mp (hits inS)
    have imageIn : e.2.2 z ∈ U := by rw [eq]; exact inU
    exact mem_iUnion₂.mpr ⟨pack e,⟨e,he,rfl⟩,z,⟨hz,imageIn⟩,congrArg f eq⟩

theorem smoothImagesIn.source_le_target {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Set X} {fee : ℕ → Prop} (h : smoothImagesIn S T fee) : S⊆T := by
  obtain ⟨A,_,charts,cover⟩ := h
  intro x hx
  obtain ⟨e,he,hit⟩ := mem_iUnion₂.mp (cover hx)
  obtain ⟨z,hz,rfl⟩ := hit
  exact (charts e he).2.2.2 ⟨z,hz,rfl⟩

section Coordinates

variable {n h : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (basis : Module.Basis (Fin h) ℝ V) (d : ProjectorChartIndex n h V)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "theta" => (fun (v : Ang) i => (v i:Real.Angle))

def rawProjectorDomain : Set (Ang×V) :=
  {p | p.2≠0 ∧ (∀ i,(p.1 i:Real.Angle)∈(projectorAngleWindow (d.cut i)).target) ∧
    pivotValue basis d.pivot d.probe (lineMap p.2)≠0}

def rawProjectorCoordinates (p : Ang×V) : ProjectorModel n h :=
  (fun i => (projectorAngleWindow (d.cut i)).symm (p.1 i:Real.Angle),
    projectorInverseSlots basis d.pivot d.probe (lineMap p.2))

theorem rawProjectorDomain_iff (p : Ang×V) (hl : p.2≠0) :
    p∈rawProjectorDomain basis d ↔ leftRecord A (theta p.1) p.2 hl∈(originalProjectorChart A basis d).target :=
  ⟨fun h => h.2,fun h => ⟨hl,h⟩⟩

theorem isOpen_rawProjectorDomain : IsOpen (rawProjectorDomain basis d) := by
  let N : Set (Ang×V) := {p | p.2≠0}
  have openN : IsOpen N := isOpen_ne_fun continuous_snd continuous_const
  let F (p : Ang×V) := pivotValue basis d.pivot d.probe (lineMap p.2)
  have continuousF : ContinuousOn F N := by
    intro p hp
    have proj : ContDiffAt ℝ ∞ (fun q : Ang×V => lineMap q.2) p :=
      (lineMap_smoothAt p.2 hp).comp p contDiff_snd.contDiffAt
    have pivot : ContDiffAt ℝ ∞ F p :=
      (pivotValue_smooth basis d.pivot d.probe).contDiffAt.comp p proj
    exact pivot.continuousAt.continuousWithinAt
  have piv : IsOpen (N∩F ⁻¹' ({0}:Set ℝ)ᶜ) :=
    continuousF.isOpen_inter_preimage openN isClosed_singleton.isOpen_compl
  have ang : IsOpen {p : Ang×V | ∀ i,(p.1 i:Real.Angle)∈(projectorAngleWindow (d.cut i)).target} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => (projectorAngleWindow (d.cut i)).open_target.preimage
      (Real.Angle.continuous_coe.comp ((continuous_apply i).comp continuous_fst))
  convert piv.inter ang using 1
  ext p
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem rawProjectorCoordinates_smooth : ContDiffOn ℝ ∞ (rawProjectorCoordinates basis d) (rawProjectorDomain basis d) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have coord : ContDiffAt ℝ ∞ (fun q : Ang×V => q.1 i) p :=
      ((contDiff_apply ℝ (fun _ : Fin (n/20) => ℝ) i).comp contDiff_fst).contDiffAt
    have angular := angleWindow_transition_smoothAt (d.cut i) (p.1 i) (hp.2.1 i)
    have composed := angular.comp p coord
    exact composed
  · have proj : ContDiffAt ℝ ∞ (fun q : Ang×V => lineMap q.2) p :=
      (lineMap_smoothAt p.2 hp.1).comp p contDiff_snd.contDiffAt
    have slots := projectorInverseSlots_smoothAt basis d.pivot d.probe (lineMap p.2) hp.2.2
    have composed := slots.comp p proj
    exact composed

theorem rawProjector_coordinates_record (p : Ang×V) (hl : p.2≠0) :
    rawProjectorCoordinates basis d p=(originalProjectorChart A basis d).symm (leftRecord A (theta p.1) p.2 hl) := rfl

end Coordinates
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
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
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
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (pivot : Fin (n-1))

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

def chartNonpolarIncidence : Set ((Tg×P)×Model) := {q | q.2∈(Chart).source ∧
  (∀ i,Rep q.1.1 i-(Chart q.2).val.2.2 i (Rep q.1.1 i)≠0) ∧ AtMark (Rep q.1.1) (pol q.1.2) (Chart q.2)}

local notation "InChart" => chartNonpolarIncidence (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a basis pol idx

private theorem size_energy_coordinates (hn : 100≤n) (hR : ∀ i,0<R i) :
    Module.finrank ℝ Tg+Fintype.card (OldLine n)=Module.finrank ℝ HostCoeffs := by
  have live (i : OldLine n) : a.val i≠0 := norm_ne_zero_iff.mp ((a.property i).trans_ne (hR i).ne')
  let i : OldLine n := Sum.inl ⟨0,by omega⟩
  letI : Nontrivial (EnergyColumnSpace (Nrm x)) := ⟨⟨a.val i,0,live i⟩⟩
  have pos := Module.finrank_pos (R := ℝ) (M := EnergyColumnSpace (Nrm x))
  have total : Module.finrank ℝ HostCoeffs =
      Fintype.card (OldLine n)*Module.finrank ℝ (EnergyColumnSpace (Nrm x)) := by
    change Module.finrank ℝ (OldLine n → EnergyColumnSpace (Nrm x)) = _
    rw [Module.finrank_pi_fintype]
    simp [nsmul_eq_mul]
  rw [total,energyTangentProduct_finrank a.val live]
  have oldDim : Module.finrank ℝ (EnergyColumnSpace (Nrm x))-1+1 =
      Module.finrank ℝ (EnergyColumnSpace (Nrm x)) := by omega
  simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun d => Fintype.card (OldLine n)*d) oldDim

/-- On each real coefficient hemisphere and actual projector chart the
same counted images cover every exceptional parameter and every marked
point over it. The output coordinates are intrinsic to the energy and
left-line constraints, with the numerator unchanged. -/
theorem exceptional_in_real_coordinates (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    let dimH := Module.finrank ℝ (Tg×P)
    let cod := n+1-n/20
    let exception : Set (Tg×P) := {p | (Rep p.1,p.2)∈Bad}
    smoothImagesIn exception univ (fun k => k+(n+6)≤dimH) ∧
    smoothImagesIn (InChart ∩ Prod.fst ⁻¹' exception) InChart (fun k => k+(n+6-cod)+cod≤dimH) := by
  intro dimH cod exception
  have covers := original_exceptional_parameter_and_mark_covers (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
    b metric R basis pol hn hR κ frames hf hsol
  have ambient := covers.1
  have marked := covers.2.1
  have every := covers.2.2
  let U : Set (HostCoeffs×P) := Prod.fst ⁻¹' hemispherePositive a.val
  let energyCoord (p : HostCoeffs×P) : Tg×P := (energyProductCoordinates R a.val p.1,p.2)
  have oU : IsOpen U := (isOpen_hemispherePositive a.val).preimage continuous_fst
  have energySmooth : ContDiffOn ℝ ∞ energyCoord U :=
    ((energyProductCoordinates_smooth R a.val).comp contDiff_fst.contDiffOn (mapsTo_preimage _ _)).prodMk contDiff_snd.contDiffOn
  let chartH := energyProductHemisphere R hR a
  have inU (t : Tg) : Rep t∈hemispherePositive a.val := chartH.map_source (mem_univ t)
  have recoverTangent (t : Tg) : energyProductCoordinates R a.val (Rep t)=t := chartH.left_inv (mem_univ t)
  have reverse (A : HostCoeffs) (good : A∈hemispherePositive a.val) (en : ∀ i,‖A i‖^2=(R i)^2) :
      Rep (energyProductCoordinates R a.val A)=A := by
    let A' : EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R := ⟨A,fun i => by
      have zeroProd : (‖A i‖-R i)*(‖A i‖+R i) = 0 := by nlinarith only [en i]
      exact sub_eq_zero.mp ((mul_eq_zero.mp zeroProd).resolve_right
        (add_pos_of_nonneg_of_pos (norm_nonneg _) (hR i)).ne')⟩
    exact congrArg Subtype.val (chartH.right_inv (show A'∈chartH.target from good))
  let V : Set ((HostCoeffs×P)×Mark) := Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' rawProjectorDomain basis idx
  have oV : IsOpen V := (oU.preimage continuous_fst).inter ((isOpen_rawProjectorDomain basis idx).preimage continuous_snd)
  let g (q : (HostCoeffs×P)×Mark) : (Tg×P)×Model := (energyCoord q.1,rawProjectorCoordinates basis idx q.2)
  have sg : ContDiffOn ℝ ∞ g V := (energySmooth.comp contDiff_fst.contDiffOn (fun _ h => h.1)).prodMk
    ((rawProjectorCoordinates_smooth basis idx).comp contDiff_snd.contDiffOn (fun _ h => h.2))
  have dims := size_energy_coordinates (f := f) x R a hn hR
  have dim : dimH+Fintype.card (OldLine n)=Module.finrank ℝ HostCoeffs+Module.finrank ℝ P := by
    change Module.finrank ℝ (Tg×P)+_=_
    rw [Module.finrank_prod]; omega
  constructor
  · refine (ambient.local_image oU energyCoord energySmooth).mono ?_ (subset_univ _) (fun k hk => by omega)
    rintro ⟨t,p⟩ hp
    exact ⟨(Rep t,p),⟨hp,inU t⟩,Prod.ext (recoverTangent t) rfl⟩
  · refine (marked.local_image oV g sg).mono ?_ ?_ (fun k hk => by omega)
    · rintro ⟨⟨t,p⟩,k⟩ ⟨⟨hk,nonpolar,hit⟩,bad⟩
      let l := chartLeft basis idx.pivot k.2
      have hl : l≠0 := chartLeft_ne basis idx.pivot k.2
      have root := (fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c (Rep t) (pol p) k.1 l hl).mp hit
      obtain ⟨v,L,where',same⟩ := every (Rep t,p) bad k.1 l hl nonpolar root
      let q : (HostCoeffs×P)×Mark := ((Rep t,p),(v,L))
      have inTarget := smoothImagesIn.source_le_target marked where'
      have hL : L≠0 := inTarget.2.1
      have markEq : leftRecord z.oldRows (AngleLift v) L hL=Chart k := Subtype.ext same
      have target : leftRecord z.oldRows (AngleLift v) L hL ∈ (Chart).target := by
        rw [markEq]
        exact (Chart).map_source hk
      have mU := (rawProjectorDomain_iff z.oldRows basis idx (v,L) hL).mpr target
      refine ⟨q,⟨where',inU t,mU⟩,Prod.ext (Prod.ext (recoverTangent t) rfl) ?_⟩
      exact (rawProjector_coordinates_record z.oldRows basis idx (v,L) hL).trans
        ((congrArg (Chart).symm markEq).trans ((Chart).left_inv hk))
    · rintro y ⟨⟨⟨A,p⟩,v,L⟩,⟨⟨en,hL,nonpolar,hit⟩,positive,markOpen⟩,rfl⟩
      have eq := reverse A positive en
      let m' := leftRecord z.oldRows (AngleLift v) L hL
      have mem := (rawProjectorDomain_iff z.oldRows basis idx (v,L) hL).mp markOpen
      have coord : rawProjectorCoordinates basis idx (v,L)=(Chart).symm m' :=
        rawProjector_coordinates_record z.oldRows basis idx (v,L) hL
      have restore : Chart (rawProjectorCoordinates basis idx (v,L))=m' :=
        (congrArg (fun k : Model => Chart k) coord).trans ((Chart).right_inv mem)
      refine ⟨?_,?_,?_⟩
      · change rawProjectorCoordinates basis idx (v,L) ∈ (Chart).source
        rw [coord]
        exact (Chart).map_target mem
      · change ∀ i,Rep (energyProductCoordinates R a.val A) i-
          (Chart (rawProjectorCoordinates basis idx (v,L))).val.2.2 i (Rep (energyProductCoordinates R a.val A) i)≠0
        rw [eq,restore]
        exact nonpolar
      · change AtMark (Rep (energyProductCoordinates R a.val A)) (pol p) (Chart (rawProjectorCoordinates basis idx (v,L)))
        rw [eq,restore]
        exact (fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c A (pol p) v L hL).mpr hit

#print axioms rawProjectorCoordinates_smooth
#print axioms exceptional_in_real_coordinates

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

