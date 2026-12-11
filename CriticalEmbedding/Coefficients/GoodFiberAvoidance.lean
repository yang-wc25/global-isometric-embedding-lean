import CriticalEmbedding.Coefficients.OriginalChartGeneralPosition

/-! Cover all failures of the prescribed all-angle compression. Over
the nonpolar incidence its local equation loses precisely c dimensions
before the mark is forgotten. The remaining polar cases belong to the
already counted low coefficient ranks. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

private theorem counted_projection {Z Y : Type*} [TopologicalSpace Z] [HereditarilyLindelofSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Set Z) (f : Z → Y) (fee : ℕ → Prop)
    (localChart : ∀ s : S, ∃ U : Set Z,IsOpen U ∧ s.val∈U ∧
      ∃ (k : ℕ) (W : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Y),
        fee k ∧ IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧ f '' (S∩U)⊆g '' W) :
    smoothImagesIn (f '' S) univ fee := by
  choose U openU here k W g paid op sm covered using localChart
  have all : S⊆⋃ s : S,U s := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,here ⟨z,hz⟩⟩
  obtain ⟨A,countable,sub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U openU all
  let entry (s : S) : Σ d : ℕ,Set (Fin d → ℝ) × ((Fin d → ℝ) → Y) := ⟨k s,W s,g s⟩
  refine ⟨entry '' A,countable.image entry,?_,?_⟩
  · rintro _ ⟨s,_,rfl⟩
    exact ⟨paid s,op s,sm s,subset_univ _⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨s,hs,mem⟩ := mem_iUnion₂.mp (sub hz)
    exact mem_iUnion₂.mpr ⟨entry s,⟨s,hs,rfl⟩,covered s ⟨z,⟨hz,mem⟩,rfl⟩⟩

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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow (I := I₀) (M := M) (n := n) D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (n := n) (M := M) (f := f) (lo := lo) (hi := hi) x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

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
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R pol
local notation "AtMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "Chart" => originalProjectorChart z.oldRows basis idx
local notation "Rep" => energyHemisphereFamily R a.val

local notation "InChart" => chartNonpolarIncidence (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a basis pol idx

local notation "Joint" => ((Tg×P)×Model)


local notation "Eqn" => nonpolarChartEquations (f := f) D raw z sf ds x s c b R a basis pol idx
local notation "Exc" => ({p : Tg×P | (Rep p.1,p.2)∈Bad} : Set (Tg×P))

local notation "P₀" => (Tg×P)
local notation "Z₀" => (P₀×Marks)
local notation "Miss" => (fun q : P₀ => ∃ angle : Angles,¬Surjective
  (fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c (Rep q.1) (pol q.2) angle))

def markedNonpolarParameters : Set Z₀ := {q | (∀ i,Rep q.1.1 i-q.2.val.2.2 i (Rep q.1.1 i)≠0) ∧
  AtMark (Rep q.1.1) (pol q.1.2) q.2}

local notation "NRoots" => markedNonpolarParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a pol

include basis in
/-- Project the underlying manifold of nonpolar first roots, including
nonsimple and multiple roots. The original record belongs to the
second-countable marked space throughout the countable reduction. -/
theorem nonpolar_root_projection_cover (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    smoothImagesIn (Prod.fst '' NRoots) univ (fun d => d+(n+1-n/20)≤Module.finrank ℝ P₀) := by
  let eA := energyProductHemisphere R hR a
  have ca : Continuous (fun t : Tg => eA t) := (energyHemisphere_smooth R hR a.val).continuous.subtype_mk _
  apply counted_projection
  intro q₀
  let v₀ := q₀.val.1.1
  let p₀ := q₀.val.1.2
  let μ := q₀.val.2
  let a' := eA v₀
  let eB := energyProductHemisphere R hR a'
  let T' := EnergyTangentProduct a'.val
  let P' := T'×P
  let marks := originalProjectorChart z.oldRows basis
  have cover := originalProjectorChart_covers z.oldRows basis μ
  let idx := cover.choose
  have hidx : μ ∈ (originalProjectorChart z.oldRows basis idx).target := cover.choose_spec
  let e := marks idx
  let k := e.symm μ
  have kb : k∈e.source := e.map_target hidx
  have recover : e k=μ := e.right_inv hidx
  let Rep' := energyHemisphereFamily R a'.val
  have hit : ((0,p₀),k)∈chartNonpolarIncidence (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a' basis pol idx := by
    refine ⟨kb,?_,?_⟩
    · change ∀ i,Rep' 0 i-(e k).val.2.2 i (Rep' 0 i)≠0
      rw [recover,energyHemisphere_zero R hR]
      exact q₀.property.1
    · change AtMark (Rep' 0) (pol p₀) (e k)
      rw [recover,energyHemisphere_zero R hR]
      exact q₀.property.2
  have atlas := nonpolar_incidence_coordinates (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε
    x s c b R a' basis pol idx metric hn hR κ frames hf hsol p₀ k hit
  let fr := atlas.choose
  have domains := atlas.choose_spec
  have charts := domains.choose_spec
  let H := charts.choose
  have dim := charts.choose_spec.2.2.1
  have zero := charts.choose_spec.2.2.2.1
  let L := (fderiv ℝ (nonpolarChartEquations (f := f) D raw z sf ds x s c b R a' basis pol idx fr) ((0,p₀),k)).ker
  let back (w : L) := H.chart.symm (w,0)
  let positive (t : T') := Rep' t∈hemispherePositive a.val
  let V : Set L := {w | (w,0)∈H.chart.target}
  let W : Set L := V∩{w | positive (back w).1.1}
  let encode (w : L) : P₀ := (energyProductCoordinates R a.val (Rep' (back w).1.1),(back w).1.2)
  have oV : IsOpen V := H.chart.open_target.preimage (continuous_id.prodMk continuous_const)
  have smBack : ContDiffOn ℝ ∞ back V := H.from_smooth.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
    (fun _ h => h)
  have sT : ContDiffOn ℝ ∞ (fun w : L => (back w).1.1) V := (contDiff_fst.comp contDiff_fst).comp_contDiffOn smBack
  have sP : ContDiffOn ℝ ∞ (fun w : L => (back w).1.2) V := (contDiff_snd.comp contDiff_fst).comp_contDiffOn smBack
  have smA := (energyHemisphere_smooth R hR a'.val).comp_contDiffOn sT
  have oW : IsOpen W := smA.continuousOn.isOpen_inter_preimage oV (isOpen_hemispherePositive a.val)
  have sg : ContDiffOn ℝ ∞ encode W := ((energyProductCoordinates_smooth R a.val).comp
    (smA.mono inter_subset_left) (fun _ hw => hw.2)).prodMk (sP.mono inter_subset_left)
  let domain : Set Z₀ := {z₁ | eA z₁.1.1∈eB.target ∧ z₁.2∈e.target}
  let recenter (z₁ : Z₀) : P'×Model := ((eB.symm (eA z₁.1.1),z₁.1.2),e.symm z₁.2)
  have acc : Continuous (fun t : Z₀ => eA t.1.1) := ca.comp (continuous_fst.comp continuous_fst)
  have od : IsOpen domain := (eB.open_target.preimage acc).inter (e.open_target.preimage continuous_snd)
  have cd : ContinuousOn recenter domain :=
    ((eB.symm.continuousOn.comp acc.continuousOn (fun _ h => h.1)).prodMk
      (continuous_snd.comp continuous_fst).continuousOn).prodMk (e.symm.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2))
  let patch := domain∩recenter ⁻¹' H.chart.source
  have oPatch : IsOpen patch := cd.isOpen_inter_preimage od H.chart.open_source
  have baseAt : eB (0:T')=a' := energyChart_center R hR a'
  have inB : a'∈eB.target := baseAt ▸ eB.map_source (show (0:T')∈eB.source from mem_univ _)
  have inv0 : eB.symm a'=0 :=
    (congrArg eB.symm baseAt.symm).trans (eB.left_inv (mem_univ _))
  have patchAt : q₀.val∈patch := by
    refine ⟨⟨inB,hidx⟩,?_⟩
    change ((eB.symm a',p₀),k)∈H.chart.source
    rw [inv0]
    exact H.center
  let coord : (Fin (Module.finrank ℝ L) → ℝ) ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  have dimT : Module.finrank ℝ T'=Module.finrank ℝ Tg := by
    have live (b' : EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R) (i : OldLine n) : b'.val i≠0 :=
      norm_ne_zero_iff.mp ((b'.property i).trans_ne (hR i).ne')
    exact (energyTangentProduct_finrank a'.val (live a')).trans (energyTangentProduct_finrank a.val (live a)).symm
  refine ⟨patch,oPatch,patchAt,Module.finrank ℝ L,coord ⁻¹' W,encode ∘ coord,?_,
    oW.preimage coord.continuous,sg.comp coord.contDiff.contDiffOn (mapsTo_preimage _ _),?_⟩
  · change Module.finrank ℝ L+(n+1-n/20)≤Module.finrank ℝ (Tg×P)
    change Module.finrank ℝ L+(n+1-n/20)=Module.finrank ℝ (T'×P) at dim
    rw [Module.finrank_prod,dimT] at dim
    simpa only [Module.finrank_prod] using dim.le
  · rintro _ ⟨q,⟨inR,dom,here⟩,rfl⟩
    let z₁ := recenter q
    have restoreA : Rep' z₁.1.1=Rep q.1.1 := congrArg Subtype.val (eB.right_inv dom.1)
    have restoreM : e z₁.2=q.2 := e.right_inv dom.2
    have live : z₁∈chartNonpolarIncidence (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a' basis pol idx := by
      refine ⟨e.map_target dom.2,?_,?_⟩
      · change ∀ i,Rep' z₁.1.1 i-(e z₁.2).val.2.2 i (Rep' z₁.1.1 i)≠0
        rw [restoreA,restoreM]
        exact inR.1
      · change AtMark (Rep' z₁.1.1) (pol q.1.2) (e z₁.2)
        rw [restoreA,restoreM]
        exact inR.2
    let w := (H.chart z₁).1
    have onAxis : (w,0)=H.chart z₁ := Prod.ext rfl ((zero z₁ here).mp live).symm
    have dw : w∈V := onAxis.symm ▸ H.chart.map_source here
    have recovers : back w=z₁ := by change H.chart.symm (w,0)=_; rw [onAxis,H.chart.left_inv here]
    have posW : positive (back w).1.1 := by
      change Rep' (back w).1.1∈hemispherePositive a.val
      rw [recovers,restoreA]
      exact eA.map_source (mem_univ _)
    refine ⟨coord.symm w,?_,?_⟩
    · change coord (coord.symm w)∈W
      rw [coord.apply_symm_apply]
      exact ⟨dw,posW⟩
    · change encode (coord (coord.symm w))=q.1
      rw [coord.apply_symm_apply]
      change (energyProductCoordinates R a.val (Rep' (back w).1.1),(back w).1.2)=q.1
      rw [recovers,restoreA]
      exact Prod.ext (eA.left_inv (mem_univ _)) rfl

/-- The complete failure condition for the original rank and epimorphism
tests. At a point of high coefficient rank every missing image gives a
nonpolar marked root, including singular or multiple roots. -/
def badEnergyFiber : Set P₀ := {q | (∃ i, Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range≤2) ∨ Miss q}

local notation "Fail" => badEnergyFiber (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a pol

theorem true_bad_fiber_iff {q : P₀} :
    q∈Fail ↔ ¬ ((∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range) ∧
      ∀ angle,Surjective (fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c (Rep q.1) (pol q.2) angle)) := by
  constructor
  · intro h good
    rcases h with ⟨i,low⟩ | ⟨angle,miss⟩
    · have := good.1 i
      omega
    · exact miss (good.2 angle)
  · intro h
    by_cases rank : ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range
    · right
      by_contra! onto
      exact h ⟨rank,onto⟩
    · left
      push_neg at rank
      obtain ⟨i,low⟩ := rank
      exact ⟨i,by omega⟩

include basis idx in
/-- All failures, including the deleted exceptional parameters, are
covered in this whole physical parameter chart at the codimension
of the original discriminant. -/
theorem actual_bad_energy_cover (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    smoothImagesIn Fail univ (fun k => k+(n+1-n/20)≤Module.finrank ℝ P₀) := by
  let miss := fullEnergy_failure_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis
  have h := nonpolar_root_projection_cover (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pol metric hn κ frames hR hf hsol
  have low := (exceptional_in_real_coordinates (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pol idx
    metric hn hR κ frames hf hsol).1
  have paid : smoothImagesIn Exc univ (fun k => k+(n+1-n/20)≤Module.finrank ℝ P₀) :=
    low.mono subset_rfl subset_rfl (fun k hk => by omega)
  apply (paid.union h).mono _ subset_rfl (fun _ h => h)
  intro q bad
  have en (i : OldLine n) : ‖Rep q.1 i‖^2=(R i)^2 :=
    congrArg (fun x : ℝ => x^2) ((energyProductHemisphere R hR a q.1).property i)
  by_cases rank : ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range
  · have fail : Miss q := bad.elim (fun ⟨i,hi⟩ => False.elim (by have := rank i; omega)) id
    obtain ⟨μ,root⟩ := (miss (Rep q.1) (pol q.2)).mpr fail
    obtain ⟨j,hj⟩ := originalProjectorChart_covers z.oldRows basis μ
    let e := originalProjectorChart z.oldRows basis j
    let k := e.symm μ
    let l := chartLeft basis j.pivot k.2
    have restore : e k=μ := e.right_inv hj
    refine Or.inr ⟨(q,μ),⟨?_,root⟩,rfl⟩
    intro i
    let B := (energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)
    have col : fourEnergyColumns B=Rep q.1 i := (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
    rw [←restore]
    change Rep q.1 i-physicalAxis l (integerEnergyValue z.oldRows (AngleLift k.1) i) (Rep q.1 i)≠0
    have offAxis := nonpolar_of_rank l (chartLeft_ne basis j.pivot k.2)
      (integerEnergyValue z.oldRows (AngleLift k.1) i) B (rank i)
    rw [col] at offAxis
    exact offAxis
  · push_neg at rank
    obtain ⟨i,hi⟩ := rank
    have deficient : Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range ≤ 2 := by
      omega
    exact Or.inl ⟨en,Or.inl ⟨en,i,deficient⟩⟩

include basis in
/-- Actual all-angle good parameters form an open subset throughout
the coefficient hemisphere; projection uses the compact original record. -/
theorem isClosed_badEnergyFiber (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) : IsClosed Fail := by
  let low : Set P₀ := {q | ¬allFourRankThree (Rep q.1)}
  have cl : IsClosed low := ((isOpen_allFourRankThree n).preimage
    ((energyHemisphere_smooth R hR a.val).continuous.comp continuous_fst)).isClosed_compl
  have gClosed := isClosedMap_fst_of_compactSpace _ (fullEnergyRootGraph_closed (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε
    x s c b R a basis metric κ frames hR hf hsol)
  let pull (q : P₀) : Par := (q.1,pol q.2)
  have cp : Continuous pull := continuous_fst.prodMk (pol.continuous.comp continuous_snd)
  have cm : IsClosed {q : P₀ | Miss q} := by
    convert gClosed.preimage cp using 1
    ext q
    change Miss q ↔ ∃ t,t∈_ ∧ t.1=pull q
    rw [← fullEnergy_failure_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis (Rep q.1) (pol q.2)]
    constructor
    · rintro ⟨μ,h⟩
      exact ⟨(pull q,μ),h,rfl⟩
    · rintro ⟨⟨p,μ⟩,hit,eq⟩
      change p=pull q at eq
      subst p
      exact ⟨μ,hit⟩
  convert cl.union cm using 1
  ext q
  change ((∃ i,Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range≤2) ∨ Miss q) ↔
    (¬(∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (Rep q.1 i)).range) ∨ Miss q)
  constructor
  · exact fun h => h.imp (fun ⟨i,t⟩ all => by have := all i; omega) id
  · intro h
    rcases h with low | fail
    · push_neg at low
      obtain ⟨i,hi⟩ := low
      exact Or.inl ⟨i,by omega⟩
    · exact Or.inr fail

include basis idx in
/-- Relative path and disk deformations use the same actual prescribed
rank-three and all-angle surjectivity tests. In particular every domain
simplex of dimension at most two is eligible throughout this chart. -/
theorem actual_good_energy_simplex (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    2<n+1-n/20 ∧ relativeSimplexAvoidance Fail univ (n+1-n/20) := by
  refine ⟨by omega,?_⟩
  have cov := actual_bad_energy_cover (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pol idx metric hn κ frames hR hf hsol
  have closed := isClosed_badEnergyFiber (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pol metric κ frames hR hf hsol
  exact cov.relative_singular_simplex isOpen_univ (by simpa only [univ_diff] using closed.isOpen_compl)

#print axioms nonpolar_root_projection_cover
#print axioms actual_bad_energy_cover
#print axioms actual_good_energy_simplex

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
