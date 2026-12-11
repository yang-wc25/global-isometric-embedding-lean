import CriticalEmbedding.Coefficients.EnergyProductHemisphere

/-! The small and large physical incidence in a chart of the same
sphere-product. The constant-polynomial slice inherits the actual
implicit mark and the same residual target of the large system. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter Module Manifold
open scoped Topology ContDiff Classical

section NaturalSlice
variable {P W Z Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Restriction to a fixed added parameter preserves the full normal
surjection whenever the original parameters still vary the marked equation
onto. Both the residual and the implicit mark are literal restrictions of
the same functions, and the normal reader is identical on both sides. -/
theorem RegularProjectionGerm.fixed_parameter {S : (P×W)×Z → Y} {p : P} {w : W} {z : Z}
    (G : RegularProjectionGerm S (p,w) z) (sm : ContDiffAt ℝ ∞ S ((p,w),z))
    (onto : Surjective (fderiv ℝ (fun v : P => S ((v,w),z)) p)) :
    let i := fun v : P => (v,w)
    fderiv ℝ (G.residual ∘ i) p=G.normal_read.comp (fderiv ℝ (fun v : P => S ((v,w),z)) p) ∧
    Surjective (fderiv ℝ (G.residual ∘ i) p) ∧
    (∀ᶠ v in 𝓝 (p,z),S ((v.1,w),v.2)=0 ↔ v.2=G.mark (i v.1) ∧ G.residual (i v.1)=0) ∧
    (∀ᶠ v in 𝓝 p,S (i v,G.mark (i v))=0 ↔ G.residual (i v)=0) := by
  intro i
  let ins : P →L[ℝ] P×W := ContinuousLinearMap.inl ℝ P W
  have inc : HasFDerivAt i ins p := hasFDerivAt_prodMk_left (𝕜 := ℝ) p w
  let atMark (t : P×W) : Y := S (t,z)
  let freeze (t : P×W) := (t,z)
  have ds : DifferentiableAt ℝ S (freeze (p,w)) := sm.differentiableAt (by simp)
  have df : DifferentiableAt ℝ freeze (p,w) :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (p,w) z).differentiableAt
  have d₀ : DifferentiableAt ℝ atMark (i p) := ds.comp (p,w) df
  have small : fderiv ℝ (fun v : P => S ((v,w),z)) p = (fderiv ℝ atMark (p,w)).comp ins :=
    (d₀.hasFDerivAt.comp p inc).fderiv
  have dG : DifferentiableAt ℝ G.residual (i p) := G.residual_smooth.differentiableAt (by simp)
  have dg : fderiv ℝ (G.residual ∘ i) p = (fderiv ℝ G.residual (p,w)).comp ins :=
    (dG.hasFDerivAt.comp p inc).fderiv
  have eq : fderiv ℝ (G.residual ∘ i) p=G.normal_read.comp (fderiv ℝ (fun v : P => S ((v,w),z)) p) := by
    rw [dg,G.normal_derivative,small] <;> rfl
  refine ⟨eq,?_,?_,?_⟩
  · rw [eq]
    exact G.normal_read_onto.comp onto
  · have lift : Continuous (fun v : P×Z => ((v.1,w),v.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have near : Tendsto (fun v : P×Z => ((v.1,w),v.2)) (𝓝 (p,z)) (𝓝 ((p,w),z)) :=
      lift.continuousAt
    exact near G.graph
  · exact inc.continuousAt.tendsto G.section

/-- Varying the additional coordinate cannot lose a direction attained
by the derivative with that coordinate fixed. -/
private theorem full_derivative_onto_of_fixed
    (S : (P×W)×Z → Y) (p : P) (w : W) (z : Z) (sm : ContDiffAt ℝ ∞ S ((p,w),z))
    (onto : Surjective (fderiv ℝ (fun v : P => S ((v,w),z)) p)) :
    Surjective (fderiv ℝ (fun q : P×W => S (q,z)) (p,w)) := by
  let i := fun v : P => (v,w)
  let ins : P →L[ℝ] P×W := ContinuousLinearMap.inl ℝ P W
  have inc : HasFDerivAt i ins p := hasFDerivAt_prodMk_left (𝕜 := ℝ) p w
  let atMark (t : P×W) : Y := S (t,z)
  let freeze (t : P×W) := (t,z)
  have ds : DifferentiableAt ℝ S (freeze (p,w)) := sm.differentiableAt (by simp)
  have df : DifferentiableAt ℝ freeze (p,w) :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (p,w) z).differentiableAt
  have d₀ : DifferentiableAt ℝ atMark (i p) := ds.comp (p,w) df
  have small : fderiv ℝ (fun v : P => S ((v,w),z)) p = (fderiv ℝ atMark (p,w)).comp ins :=
    (d₀.hasFDerivAt.comp p inc).fderiv
  intro y
  obtain ⟨t,ht⟩ := onto y
  refine ⟨ins t,?_⟩
  exact (DFunLike.congr_fun small t).symm.trans ht

end NaturalSlice
namespace Equatorial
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x, v, s.val) : Host))
local notation "Row" => frameOptionalRow (I := I₀) (M := M) (n := n) D raw z sf ds b x
local notation "Read" => originalNominatedRead (n := n) (M := M) (f := f) (lo := lo) (hi := hi) D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (n := n) (M := M) (f := f) (lo := lo) (hi := hi) x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

variable (R : OldLine n → ℝ) (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
local notation "Tg" => EnergyTangentProduct a.val
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (pivot : Fin (n-1))

/-- The enlarged original equation in the product-hemisphere coordinates,
keeping the original polynomial, energy radii and held frame. -/
def spherePolynomialEquation (fr : Fr) (p : Par×Model) : FC :=
  let k : Mark := normalizedMarkLift (n := n) basis pivot p.2
  Read fr k.1 k.2 (energyHemisphereFamily R a.val p.1.1)+Offset fr k.1 k.2 p.1.2

local notation "Eqn" => spherePolynomialEquation (n := n) (M := M) (f := f) (lo := lo) (hi := hi) D raw z sf ds x s c b R a basis pivot

private theorem original_mark_read_smooth (fr : Fr) (U : Set Host)
    (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U) (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (u : Pol) :
    let foot (k : Mark) := yAt k.1
    ContDiffOn ℝ ∞ (fun k : Mark => Read fr k.1 k.2 a.val+Offset fr k.1 k.2 u) (foot ⁻¹' U) := by
  intro foot
  have hF : ContDiff ℝ ∞ foot := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  exact (originalNominatedRead_smooth (f := f) D raw z sf ds x s b (foot ⁻¹' U)
    (Prod.fst : Mark → Ang) (Prod.snd : Mark → Nrm x) fr (fun _ => a.val) contDiff_fst.contDiffOn contDiff_snd.contDiffOn
    contDiffOn_const (fun i => (sr i).comp hF.contDiffOn (mapsTo_preimage _ _))).add
      (originalNominatedOffset_smooth (f := f) x s c b (foot ⁻¹' U)
        (Prod.fst : Mark → Ang) (Prod.snd : Mark → Nrm x) (fun _ => u) fr contDiff_fst.contDiffOn contDiff_snd.contDiffOn
        contDiffOn_const (fun i => (hs i).comp hF.contDiffOn (mapsTo_preimage _ _)))

theorem spherePolynomialEquation_smooth (hR : ∀ i,0<R i) (fr : Fr) (U : Set Host)
    (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U) (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) :
    let foot (p : Par×Model) := yAt p.2.1
    ContDiffOn ℝ ∞ (Eqn fr) (foot ⁻¹' U) := by
  intro foot
  let angle (p : Par×Model) : Ang := p.2.1
  let left (p : Par×Model) : Nrm x := chartLeft basis pivot p.2.2
  let energy (p : Par×Model) : HostCoeffs := energyHemisphereFamily R a.val p.1.1
  let polynomial (p : Par×Model) : Pol := p.1.2
  have hθ : ContDiff ℝ ∞ angle := contDiff_fst.comp contDiff_snd
  have hl : ContDiff ℝ ∞ left := (chartLeft_smooth basis pivot).comp (contDiff_snd.comp contDiff_snd)
  have hF : ContDiff ℝ ∞ foot := contDiff_const.prodMk (hθ.prodMk contDiff_const)
  have ha : ContDiff ℝ ∞ energy := (energyHemisphere_smooth R hR a.val).comp (contDiff_fst.comp contDiff_fst)
  have hp : ContDiff ℝ ∞ polynomial := contDiff_snd.comp contDiff_fst
  exact (originalNominatedRead_smooth (f := f) D raw z sf ds x s b (foot ⁻¹' U) angle left fr energy
    hθ.contDiffOn hl.contDiffOn ha.contDiffOn
    (fun i => (sr i).comp hF.contDiffOn (mapsTo_preimage _ _))).add
    (originalNominatedOffset_smooth (f := f) x s c b (foot ⁻¹' U) angle left polynomial fr
      hθ.contDiffOn hl.contDiffOn hp.contDiffOn (fun i => (hs i).comp hF.contDiffOn (mapsTo_preimage _ _)))

theorem physical_mark_injective (hR : ∀ i,0<R i)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧ Submodule.span ℝ (range fun i => fr i y)=
      (nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (k : Model) (u : Pol) (mem : yAt k.1∈U)
    (root : Root k.1 (chartLeft basis pivot k.2) u a.val)
    (simple : ∀ «ω» dl,Dir k.1 «ω» (chartLeft basis pivot k.2) dl u a.val →
      «ω»=0 ∧ dl∈Submodule.span ℝ {chartLeft basis pivot k.2}) :
    Injective (fderiv ℝ (fun q => Eqn fr ((0,u),q)) k) := by
  let v : Mark := normalizedMarkLift (n := n) basis pivot k
  let F (q : Mark) : FC := Read fr q.1 q.2 a.val + Offset fr q.1 q.2 u
  let B : Mark →L[ℝ] FC := fderiv ℝ F v
  let foot (p : Mark) : Host := yAt p.1
  have cFoot : Continuous foot := continuous_const.prodMk (continuous_fst.prodMk continuous_const)
  have hf' : ContDiffAt ℝ ∞ F v := (original_mark_read_smooth (f := f) D raw z sf ds x s c b R a fr U hs sr u).contDiffAt
    ((hU.preimage cFoot).mem_nhds (show v∈foot ⁻¹' U from mem))
  have dF : HasFDerivAt F B v := (hf'.differentiableAt (by simp)).hasFDerivAt
  have small : B.toLinearMap.ker≤Submodule.span ℝ {(0,chartLeft basis pivot k.2)} := by
    intro dv hd
    let ray (t : ℝ) : Mark := v+t•dv
    have path : HasDerivAt ray dv 0 := by
      change HasDerivAt (fun t : ℝ => (v.1 + t • dv.1, v.2 + t • dv.2)) (dv.1, dv.2) 0
      apply HasDerivAt.prodMk
      · apply hasDerivAt_pi.mpr
        intro j
        change HasDerivAt (fun t : ℝ => v.1 j + t • dv.1 j) (dv.1 j) 0
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (dv.1 j)).const_add (v.1 j)
      · simpa only [id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const dv.2).const_add v.2
    have at0 : HasFDerivAt F B (ray 0) := by simpa only [ray,zero_smul,add_zero] using dF
    have along : HasDerivAt (fun t : ℝ => F (ray t)) (B dv) 0 := at0.comp_hasDerivAt 0 path
    have direct := original_frame_mixed_ray (f := f) D raw z sf ds x s c b fr U hU hs sr
      v.1 dv.1 v.2 dv.2 mem a.val u
    have read : B dv=originalMixedRead D raw z sf ds x s b fr v.1 dv.1 v.2 dv.2 a.val+
        originalMixedOffset x s c b fr v.1 dv.1 v.2 dv.2 u := along.unique direct
    have zero : B dv=0 := hd
    have dir := (originalNominatedDirection_iff (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol
      fr U hU hs ker sr v.1 dv.1 v.2 dv.2 mem a.val u root).mpr (read.symm.trans zero)
    obtain ⟨ang,rad⟩ := simple dv.1 dv.2 dir
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp rad
    refine Submodule.mem_span_singleton.mpr ⟨t,Prod.ext ?_ ht⟩
    change t • (0 : Ang) = dv.1
    rw [ang,smul_zero]
  have eqn : (fun q => Eqn fr ((0,u),q))=F ∘ normalizedMarkLift (n := n) basis pivot := by
    funext q
    change Read fr _ _ (energyHemisphereFamily R a.val 0)+Offset fr _ _ u=_
    rw [energyHemisphere_zero R hR] <;> rfl
  rw [eqn,(dF.comp k ((normalizedMarkLift_smooth (n := n) basis pivot).differentiable (by simp) k).hasFDerivAt).fderiv]
  exact normalizedMarkLift_of_ker_le_radial (n := n) basis pivot k B small

/-- The full independent matrix-sphere and added-polynomial parameter
have a single local normal system at each simple root. Freezing the
polynomial gives the same marked graph and a surjective derivative to
the same normal target. At u=0 this is the original small inclusion. -/
theorem physical_sphere_polynomial_normal_with_frame (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (rank : ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range)
    (u : Pol) (k : Model) (root : Root k.1 (chartLeft basis pivot k.2) u a.val)
    (simple : ∀ «ω» dl,Dir k.1 «ω» (chartLeft basis pivot k.2) dl u a.val →
      «ω»=0 ∧ dl∈Submodule.span ℝ {chartLeft basis pivot k.2}) :
    ∃ (fr : Fr) (G : RegularProjectionGerm (Eqn fr) (0,u) k) (O : Set Par),
      (∃ U : Set Host, IsOpen U ∧ yAt k.1∈U ∧ (∀ j,ContDiffOn ℝ ∞ (fr j) U) ∧
        (∀ y∈U,LinearIndependent ℝ (fun j => fr j y) ∧
          Submodule.span ℝ (range fun j => fr j y)=(nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker) ∧
        (∀ i,ContDiffOn ℝ ∞ (Row fr i) U)) ∧
      IsOpen O ∧ (0,u)∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧ (∀ q∈O,Surjective (fderiv ℝ G.residual q)) ∧
      (∀ᶠ q : Par×Model in 𝓝 ((0,u),k),Root q.2.1 (chartLeft basis pivot q.2.2) q.1.2
          (energyHemisphereFamily R a.val q.1.1) ↔ q.2=G.mark q.1 ∧ G.residual q.1=0) ∧
      (∀ᶠ q in 𝓝 (0,u),Root (G.mark q).1 (chartLeft basis pivot (G.mark q).2) q.2
          (energyHemisphereFamily R a.val q.1) ↔ G.residual q=0) ∧
      Surjective (fderiv ℝ (fun v : Tg => G.residual (v,u)) 0) ∧
      fderiv ℝ (fun v : Tg => G.residual (v,u)) 0 =
        G.normal_read.comp (fderiv ℝ (fun v : Tg => Eqn fr ((v,u),k)) 0) := by
  have localFrame := frames x x (mem_extChartAt_source (I := I₀) x) k.1 s
  let U : Set Host := localFrame.choose
  have hU : IsOpen U := localFrame.choose_spec.1
  have mem : yAt k.1 ∈ U := localFrame.choose_spec.2.1
  have atU := localFrame.choose_spec.2.2.2
  let fr : Fr := atU.choose
  have hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U := atU.choose_spec.1
  have ker := atU.choose_spec.2.1
  have sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U := atU.choose_spec.2.2.1
  have span := atU.choose_spec.2.2.2.2.1
  let S : Par×Model → FC := Eqn fr
  let B (p : Par×Model) : Host := yAt p.2.1
  have smB : Continuous B := continuous_const.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have op : IsOpen (B ⁻¹' U) := hU.preimage smB
  have smooth : ContDiffOn ℝ ∞ S (B ⁻¹' U) := spherePolynomialEquation_smooth (f := f) D raw z sf ds x s c b
    R a basis pivot hR fr U hs sr
  have baseSm := smooth.contDiffAt (op.mem_nhds (show ((0,u),k)∈B ⁻¹' U from mem))
  have valid : ∀ᶠ q : Par×Model in 𝓝 ((0,u),k),q∈B ⁻¹' U := op.mem_nhds mem
  have mixed : Injective (fderiv ℝ (fun v => S ((0,u),v)) k) :=
    physical_mark_injective (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pivot hR hf hsol
      fr U hU hs ker sr k u mem root simple
  let row (i : OldLine n) : Module.Dual ℝ FC := (Row fr i (yAt k.1)).toLinearMap
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,Fintype.card_sum,Fintype.card_fin]
    omega
  have fixed : Surjective (fderiv ℝ (fun v : Tg => S ((v,u),k)) 0) :=
    energyProduct_read_onto R hR a row (chartLeft basis pivot k.2) (chartLeft_ne basis pivot k.2)
      (integerEnergyValue z.oldRows (AngleLift k.1)) (angular_column_nonzero z.oldRows (AngleLift k.1))
      (Offset fr k.1 (chartLeft basis pivot k.2) u) (fun v h => detect_of_span row Finset.univ
        (span _ count) v (fun i => h i.val)) rank
  have full : Surjective (fderiv ℝ (fun q : Par => S (q,k)) (0,u)) :=
    full_derivative_onto_of_fixed S (0 : Tg) u k baseSm fixed
  have seen (q : Par×Model) (hq : q∈B ⁻¹' U) :
      S q=0 ↔ Root q.2.1 (chartLeft basis pivot q.2.2) q.1.2 (energyHemisphereFamily R a.val q.1.1) :=
    root_frame_iff (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr _ _ _ _ (ker _ hq).2
  have zero : S ((0,u),k)=0 := (seen _ mem).mpr (by simpa only [energyHemisphere_zero R hR] using root)
  obtain ⟨G⟩ := regularProjectionGerm S (0,u) k zero baseSm full mixed
  obtain ⟨O,hO,ctr,markO,resO,all⟩ := G.uniform_if (valid.mono fun q hq => smooth.contDiffAt (op.mem_nhds hq))
  have restricted := G.fixed_parameter baseSm fixed
  have norm := restricted.1
  have small := restricted.2.1
  have lifted : Tendsto (fun q => (q,G.mark q)) (𝓝 (0,u)) (𝓝 ((0,u),k)) := by
    have h : ContinuousAt (fun q : Par => (q,G.mark q)) (0,u) := continuousAt_id.prodMk G.mark_smooth.continuousAt
    simpa only [G.mark_at] using h.tendsto
  refine ⟨fr,G,O,⟨U,hU,mem,hs,ker,sr⟩,hO,ctr,markO,resO,?_,all,?_,?_,small,norm⟩
  · have size := G.normal_dimension
    rw [projector_model_dimension,Module.finrank_fin_fun] at size
    omega
  · filter_upwards [valid,G.graph] with q hq hit
    exact (seen q hq).symm.trans hit
  · filter_upwards [lifted valid,G.section] with q hq hit
    exact (seen _ hq).symm.trans hit

theorem physical_sphere_polynomial_normal (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (rank : ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range)
    (u : Pol) (k : Model) (root : Root k.1 (chartLeft basis pivot k.2) u a.val)
    (simple : ∀ «ω» dl,Dir k.1 «ω» (chartLeft basis pivot k.2) dl u a.val →
      «ω»=0 ∧ dl∈Submodule.span ℝ {chartLeft basis pivot k.2}) :
    ∃ (fr : Fr) (G : RegularProjectionGerm (Eqn fr) (0,u) k) (O : Set Par),
      IsOpen O ∧ (0,u)∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧ (∀ q∈O,Surjective (fderiv ℝ G.residual q)) ∧
      (∀ᶠ q : Par×Model in 𝓝 ((0,u),k),Root q.2.1 (chartLeft basis pivot q.2.2) q.1.2
          (energyHemisphereFamily R a.val q.1.1) ↔ q.2=G.mark q.1 ∧ G.residual q.1=0) ∧
      (∀ᶠ q in 𝓝 (0,u),Root (G.mark q).1 (chartLeft basis pivot (G.mark q).2) q.2
          (energyHemisphereFamily R a.val q.1) ↔ G.residual q=0) ∧
      Surjective (fderiv ℝ (fun v : Tg => G.residual (v,u)) 0) ∧
      fderiv ℝ (fun v : Tg => G.residual (v,u)) 0 =
        G.normal_read.comp (fderiv ℝ (fun v : Tg => Eqn fr ((v,u),k)) 0) := by
  have result := physical_sphere_polynomial_normal_with_frame (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pivot
    metric hn κ frames hR hf hsol rank u k root simple
  exact ⟨result.choose,result.choose_spec.choose,result.choose_spec.choose_spec.choose,
    result.choose_spec.choose_spec.choose_spec.2⟩

#print axioms RegularProjectionGerm.fixed_parameter
#print axioms spherePolynomialEquation
#print axioms spherePolynomialEquation_smooth
#print axioms physical_mark_injective
#print axioms physical_sphere_polynomial_normal_with_frame
#print axioms physical_sphere_polynomial_normal
end Equatorial
end CriticalEmbedding.Coefficients.FlagStarRows

