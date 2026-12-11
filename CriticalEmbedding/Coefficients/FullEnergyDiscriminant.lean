import CriticalEmbedding.Coefficients.PhysicalSpherePolynomialSlice

/-! The actual projector graph and the full all-mark discriminant for
the prescribed product of energy spheres and finite real polynomials. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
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
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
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
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x, v, s.val) : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

variable (R : OldLine n → ℝ)
  (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
local notation "Tg" => EnergyTangentProduct a.val
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (pivot : Fin (n-1))

local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "Eqn" => spherePolynomialEquation D raw z sf ds x s c b R a basis pivot

/-- The equation in the record itself reads every original held stress.
No sign or angular lift enters this definition. -/
def fullEnergyMarkedRoot (B : HostCoeffs) (u : Pol) (q : Marks) : Prop :=
  ∀ Q∈K q.val.1,q.val.2.1 (originalFourierResidual (I := I₀) (M := M) (n := n) D raw z sf ds x
    (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) q.val.1 Q+angularPolynomialValue c u q.val.1 Q)=0

local notation "AtMark" => fullEnergyMarkedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

theorem fullEnergyMarkedRoot_left (B : HostCoeffs) (u : Pol) (v : Ang) (l : Nrm x) (hl : l≠0) :
    AtMark B u (leftRecord z.oldRows (AngleLift v) l hl) ↔ Root v l u B := by
  constructor
  · intro h Q hQ
    let S : Nrm x := originalFourierResidual (I := I₀) (M := M) (n := n) D raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) (AngleLift v) Q+
      angularPolynomialValue c u (AngleLift v) Q
    have eq : lineMap l S=0 := h Q hQ
    have same := lineMap_preserves_height l S hl
    rw [eq,inner_zero_right] at same
    exact same.symm
  · intro h Q hQ
    let S : Nrm x := originalFourierResidual (I := I₀) (M := M) (n := n) D raw z sf ds x
      (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) (AngleLift v) Q+
      angularPolynomialValue c u (AngleLift v) Q
    have van : inner ℝ l S = 0 := h Q hQ
    change lineMap l S = 0
    rw [lineMap_apply,van,zero_div,zero_smul]

def fullEnergyRootGraph : Set (Par×Marks) :=
  {y | AtMark (energyHemisphereFamily R a.val y.1.1) y.1.2 y.2}

local notation "Graph" => fullEnergyRootGraph (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a

theorem fullEnergy_graph_chart (p : Par) (v : Model) :
    (p,chartMark z.oldRows basis pivot v)∈Graph ↔ Root v.1 (chartLeft basis pivot v.2) p.2
      (energyHemisphereFamily R a.val p.1) :=
  fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ _ _ (chartLeft_ne basis pivot v.2)

include basis in
/-- The original marked graph is closed without cutting down the
polynomial coefficients or imposing rank on points of its closure. -/
theorem fullEnergyRootGraph_closed (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) : IsClosed Graph := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p,mark⟩ outside
  obtain ⟨idx,his⟩ := originalProjectorChart_covers z.oldRows basis mark
  let e := originalProjectorChart z.oldRows basis idx
  let k := e.symm mark
  have here : e k=mark := e.right_inv his
  obtain ⟨U,hU,mem,_,fr,hs,ker,sr,_,_,_,_,_⟩ := frames x x (mem_extChartAt_source (I := I₀) x) k.1 s
  let S : Par×Model → FC := spherePolynomialEquation (f := f) D raw z sf ds x s c b R a basis idx.pivot fr
  let foot (t : Par×Model) := yAt t.2.1
  have openFoot : IsOpen (foot ⁻¹' U) := hU.preimage (continuous_const.prodMk
    ((continuous_fst.comp continuous_snd).prodMk continuous_const))
  have sm : ContDiffOn ℝ ∞ S (foot ⁻¹' U) := spherePolynomialEquation_smooth D raw z sf ds x s c b
    R a basis idx.pivot hR fr U hs sr
  have eq (q : Par×Model) (hq : foot q∈U) : (q.1,e q.2)∈Graph ↔ S q=0 :=
    (fullEnergy_graph_chart D raw z m ρ sf θ d ds δ C code ε x s c R a basis idx.pivot _ _).trans
      (root_frame_iff (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b
        hf hsol fr _ _ _ _ (ker _ hq).2).symm
  have nz : S (p,k)≠0 := by
    intro hz
    have pre : (p,e k) ∈ Graph := (eq (p,k) mem).mpr hz
    rw [here] at pre
    exact outside pre
  have «near» : ∀ᶠ q in 𝓝 (p,k),foot q∈U ∧ S q≠0 :=
    by
      have atFoot : (p,k) ∈ foot ⁻¹' U := mem
      have withinFoot : ∀ᶠ q in 𝓝 (p,k), foot q ∈ U := openFoot.mem_nhds atFoot
      have stays : ∀ᶠ q in 𝓝 (p,k), S q ≠ 0 :=
        (sm.contDiffAt (openFoot.mem_nhds atFoot)).continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds (show S (p,k) ∈ ({0} : Set FC)ᶜ from nz))
      exact withinFoot.and stays
  have inverseChart : ContinuousAt (fun q : Par×Marks => e.symm q.2) (p,mark) :=
    ContinuousAt.comp (f := fun q : Par×Marks => q.2) (g := fun m : Marks => e.symm m) (x := (p,mark))
      (e.symm.continuousAt his) continuous_snd.continuousAt
  have lift : ContinuousAt (fun q : Par×Marks => (q.1,e.symm q.2)) (p,mark) :=
    continuous_fst.continuousAt.prodMk inverseChart
  have inside : ∀ᶠ q : Par×Marks in 𝓝 (p,mark),q.2∈e.target :=
    continuous_snd.continuousAt (e.open_target.mem_nhds his)
  filter_upwards [lift.tendsto «near»,inside] with q hq he
  intro hit
  apply hq.2
  exact (eq (q.1,e.symm q.2) hq.1).mp (by rw [e.right_inv he]; exact hit)

local notation "Exceptional" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
  (ContinuousLinearMap.id ℝ Pol)

/-- The exceptional set defined by the counted diagrams supplies all
three hypotheses for regular projection on these exact energy spheres. -/
theorem not_exceptional_energy (u : Pol) (remaining : (a.val,u)∉Exceptional) :
    allFourRankThree a.val ∧
    ∀ v l,l≠0 → Root v l u a.val →
      (∀ w l',l'≠0 → Root w l' u a.val → AngleLift v=AngleLift w ∧
        Submodule.span ℝ {l}=Submodule.span ℝ {l'}) ∧
      (∀ «ω» dl,Dir v «ω» l dl u a.val → «ω»=0 ∧ dl∈Submodule.span ℝ {l}) := by
  have energy (i) : ‖a.val i‖^2=(R i)^2 := congrArg (fun t : ℝ => t^2) (a.property i)
  constructor
  · intro i
    by_contra! low
    have deficient : Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range ≤ 2 := by
      omega
    exact remaining ⟨energy,Or.inl ⟨energy,i,deficient⟩⟩
  · intro v l hl root
    constructor
    · intro w l' h' second
      by_contra! bad
      have dis : AngleLift v≠AngleLift w ∨ Submodule.span ℝ {l}≠Submodule.span ℝ {l'} := by tauto
      exact remaining ⟨energy,Or.inr ⟨v,l,hl,root,Or.inl ⟨w,l',h',second,dis⟩⟩⟩
    · intro «ω» dl dir
      by_contra! bad
      have dis : «ω»≠0 ∨ dl∉Submodule.span ℝ {l} := by tauto
      exact remaining ⟨energy,Or.inr ⟨v,l,hl,root,Or.inr ⟨«ω»,dl,dir,dis⟩⟩⟩

/-- The actual enlarged map on the held kernel at an original angle.
Specializing the polynomial to zero recovers the small four-column map. -/
def fullEnergyCompression (B : HostCoeffs) (u : Pol) (angle : Angles) :
    K angle →ₗ[ℝ] Nrm x :=
  (originalFourierResidual (I := I₀) (M := M) (n := n) D raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) angle+
    (angularPolynomialValue c u angle).toLinearMap).domRestrict (K angle)

local notation "compAt" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

include basis in
theorem fullEnergy_failure_iff (B : HostCoeffs) (u : Pol) :
    (∃ mark : Marks,AtMark B u mark) ↔ ∃ angle : Angles,¬Surjective (compAt B u angle) := by
  constructor
  · rintro ⟨m',hm⟩
    obtain ⟨idx,hidx⟩ := originalProjectorChart_covers z.oldRows basis m'
    let e := originalProjectorChart z.oldRows basis idx
    let k := e.symm m'
    have hk : AtMark B u (e k) := by
      rw [show e k = m' from e.right_inv hidx]
      exact hm
    let l := chartLeft basis idx.pivot k.2
    have hl : l≠0 := chartLeft_ne basis idx.pivot k.2
    have hit := (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c B u k.1 l hl).mp hk
    refine ⟨AngleLift k.1,?_⟩
    intro onto
    obtain ⟨Q,hQ⟩ := onto l
    have z₀ : inner ℝ l (compAt B u (AngleLift k.1) Q)=0 := hit Q.val Q.property
    rw [hQ] at z₀
    exact (real_inner_self_pos.mpr hl).ne' z₀
  · rintro ⟨angle,miss⟩
    let F : K angle →ₗ[ℝ] Nrm x := compAt B u angle
    let L : Submodule ℝ (Nrm x) := F.range
    obtain ⟨y,hy⟩ : ∃ y : Nrm x,y∉L := by by_contra! all; exact miss (fun k => all k)
    let l : Nrm x := y-L.starProjection y
    have live : l≠0 := fun h => hy (L.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
    have orth : l∈Lᗮ := Submodule.sub_starProjection_mem_orthogonal («K» := L) y
    let v : Ang := fun i => (angle i).toReal
    have ang : AngleLift v=angle := funext fun i => Real.Angle.coe_toReal _
    refine ⟨leftRecord z.oldRows (AngleLift v) l live,
      (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c B u v l live).mpr ?_⟩
    change ∀ (Q : Old x) (hQ : Q∈K (AngleLift v)),
      inner ℝ l (compAt B u (AngleLift v) ⟨Q,hQ⟩) = 0
    rw [ang]
    intro Q hQ
    exact (L.mem_orthogonal' l).mp orth (F ⟨Q,hQ⟩) ⟨⟨Q,hQ⟩,rfl⟩

private theorem normalized_same_record (v w : Ang) (l l' : Nrm x) (hl : l≠0) (hl' : l'≠0)
    (angle : AngleLift v=AngleLift w) (sp : Submodule.span ℝ {l}=Submodule.span ℝ {l'}) :
    leftRecord z.oldRows (AngleLift v) l hl=leftRecord z.oldRows (AngleLift w) l' hl' := by
  have mem : l'∈Submodule.span ℝ {l} := by rw [sp]; exact Submodule.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
  have live : t≠0 := by intro zero; exact hl' (by rw [← ht,zero,zero_smul])
  apply Subtype.ext
  change record z.oldRows (AngleLift v) l=record z.oldRows (AngleLift w) l'
  rw [angle,←ht,record_scale_left x z.oldRows w t live l hl]

include basis in
/-- Over each parameter outside the counted exceptional set, every
original marked root is represented by the same concrete projector. -/
theorem fullEnergy_root_singleton (u : Pol) (remaining : (a.val,u)∉Exceptional) (mark : Marks) (hit : AtMark a.val u mark) :
    ∀ mark' : Marks,AtMark a.val u mark' → mark'=mark := by
  obtain ⟨d₀,h₀⟩ := originalProjectorChart_covers z.oldRows basis mark
  let e := originalProjectorChart z.oldRows basis d₀
  let k := e.symm mark
  let l := chartLeft basis d₀.pivot k.2
  have hl : l≠0 := chartLeft_ne basis d₀.pivot k.2
  have at₀ := (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c a.val u k.1 l hl).mp
    (show AtMark a.val u (e k) by
      rw [show e k = mark from e.right_inv h₀]
      exact hit)
  have uni := ((not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R a u remaining).2 k.1 l hl at₀).1
  intro mark' hit'
  obtain ⟨d₁,h₁⟩ := originalProjectorChart_covers z.oldRows basis mark'
  let e' := originalProjectorChart z.oldRows basis d₁
  let k' := e'.symm mark'
  let l' := chartLeft basis d₁.pivot k'.2
  have hl' : l'≠0 := chartLeft_ne basis d₁.pivot k'.2
  have at₁ := (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c a.val u k'.1 l' hl').mp
    (show AtMark a.val u (e' k') by
      rw [show e' k' = mark' from e'.right_inv h₁]
      exact hit')
  obtain ⟨angles,lines⟩ := uni k'.1 l' hl' at₁
  exact (e'.right_inv h₁).symm.trans ((normalized_same_record z x k.1 k'.1 l l' hl hl' angles lines).symm.trans (e.right_inv h₀))

/-- A residual on a product and its fixed-parameter restriction have
compatible normal readings on a single open neighbourhood. -/
private theorem pairedResidualCharts {X T Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (u : T) (F : X × T → Y) (Ω : Set (X × T)) (bad uniqueAt : X × T → Prop)
    (op : IsOpen Ω) (mem : (0,u) ∈ Ω) (sm : ContDiffOn ℝ ∞ F Ω) (zero : F (0,u) = 0)
    (onto : Surjective (fderiv ℝ F (0,u)))
    (slice : Surjective (fderiv ℝ (fun t : X => F (t,u)) 0))
    (localLaw : ∀ᶠ p in 𝓝 ((0,u) : X × T), (bad p ↔ F p = 0) ∧ uniqueAt p) :
    ∃ (O : Set (X × T)) (big : ClosedIncidence.ResidualCoordinates F (0,u) O)
        (small : ClosedIncidence.ResidualCoordinates (fun t : X => F (t,u)) 0 ((fun t => (t,u)) ⁻¹' O)),
      O ⊆ Ω ∧ IsOpen O ∧ (0,u) ∈ O ∧
      (∀ p ∈ O, (bad p ↔ F p = 0) ∧ uniqueAt p) ∧
      (∀ t : X, (small.chart t).2 = (big.chart (t,u)).2) ∧
      (∀ p ∈ big.chart.source, bad p ↔ (big.chart p).2 = 0) ∧
      (∀ t ∈ small.chart.source, bad (t,u) ↔ (small.chart t).2 = 0) := by
  obtain ⟨U,good,openU,memU⟩ := mem_nhds_iff.mp localLaw
  let O := Ω ∩ U
  have opO : IsOpen O := op.inter openU
  have inO : (0,u) ∈ O := ⟨mem,memU⟩
  let incl (t : X) := (t,u)
  have incSm : ContDiff ℝ ∞ incl := contDiff_id.prodMk contDiff_const
  have openSmall : IsOpen (incl ⁻¹' O) := opO.preimage incSm.continuous
  have fs : ContDiffOn ℝ ∞ F O := sm.mono inter_subset_left
  have ss : ContDiffOn ℝ ∞ (fun t : X => F (t,u)) (incl ⁻¹' O) :=
    fs.comp incSm.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨big⟩ := ClosedIncidence.residualCoordinates F (0,u) O opO inO fs zero onto
  obtain ⟨small⟩ := ClosedIncidence.residualCoordinates (fun t : X => F (t,u)) 0 (incl ⁻¹' O)
    openSmall inO ss zero slice
  have law (p : X × T) (hp : p ∈ O) : (bad p ↔ F p = 0) ∧ uniqueAt p := good hp.2
  refine ⟨O,big,small,inter_subset_left,opO,inO,law,?_,?_,?_⟩
  · exact fun t => (small.normal_coordinate t).trans (big.normal_coordinate (t,u)).symm
  · intro p hp
    rw [big.normal_coordinate]
    exact (law p (big.source_le hp)).1
  · intro t ht
    rw [small.normal_coordinate]
    exact (law (t,u) (small.source_le ht)).1

set_option maxHeartbeats 2000000 in
/-- At every actual discriminant point remaining after deleting the
counted exceptional locus, the full sphere-polynomial system and its
fixed-polynomial slice share the same normal coordinates. With u=0
these are the small and large spaces of the comparison. -/
theorem full_energy_discriminant_slice_with_frame (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (u : Pol) (remaining : (a.val,u)∉Exceptional)
    (mark : Marks) (hit : AtMark a.val u mark) :
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (idx : ProjectorChartIndex n (n-1) (Nrm x))
        (k : Model) (fr : Fr)
        (G : RegularProjectionGerm (spherePolynomialEquation (f := f) D raw z sf ds x s c b R a basis idx.pivot fr) (0,u) k)
        (O : Set Par) (big : ClosedIncidence.ResidualCoordinates G.residual (0,u) O)
        (small : ClosedIncidence.ResidualCoordinates (fun t : Tg => G.residual (t,u)) 0 ((fun t => (t,u)) ⁻¹' O)),
      k∈(originalProjectorChart z.oldRows basis idx).source ∧
      (∃ U : Set Host,IsOpen U ∧ yAt k.1∈U ∧ (∀ j,ContDiffOn ℝ ∞ (fr j) U) ∧
        (∀ y∈U,LinearIndependent ℝ (fun j => fr j y) ∧
          Submodule.span ℝ (range fun j => fr j y)=(nativeIntegerHeldChart (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker) ∧
        (∀ i,ContDiffOn ℝ ∞ (Row fr i) U)) ∧
      IsOpen O ∧ (0,u)∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧ chartMark z.oldRows basis idx.pivot (G.mark (0,u))=mark ∧
      (∀ p∈O,((∃ angle : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val p.1) p.2 angle)) ↔ G.residual p=0) ∧
        ∀ k' : Marks,(p,k')∈Graph → k'=chartMark z.oldRows basis idx.pivot (G.mark p)) ∧
      (∀ t : Tg,(small.chart t).2=(big.chart (t,u)).2) ∧
      (∀ p∈big.chart.source,((∃ angle : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val p.1) p.2 angle)) ↔
        (big.chart p).2=0)) ∧
      (∀ t∈small.chart.source,((∃ angle : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val t) u angle)) ↔
        (small.chart t).2=0)) := by
  have dim := referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x hiRef
  let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
  refine ⟨basis,?_⟩
  refine Exists.elim (originalProjectorChart_covers z.oldRows basis mark) ?_
  intro idx hidx
  refine ⟨idx,?_⟩
  let e := originalProjectorChart z.oldRows basis idx
  let k := e.symm mark
  let l := chartLeft basis idx.pivot k.2
  have hl : l≠0 := chartLeft_ne basis idx.pivot k.2
  have root := (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c a.val u k.1 l hl).mp
    (show AtMark a.val u (e k) by
      rw [show e k = mark from e.right_inv hidx]
      exact hit)
  have regular := not_exceptional_energy (f := f) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c R a u remaining
  have framed := physical_sphere_polynomial_normal_with_frame (f := f) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R a basis idx.pivot metric
    hn κ frames hR hf hsol regular.1 u k root (regular.2 k.1 l hl root).2
  refine Exists.elim framed ?_
  intro fr germs
  refine Exists.elim germs ?_
  intro G domains
  refine ⟨k,fr,G,?_⟩
  refine Exists.elim domains ?_
  intro Ω data
  have frameData := data.1
  have openΩ : IsOpen Ω := data.2.1
  have memΩ : (0,u) ∈ Ω := data.2.2.1
  have sM : ContDiffOn ℝ ∞ G.mark Ω := data.2.2.2.1
  have sF : ContDiffOn ℝ ∞ G.residual Ω := data.2.2.2.2.1
  have tailData := data.2.2.2.2.2
  have size := tailData.1
  have epi := tailData.2.1
  have graph := tailData.2.2.1
  have sec := tailData.2.2.2.1
  have smallOnto := tailData.2.2.2.2.1
  have chartEq := fullEnergy_graph_chart D raw z m ρ sf θ d ds δ C code ε x s c R a basis idx.pivot
  have only (mark' : Marks) (h : ((0,u),mark')∈Graph) : mark'=mark := by
    apply fullEnergy_root_singleton D raw z m ρ sf θ d ds δ C code ε x s c R a basis u remaining mark hit
    simpa only [fullEnergyRootGraph,Set.mem_setOf_eq,energyHemisphere_zero R hR] using h
  have descent := ClosedIncidence.descend_projected_germ Graph
    (fullEnergyRootGraph_closed D raw z m ρ sf θ d ds δ C code ε x s c b R a basis metric κ frames hR hf hsol)
    (0,u) mark only e hidx G.mark G.residual (graph.mono fun q h => (chartEq q.1 q.2).trans h)
    (sec.mono fun p h => (chartEq p _).trans h)
  let bad (p : Par) := ∃ angle : Angles,
    ¬Surjective (compAt (energyHemisphereFamily R a.val p.1) p.2 angle)
  let uniqueAt (p : Par) := ∀ q : Marks, (p,q) ∈ Graph → q = e (G.mark p)
  have localLaw : ∀ᶠ p in 𝓝 ((0,u) : Par), (bad p ↔ G.residual p = 0) ∧ uniqueAt p := by
    filter_upwards [descent] with p hp
    exact ⟨(fullEnergy_failure_iff D raw z m ρ sf θ d ds δ C code ε x s c basis
      (energyHemisphereFamily R a.val p.1) p.2).symm.trans hp.1,hp.2⟩
  have paired := pairedResidualCharts u G.residual Ω bad uniqueAt openΩ memΩ sF
    G.residual_at (epi _ memΩ) smallOnto localLaw
  refine Exists.elim paired ?_
  intro O ambient
  refine Exists.elim ambient ?_
  intro big slices
  refine Exists.elim slices ?_
  intro small facts
  have named : e (G.mark (0,u)) = mark := (congrArg e G.mark_at).trans (e.right_inv hidx)
  exact ⟨O,big,small,e.map_target hidx,frameData,facts.2.1,facts.2.2.1,
    sM.mono facts.1,sF.mono facts.1,size,named,facts.2.2.2⟩

set_option maxHeartbeats 1250000 in
theorem full_energy_discriminant_slice (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (u : Pol) (remaining : (a.val,u)∉Exceptional)
    (mark : Marks) (hit : AtMark a.val u mark) :
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (idx : ProjectorChartIndex n (n-1) (Nrm x))
        (read : FC →L[ℝ] Model) (m₀ : Par → Model) (F : Par → read.toLinearMap.ker) (O : Set Par)
        (big : ClosedIncidence.ResidualCoordinates F (0,u) O)
        (small : ClosedIncidence.ResidualCoordinates (fun t : Tg => F (t,u)) 0 ((fun t => (t,u)) ⁻¹' O)),
      IsOpen O ∧ (0,u)∈O ∧ ContDiffOn ℝ ∞ m₀ O ∧ ContDiffOn ℝ ∞ F O ∧
      Module.finrank ℝ read.toLinearMap.ker=n+1-n/20 ∧ chartMark z.oldRows basis idx.pivot (m₀ (0,u))=mark ∧
      (∀ p∈O,((∃ angle : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val p.1) p.2 angle)) ↔ F p=0) ∧
        ∀ k' : Marks,(p,k')∈Graph → k'=chartMark z.oldRows basis idx.pivot (m₀ p)) ∧
      (∀ t : Tg,(small.chart t).2=(big.chart (t,u)).2) ∧
      (∀ p∈big.chart.source,((∃ angle : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val p.1) p.2 angle)) ↔
        (big.chart p).2=0)) ∧
      (∀ t∈small.chart.source,((∃ angle : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val t) u angle)) ↔
        (small.chart t).2=0)) := by
  have framed := full_energy_discriminant_slice_with_frame (f := f) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R a metric hn hiRef κ frames hR hf hsol u remaining mark hit
  refine Exists.elim framed ?_
  intro basis indices
  refine Exists.elim indices ?_
  intro idx marks
  refine Exists.elim marks ?_
  intro k framesAt
  refine Exists.elim framesAt ?_
  intro fr germs
  refine Exists.elim germs ?_
  intro G domains
  refine Exists.elim domains ?_
  intro O ambient
  refine Exists.elim ambient ?_
  intro big slices
  refine Exists.elim slices ?_
  intro small data
  exact ⟨basis,idx,G.read,G.mark,G.residual,O,big,small,data.2.2⟩

#print axioms fullEnergyMarkedRoot
#print axioms fullEnergyMarkedRoot_left
#print axioms fullEnergyRootGraph
#print axioms fullEnergy_graph_chart
#print axioms fullEnergyRootGraph_closed
#print axioms not_exceptional_energy
#print axioms fullEnergyCompression
#print axioms fullEnergy_failure_iff
#print axioms fullEnergy_root_singleton
#print axioms full_energy_discriminant_slice_with_frame
#print axioms full_energy_discriminant_slice
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

