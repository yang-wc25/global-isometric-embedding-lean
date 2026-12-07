import CriticalEmbedding.Coefficients.FullEnergyDiscriminant

/-! Openness of the remaining locus in the actual sphere product times
the polynomial space, including changes of angular lift and left pivot. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows
open scoped Topology Classical ContDiff

section AffineTangent
variable {n h : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (b : Module.Basis (Fin h) ℝ V) (j : Fin h)

def affineMarkVelocity : (Fin (h-1) → ℝ) →L[ℝ] V :=
  b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin h => if ne : i=j then 0 else
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {t : Fin h // t≠j} => ℝ) ⟨i,ne⟩).comp
        (projectorSlots j).toContinuousLinearMap)

theorem affineMarkVelocity_apply (u : Fin (h-1) → ℝ) :
    affineMarkVelocity b j u=projectiveLeftVelocity b j (projectorSlots j u) := rfl

theorem chartLeft_affine (u : Fin (h-1) → ℝ) :
    chartLeft b j u=chartLeft b j 0+affineMarkVelocity b j u := by
  apply b.equivFun.injective
  rw [map_add,affineMarkVelocity_apply]
  change b.equivFun (b.equivFun.symm (normalizedPencilCoefficients j (projectorSlots j u)))=_
  rw [b.equivFun.apply_symm_apply]
  funext i
  by_cases hi : i=j
  · subst i
    simp [normalizedPencilCoefficients,chartLeft,projectiveLeftChart_coeff,projectiveLeftVelocity_coeff]
  · simp [chartLeft,projectiveLeftChart,projectiveLeftVelocity,normalizedPencilCoefficients,hi]

theorem normalizedMarkLift_derivative (k : ProjectorModel n h) :
    HasFDerivAt (normalizedMarkLift b j)
      ((ContinuousLinearMap.id ℝ (Fin (n/20) → ℝ)).prodMap (affineMarkVelocity b j)) k := by
  have aff := (affineMarkVelocity b j).hasFDerivAt.const_add (chartLeft b j 0) (x := k.2)
  have d : HasFDerivAt (chartLeft b j) (affineMarkVelocity b j) k.2 :=
    aff.congr_of_eventuallyEq (Filter.Eventually.of_forall (chartLeft_affine b j))
  exact hasFDerivAt_fst.prodMk (d.comp k hasFDerivAt_snd)

theorem normalizedMarkLift_lifts_mod_radial (k : ProjectorModel n h) (v : (Fin (n/20) → ℝ)×V) :
    ∃ (w : ProjectorModel n h) (s : ℝ), fderiv ℝ (normalizedMarkLift b j) k w=(v.1,v.2+s•chartLeft b j k.2) := by
  obtain ⟨w,c,hc⟩ := exists_projectiveLeftVelocity b j (projectorSlots j k.2) v.2
  refine ⟨(v.1,(projectorSlots j).symm w),c,?_⟩
  rw [(normalizedMarkLift_derivative b j k).fderiv]
  apply Prod.ext rfl
  change affineMarkVelocity b j ((projectorSlots j).symm w)=_
  rw [affineMarkVelocity_apply,(projectorSlots j).apply_symm_apply]
  exact hc

end AffineTangent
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

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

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

variable (b : Module.Basis (Fin n) ℝ E₀)


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c

variable (R : OldLine n → ℝ) (a : EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)
local notation "Tg" => EnergyTangentProduct a.val
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pivot : Fin (n-1))

local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "Eqn" => spherePolynomialEquation D raw z sf ds x s c b R a basis pivot

local notation "AtMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Graph" => fullEnergyRootGraph D raw z m ρ sf θ d ds δ C code ε x s c R a
local notation "Exceptional" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)

theorem originalDirection_change_angle {v w ω : Ang} (angles : AngleLift v=AngleLift w)
    (l dl : Nrm x) (u : Pol) (A : HostCoeffs) : Dir v ω l dl u A ↔ Dir w ω l dl u A := by
  have shift (t : ℝ) : AngleLift (v+t•ω)=AngleLift (w+t•ω) := by
    funext i
    change ((v i+t*ω i : ℝ) : Real.Angle)=((w i+t*ω i : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add,Real.Angle.coe_add,show (v i:Real.Angle)=(w i:Real.Angle) from congrFun angles i]
  unfold originalNominatedDirection
  simp only [shift]

/-- Null directions of the normalized finite equation detect all
intrinsic singular directions at the original mark, since every
ambient velocity has a representative in this affine chart up to the
radial line. -/
theorem original_simple_of_chart (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧ Submodule.span ℝ (range fun i => fr i y)=
      (nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε y).ker)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (A : HostCoeffs) (u : Pol) (k : Model) (mem : yAt k.1∈U)
    (root : Root k.1 (chartLeft basis pivot k.2) u A)
    (simple : Injective (fderiv ℝ (fun v : Model =>
      Read fr v.1 (chartLeft basis pivot v.2) A+Offset fr v.1 (chartLeft basis pivot v.2) u) k)) :
    ∀ ω dl,Dir k.1 ω (chartLeft basis pivot k.2) dl u A → ω=0 ∧ dl∈Submodule.span ℝ {chartLeft basis pivot k.2} := by
  let l := chartLeft basis pivot k.2
  let lift := normalizedMarkLift (n := n) basis pivot
  let F (q : Mark) := Read fr q.1 q.2 A+Offset fr q.1 q.2 u
  let foot (q : Mark) := yAt q.1
  have cf : ContDiff ℝ ∞ foot := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  have hF₀ : ContDiffOn ℝ ∞ F (foot ⁻¹' U) :=
    (originalNominatedRead_smooth D raw z sf ds x s b _ _ _ fr _ contDiff_fst.contDiffOn contDiff_snd.contDiffOn
      contDiffOn_const (fun i => (sr i).comp cf.contDiffOn (mapsTo_preimage _ _))).add
      (originalNominatedOffset_smooth x s c b _ _ _ _ fr contDiff_fst.contDiffOn contDiff_snd.contDiffOn contDiffOn_const
        (fun i => (hs i).comp cf.contDiffOn (mapsTo_preimage _ _)))
  have dF := ((hF₀.contDiffAt ((hU.preimage cf.continuous).mem_nhds (show foot (lift k)∈U from mem))).differentiableAt
    (by simp)).hasFDerivAt
  have hL := ((normalizedMarkLift_smooth basis pivot).differentiable (by simp) k).hasFDerivAt
  intro ω dl dir
  obtain ⟨w,t,hw⟩ := normalizedMarkLift_lifts_mod_radial basis pivot k (ω,dl)
  have adjusted := originalDirection_add_radial D raw z m ρ sf θ d ds δ C code ε x s c t root dir
  have mixed := (originalNominatedDirection_iff D raw z m ρ sf θ d ds δ C code ε x s c b hf hsol fr U hU hs ker sr
    k.1 ω l (dl+t•l) mem A u root).mp adjusted
  let v : Mark := (ω,dl+t•l)
  let path (s : ℝ) := lift k+s•v
  have line : HasDerivAt path v 0 := by simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (lift k)
  have ray := original_frame_mixed_ray D raw z sf ds x s c b fr U hU hs sr k.1 ω l (dl+t•l) mem A u
  have base : HasFDerivAt F (fderiv ℝ F (lift k)) (path 0) := by simpa only [path,zero_smul,add_zero] using dF
  have zero : fderiv ℝ F (lift k) v=0 := ((base.comp_hasDerivAt 0 line).unique ray).trans mixed
  have h : fderiv ℝ (F ∘ lift) k w=0 := by
    rw [(dF.comp k hL).fderiv]
    change fderiv ℝ F (lift k) (fderiv ℝ lift k w)=0
    rw [hw]
    exact zero
  have empty : w=0 := simple (h.trans (map_zero _).symm)
  have vel : (0:Mark)=(ω,dl+t•l) := by simpa only [empty,map_zero] using hw
  have rad : dl+t•l=0 := (congrArg Prod.snd vel).symm
  exact ⟨(congrArg Prod.fst vel).symm,Submodule.mem_span_singleton.mpr ⟨-t,by
    rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left rad).symm⟩⟩

private theorem leftRecord_invariants {v w : Ang} {l l' : Nrm x} (hl : l≠0) (hl' : l'≠0)
    (same : leftRecord z.oldRows (AngleLift v) l hl=leftRecord z.oldRows (AngleLift w) l' hl') :
    AngleLift v=AngleLift w ∧ Submodule.span ℝ {l}=Submodule.span ℝ {l'} := by
  have e : lineMap l=lineMap l' := congrArg (fun q : Marks => q.val.2.1) same
  exact ⟨congrArg (fun q : Marks => q.val.1) same,(lineMap_range l hl).symm.trans
    ((congrArg (fun P : (Nrm x) →L[ℝ] (Nrm x) => P.range) e).trans (lineMap_range l' hl'))⟩

private theorem simple_transfer (v w : Ang) (l l' : Nrm x) (hl : l≠0) (hl' : l'≠0) (A : HostCoeffs) (u : Pol)
    (same : leftRecord z.oldRows (AngleLift v) l hl=leftRecord z.oldRows (AngleLift w) l' hl')
    (simple : ∀ ω dl,Dir w ω l' dl u A → ω=0 ∧ dl∈Submodule.span ℝ {l'}) :
    ∀ ω dl,Dir v ω l dl u A → ω=0 ∧ dl∈Submodule.span ℝ {l} := by
  have ⟨ang,sp⟩ := leftRecord_invariants z x hl hl' same
  have mem : l'∈Submodule.span ℝ {l} := by rw [sp]; exact Submodule.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
  have live : t≠0 := by intro h; exact hl' (by rw [←ht,h,zero_smul])
  intro ω dl dir
  have d₀ := (originalDirection_change_angle D raw z m ρ sf θ d ds δ C code ε x s c ang l dl u A).mp dir
  have at' := originalDirection_scale_left D raw z m ρ sf θ d ds δ C code ε x s c t d₀
  rw [ht] at at'
  obtain ⟨zero,belongs⟩ := simple ω (t•dl) at'
  rw [←sp] at belongs
  refine ⟨zero,?_⟩
  simpa only [smul_smul,inv_mul_cancel₀ live,one_smul] using
    (Submodule.span ℝ {l}).smul_mem t⁻¹ belongs

private theorem outside_of_unique_simple (A : HostCoeffs) (u : Pol) (rank : allFourRankThree A)
    (unique : ∀ q r,AtMark A u q → AtMark A u r → q=r)
    (simple : ∀ v l,l≠0 → Root v l u A → ∀ ω dl,Dir v ω l dl u A → ω=0 ∧ dl∈Submodule.span ℝ {l}) :
    (A,u)∉Exceptional := by
  rintro ⟨_,lo|⟨v,l,hl,first,⟨w,l',hl',second,different⟩|⟨ω,dl,dir,bad⟩⟩⟩
  · obtain ⟨_,i,hi⟩ := lo
    have := rank i
    omega
  · have eq := unique (leftRecord z.oldRows (AngleLift v) l hl) (leftRecord z.oldRows (AngleLift w) l' hl')
      ((fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ _ _ hl).mpr first)
      ((fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ _ _ hl').mpr second)
    have inv := leftRecord_invariants z x hl hl' eq
    exact different.elim (fun h => h inv.1) (fun h => h inv.2)
  · have ok := simple v l hl first ω dl dir
    exact bad.elim (fun h => h ok.1) (fun h => h ok.2)

private theorem smooth_vertical_injection {P Z Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (S : P×Z → Y) (O : Set (P×Z)) (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ S O)
    (q : P×Z) (inside : q∈O) (inject : Injective (fderiv ℝ (fun v => S (q.1,v)) q.2)) :
    ∀ᶠ p in 𝓝 q,p∈O ∧ Injective (fderiv ℝ (fun v => S (p.1,v)) p.2) := by
  let R : (P×Z →L[ℝ] Y) →L[ℝ] (Z →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ Z (P×Z) Y).flip (ContinuousLinearMap.inr ℝ P Z)
  have eq (p : P×Z) (hp : p∈O) : fderiv ℝ (fun v => S (p.1,v)) p.2=R (fderiv ℝ S p) :=
    (((smooth.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  have h : ContinuousAt (fun p => R (fderiv ℝ S p)) q :=
    R.continuousAt.comp ((smooth.contDiffAt (op.mem_nhds inside)).continuousAt_fderiv (by simp))
  have ini : Injective (R (fderiv ℝ S q)) := eq q inside ▸ inject
  filter_upwards [op.mem_nhds inside,h (ContinuousLinearMap.isOpen_injective.mem_nhds ini)] with p hp hi
  exact ⟨hp,(eq p hp).symm ▸ hi⟩

/-- Remaining parameters in one actual product-of-spheres chart form
a neighborhood, including when the center has no original marked root. -/
theorem remaining_energy_neighborhood (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (u : Pol) (remaining : (a.val,u)∉Exceptional) :
    ∀ᶠ p : Par in 𝓝 (0,u),(energyHemisphereFamily R a.val p.1,p.2)∉Exceptional := by
  let family := energyHemisphereFamily R a.val
  have family0 : family 0=a.val := energyHemisphere_zero R hR a.val
  have start := not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R a u remaining
  have nearRank : ∀ᶠ p : Par in 𝓝 (0,u), allFourRankThree (family p.1) :=
    ((energyHemisphere_smooth R hR a.val).continuous.comp continuous_fst).continuousAt
      ((isOpen_allFourRankThree n).mem_nhds (family0.symm ▸ start.1))
  have dim := referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x hiRef
  let B₀ := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
  by_cases marked : ∃ m' : Marks,AtMark a.val u m'
  · obtain ⟨mark,hit⟩ := marked
    obtain ⟨basis,idx,_,readMark,F,O,big,small,hO,ctr,sm,_,_,atCenter,live,_,_,_⟩ :=
      full_energy_discriminant_slice D raw z m ρ sf θ d ds δ C code ε x s c b R a metric
        hn hiRef κ frames hR hf hsol u remaining mark hit
    let k := readMark (0,u)
    let l := chartLeft basis idx.pivot k.2
    have root := (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ _ l
      (chartLeft_ne basis idx.pivot k.2)).mp (atCenter.symm ▸ hit)
    obtain ⟨U,hU,mem,_,fr,hs,ker,sr,_,_,_,_,_⟩ := frames x x (mem_extChartAt_source (I := I₀) x) k.1 s
    let S' := spherePolynomialEquation D raw z sf ds x s c b R a basis idx.pivot fr
    let foot (p : Par×Model) := yAt p.2.1
    have ho : IsOpen (foot ⁻¹' U) := hU.preimage (continuous_const.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_const))
    have diff : ContDiffOn ℝ ∞ S' (foot ⁻¹' U) := spherePolynomialEquation_smooth D raw z sf ds x s c b R a
      basis idx.pivot hR fr U hs sr
    have inj : Injective (fderiv ℝ (fun v => S' ((0,u),v)) k) :=
      physical_mark_injective D raw z m ρ sf θ d ds δ C code ε x s c b R a basis idx.pivot hR hf hsol fr U hU
        hs ker sr k u mem root (start.2 k.1 l (chartLeft_ne basis idx.pivot k.2) root).2
    have epi := smooth_vertical_injection S' _ ho diff ((0,u),k) mem inj
    have lift : ContinuousAt (fun p : Par => (p,readMark p)) (0,u) :=
      continuousAt_id.prodMk (sm.contDiffAt (hO.mem_nhds ctr)).continuousAt
    filter_upwards [nearRank,hO.mem_nhds ctr,lift.tendsto epi] with p rank good test
    apply outside_of_unique_simple D raw z m ρ sf θ d ds δ C code ε x s c R _ _ rank
    · intro q r hq hr
      exact ((live p good).2 q hq).trans ((live p good).2 r hr).symm
    · intro v L hl first
      let k' := readMark p
      let l' := chartLeft basis idx.pivot k'.2
      have lne := chartLeft_ne basis idx.pivot k'.2
      have original := (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ v L hl).mpr first
      have eq := (live p good).2 _ original
      have normalized : Root k'.1 l' p.2 (family p.1) :=
        (fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ k'.1 l' lne).mp (eq ▸ original)
      have vertical := original_simple_of_chart D raw z m ρ sf θ d ds δ C code ε x s c b basis idx.pivot hf hsol
        fr U hU hs ker sr (family p.1) p.2 k' test.1 normalized test.2
      exact simple_transfer D raw z m ρ sf θ d ds δ C code ε x s c v k'.1 L l' hl lne _ _ eq vertical
  · have closed := isClosedMap_fst_of_compactSpace _ (fullEnergyRootGraph_closed D raw z m ρ sf θ d ds δ C code ε
      x s c b R a B₀ metric κ frames hR hf hsol)
    have neither : (0,u)∈(Prod.fst '' Graph)ᶜ := by
      rintro ⟨⟨p,q⟩,hq,eq⟩
      change p=(0,u) at eq
      subst p
      exact marked ⟨q,by simpa only [fullEnergyRootGraph,Set.mem_setOf_eq,energyHemisphere_zero R hR] using hq⟩
    filter_upwards [nearRank,closed.isOpen_compl.mem_nhds neither] with p rank absent
    have no (q : Marks) (hq : AtMark (family p.1) p.2 q) : False := absent ⟨(p,q),hq,rfl⟩
    apply outside_of_unique_simple D raw z m ρ sf θ d ds δ C code ε x s c R _ _ rank
    · exact fun q _ hq _ => (no q hq).elim
    · exact fun v l hl hit => (no _
        ((fullEnergyMarkedRoot_left D raw z m ρ sf θ d ds δ C code ε x s c _ _ v l hl).mpr hit)).elim

def remainingEnergyParameters : Set ((EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R) × Pol) :=
  {p | (p.1.val,p.2)∉Exceptional}

local notation "Good" => remainingEnergyParameters D raw z m ρ sf θ d ds δ C code ε x s c R

/-- The complement of the actual counted exceptional set is open in the
whole prescribed energy-sphere product times the polynomial space. In
particular the ordinary regular discriminant can use subsets of these
spaces as its ambient manifolds. -/
theorem isOpen_remainingEnergyParameters (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) : IsOpen Good := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨A,u⟩ atCenter
  let e := energyProductHemisphere R hR A
  have eb : e 0=A := energyChart_center R hR A
  have h : A∈e.target := eb ▸ e.map_source (show (0:EnergyTangentProduct A.val)∈e.source from mem_univ _)
  have zero : e.symm A=0 := by rw [←eb]; exact e.left_inv (mem_univ _)
  have from : ContinuousAt (fun p : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)×Pol =>
    (e.symm p.1,p.2)) (A,u) := ((e.symm.continuousAt h).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have back : Tendsto (fun p : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)×Pol =>
      (e.symm p.1,p.2)) (𝓝 (A,u)) (𝓝 (0,u)) := by simpa only [zero] using from.tendsto
  have localGood := remaining_energy_neighborhood D raw z m ρ sf θ d ds δ C code ε x s c b R A
    metric hn hiRef κ frames hR hf hsol u atCenter
  have win : ∀ᶠ p : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)×Pol in 𝓝 (A,u),p.1∈e.target :=
    continuous_fst.continuousAt (e.open_target.mem_nhds h)
  filter_upwards [back localGood,win] with p hp he
  have eq : energyHemisphereFamily R A.val (e.symm p.1)=p.1.val := congrArg Subtype.val (e.right_inv he)
  exact eq ▸ hp

theorem isClosed_energyExceptional (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    IsClosed {p : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)×Pol | (p.1.val,p.2)∈Exceptional} := by
  simpa only [remainingEnergyParameters,Set.compl_setOf,not_not] using
    (isOpen_remainingEnergyParameters D raw z m ρ sf θ d ds δ C code ε x s c b R metric
      hn hiRef κ frames hR hf hsol).isClosed_compl

local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R

def incidenceEnergyParameter (y : EnergyInc) : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R) × Pol :=
  (⟨y.val.2.1,fun i => (y.property.1 i).1⟩,y.val.2.2)

theorem incidenceEnergyParameter_continuous :
    Continuous (incidenceEnergyParameter D raw z m ρ sf θ d ds δ C code ε x s c R) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- The two actual parameter and incidence deletions have relatively
closed exceptional sets, with the same tests on the zero-polynomial
subspace and on every original nonpolar marked point. -/
theorem energy_exceptional_closed_on_small_and_marked (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    IsClosed {A : EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R | (A.val,(0:Pol))∈Exceptional} ∧
    IsClosed {y : EnergyInc | (y.val.2.1,y.val.2.2)∈Exceptional} ∧
    IsClosed {y : {v : EnergyInc // v.val.2.2=0} | (y.val.val.2.1,y.val.val.2.2)∈Exceptional} := by
  have closed := isClosed_energyExceptional D raw z m ρ sf θ d ds δ C code ε x s c b R metric
    hn hiRef κ frames hR hf hsol
  have marked := closed.preimage (incidenceEnergyParameter_continuous D raw z m ρ sf θ d ds δ C code ε x s c R)
  exact ⟨closed.preimage (continuous_id.prodMk continuous_const),marked,marked.preimage continuous_subtype_val⟩

#print axioms energy_exceptional_closed_on_small_and_marked
#print axioms original_simple_of_chart
#print axioms remaining_energy_neighborhood
#print axioms isOpen_remainingEnergyParameters
#print axioms isClosed_energyExceptional
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
