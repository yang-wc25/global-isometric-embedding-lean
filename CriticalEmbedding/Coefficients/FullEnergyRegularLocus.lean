import CriticalEmbedding.Coefficients.FullEnergyDiscriminant

/-! Openness of the remaining locus in the actual sphere product times
the polynomial space, including changes of angular lift and left pivot. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows
open scoped Topology Classical ContDiff

section AffineTangent
variable {n h : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (b : Module.Basis (Fin h) ℝ V) (j : Fin h)

def affineMarkVelocity : (Fin (h-1) → ℝ) →L[ℝ] V :=
  let insert : PencilWitnessCoordinates j →L[ℝ] (Fin h → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin h => if ne : i=j then 0 else
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {t : Fin h // t≠j} => ℝ) ⟨i,ne⟩
  b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (insert.comp (projectorSlots j).toContinuousLinearMap)

theorem affineMarkVelocity_apply (u : Fin (h-1) → ℝ) :
    affineMarkVelocity b j u=projectiveLeftVelocity b j (projectorSlots j u) := by
  unfold affineMarkVelocity projectiveLeftVelocity
  apply congrArg b.equivFun.symm
  funext i
  change (if ne : i=j then (0 : PencilWitnessCoordinates j →L[ℝ] ℝ) else
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {t : Fin h // t≠j} => ℝ) ⟨i,ne⟩)
    (projectorSlots j u) = _
  by_cases hi : i=j <;> simp [hi]

theorem chartLeft_affine (u : Fin (h-1) → ℝ) :
    chartLeft b j u=chartLeft b j 0+affineMarkVelocity b j u := by
  apply b.equivFun.injective
  rw [map_add,affineMarkVelocity_apply]
  unfold chartLeft projectiveLeftChart projectiveLeftVelocity
  rw [b.equivFun.apply_symm_apply,b.equivFun.apply_symm_apply,b.equivFun.apply_symm_apply]
  funext i
  by_cases hi : i=j <;> simp [normalizedPencilCoefficients,hi]

theorem normalizedMarkLift_derivative (k : ProjectorModel n h) :
    HasFDerivAt (normalizedMarkLift b j)
      ((ContinuousLinearMap.id ℝ (Fin (n/20) → ℝ)).prodMap (affineMarkVelocity b j)) k := by
  have linear : HasFDerivAt (affineMarkVelocity b j) (affineMarkVelocity b j) k.2 :=
    (affineMarkVelocity b j).hasFDerivAt
  have d : HasFDerivAt (chartLeft b j) (affineMarkVelocity b j) k.2 :=
    (linear.const_add (chartLeft b j 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (chartLeft_affine b j))
  have product := HasFDerivAt.prodMap (p := k) (hasFDerivAt_id k.1) d
  exact product.congr_of_eventuallyEq (Eventually.of_forall fun ⟨_,_⟩ => rfl)

theorem normalizedMarkLift_lifts_mod_radial (k : ProjectorModel n h) (v : (Fin (n/20) → ℝ)×V) :
    ∃ (w : ProjectorModel n h) (s : ℝ), fderiv ℝ (normalizedMarkLift b j) k w=(v.1,v.2+s•chartLeft b j k.2) := by
  obtain ⟨w,c,hc⟩ := exists_projectiveLeftVelocity b j (projectorSlots j k.2) v.2
  refine ⟨(v.1,(projectorSlots j).symm w),c,?_⟩
  rw [(normalizedMarkLift_derivative b j k).fderiv]
  refine Prod.ext rfl ?_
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
local notation "Row" => frameOptionalRow (I := I₀) D raw z sf ds b x
local notation "Read" => originalNominatedRead (f := f) D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (f := f) x s c b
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
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (pivot : Fin (n-1))

local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "Eqn" => spherePolynomialEquation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) D raw z sf ds x s c b R a basis pivot

local notation "AtMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "Graph" => fullEnergyRootGraph (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a
local notation "Exceptional" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)

theorem originalDirection_change_angle {v w «ω» : Ang} (angles : AngleLift v=AngleLift w)
    (l dl : Nrm x) (u : Pol) (A : HostCoeffs) : Dir v «ω» l dl u A ↔ Dir w «ω» l dl u A := by
  have shift (t : ℝ) : AngleLift (v+t•«ω»)=AngleLift (w+t•«ω») := by
    funext i
    change ((v i+t*«ω» i : ℝ) : Real.Angle)=((w i+t*«ω» i : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add,Real.Angle.coe_add,show (v i:Real.Angle)=(w i:Real.Angle) from congrFun angles i]
  unfold originalNominatedDirection
  simp only [shift]
  constructor
  · intro h q hd live
    apply h q hd
    filter_upwards [live] with t ht
    exact (congrArg (fun α : Angles => q t ∈ K α) (shift t)).mpr ht
  · intro h q hd live
    apply h q hd
    filter_upwards [live] with t ht
    exact (congrArg (fun α : Angles => q t ∈ K α) (shift t)).mp ht

/-- Null directions of the normalized finite equation detect all
intrinsic singular directions at the original mark, since every
ambient velocity has a representative in this affine chart up to the
radial line. -/
theorem original_simple_of_chart (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧ Submodule.span ℝ (range fun i => fr i y)=
      (nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (A : HostCoeffs) (u : Pol) (k : Model) (mem : yAt k.1∈U)
    (root : Root k.1 (chartLeft basis pivot k.2) u A)
    (simple : Injective (fderiv ℝ (fun v : Model =>
      Read fr v.1 (chartLeft basis pivot v.2) A+Offset fr v.1 (chartLeft basis pivot v.2) u) k)) :
    ∀ «ω» dl,Dir k.1 «ω» (chartLeft basis pivot k.2) dl u A → «ω»=0 ∧ dl∈Submodule.span ℝ {chartLeft basis pivot k.2} := by
  let l := chartLeft basis pivot k.2
  let lift : Model → Mark := normalizedMarkLift (n := n) basis pivot
  let F (q : Mark) := Read fr q.1 q.2 A+Offset fr q.1 q.2 u
  let foot (q : Mark) := yAt q.1
  have cf : ContDiff ℝ ∞ foot := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  have hF₀ : ContDiffOn ℝ ∞ F (foot ⁻¹' U) :=
    (originalNominatedRead_smooth (f := f) D raw z sf ds x s b _ _ _ fr _ contDiff_fst.contDiffOn contDiff_snd.contDiffOn
      contDiffOn_const (fun i => (sr i).comp cf.contDiffOn (mapsTo_preimage _ _))).add
      (originalNominatedOffset_smooth (f := f) x s c b _ _ _ _ fr contDiff_fst.contDiffOn contDiff_snd.contDiffOn contDiffOn_const
        (fun i => (hs i).comp cf.contDiffOn (mapsTo_preimage _ _)))
  have dF : HasFDerivAt F (fderiv ℝ F (lift k)) (lift k) := ((hF₀.contDiffAt ((hU.preimage cf.continuous).mem_nhds (show foot (lift k)∈U from mem))).differentiableAt
    (by simp)).hasFDerivAt
  have hL : HasFDerivAt lift (fderiv ℝ lift k) k :=
    ((normalizedMarkLift_smooth (n := n) basis pivot).differentiable (by simp) k).hasFDerivAt
  intro «ω» dl dir
  obtain ⟨w,t,hw⟩ := normalizedMarkLift_lifts_mod_radial basis pivot k («ω»,dl)
  have adjusted := originalDirection_add_radial (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c t root dir
  have mixed := (originalNominatedDirection_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr U hU hs ker sr
    k.1 «ω» l (dl+t•l) mem A u root).mp adjusted
  let v : Mark := («ω»,dl+t•l)
  let path (s : ℝ) := lift k+s•v
  have line : HasDerivAt path v 0 := by
    change HasDerivAt (fun t : ℝ => ((lift k).1 + t • v.1, (lift k).2 + t • v.2)) (v.1, v.2) 0
    apply HasDerivAt.prodMk
    · apply hasDerivAt_pi.mpr
      intro j
      change HasDerivAt (fun t : ℝ => (lift k).1 j + t • v.1 j) (v.1 j) 0
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (v.1 j)).const_add ((lift k).1 j)
    · simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add (lift k).2
  have ray := original_frame_mixed_ray (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) D raw z sf ds x s c b fr U hU hs sr k.1 «ω» l (dl+t•l) mem A u
  have atZero : HasFDerivAt F (fderiv ℝ F (lift k)) (path 0) := by simpa only [path,zero_smul,add_zero] using dF
  have zero : fderiv ℝ F (lift k) v=0 := ((atZero.comp_hasDerivAt 0 line).unique ray).trans mixed
  have h : fderiv ℝ (F ∘ lift) k w = 0 := calc
    fderiv ℝ (F ∘ lift) k w = fderiv ℝ F (lift k) (fderiv ℝ lift k w) :=
      congrArg (fun op : Model →L[ℝ] FC => op w) (dF.comp k hL).fderiv
    _ = 0 := (congrArg (fderiv ℝ F (lift k)) hw).trans zero
  have empty : w=0 := simple (h.trans (map_zero _).symm)
  have vel : (0:Mark)=(«ω»,dl+t•l) := by simpa only [empty,map_zero] using hw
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
    (simple : ∀ «ω» dl,Dir w «ω» l' dl u A → «ω»=0 ∧ dl∈Submodule.span ℝ {l'}) :
    ∀ «ω» dl,Dir v «ω» l dl u A → «ω»=0 ∧ dl∈Submodule.span ℝ {l} := by
  have ⟨ang,sp⟩ := leftRecord_invariants (f := f) z x hl hl' same
  have mem : l'∈Submodule.span ℝ {l} := by rw [sp]; exact Submodule.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
  have live : t≠0 := by intro h; exact hl' (by rw [←ht,h,zero_smul])
  intro «ω» dl dir
  have d₀ := (originalDirection_change_angle (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c ang l dl u A).mp dir
  have at' := originalDirection_scale_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c t d₀
  rw [ht] at at'
  obtain ⟨zero,belongs⟩ := simple «ω» (t•dl) at'
  rw [←sp] at belongs
  refine ⟨zero,?_⟩
  simpa only [smul_smul,inv_mul_cancel₀ live,one_smul] using
    (Submodule.span ℝ {l}).smul_mem t⁻¹ belongs

private theorem outside_of_unique_simple (A : HostCoeffs) (u : Pol) (rank : allFourRankThree A)
    (unique : ∀ q r,AtMark A u q → AtMark A u r → q=r)
    (simple : ∀ v l,l≠0 → Root v l u A → ∀ «ω» dl,Dir v «ω» l dl u A → «ω»=0 ∧ dl∈Submodule.span ℝ {l}) :
    (A,u)∉Exceptional := by
  rintro ⟨_,lo|⟨v,l,hl,first,⟨w,l',hl',second,different⟩|⟨«ω»,dl,dir,bad⟩⟩⟩
  · obtain ⟨_,i,hi⟩ := lo
    have enough : 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (A i)).range := rank i
    have deficient : Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (A i)).range ≤ 2 := hi
    omega
  · have eq := unique (leftRecord z.oldRows (AngleLift v) l hl) (leftRecord z.oldRows (AngleLift w) l' hl')
      ((fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c _ _ _ _ hl).mpr first)
      ((fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c _ _ _ _ hl').mpr second)
    have inv := leftRecord_invariants (f := f) z x hl hl' eq
    exact different.elim (fun h => h inv.1) (fun h => h inv.2)
  · have ok := simple v l hl first «ω» dl dir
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
    by
      let sliceP (v : Z) := (p.1,v)
      have ins : HasFDerivAt sliceP (ContinuousLinearMap.inr ℝ P Z) p.2 :=
        hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
      have dS : HasFDerivAt S (fderiv ℝ S p) (sliceP p.2) :=
        ((smooth.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      exact (dS.comp (f := sliceP) p.2 ins).fderiv
  have derivAt : ContinuousAt (fderiv ℝ S) q :=
    (smooth.contDiffAt (op.mem_nhds inside)).continuousAt_fderiv (by simp)
  have h : ContinuousAt (fun p => R (fderiv ℝ S p)) q :=
    ContinuousAt.comp (f := fderiv ℝ S) (g := ⇑R) (x := q) R.continuous.continuousAt derivAt
  have ini : Injective (R (fderiv ℝ S q)) := by
    rw [← eq q inside]
    exact inject
  filter_upwards [op.mem_nhds inside,h (ContinuousLinearMap.isOpen_injective.mem_nhds ini)] with p hp hi
  refine ⟨hp,?_⟩
  rw [eq p hp]
  exact hi

private theorem germ_vertical_injection {P Z Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (S : P×Z → Y) (p₀ : P) (k₀ : Z) (G : RegularProjectionGerm S p₀ k₀)
    (Ω : Set (P×Z)) (op : IsOpen Ω) (sm : ContDiffOn ℝ ∞ S Ω) (mem : (p₀,k₀)∈Ω) :
    ∀ᶠ p in 𝓝 p₀, (p,G.mark p)∈Ω ∧ Injective (fderiv ℝ (fun v => S (p,v)) (G.mark p)) := by
  have inj : Injective (fderiv ℝ (fun v => S (p₀,v)) k₀) := by
    intro v w same
    exact (G.read_mark_derivative v).symm.trans
      ((congrArg G.read same).trans (G.read_mark_derivative w))
  have ct : ContinuousAt (fun p : P => (p,G.mark p)) p₀ :=
    continuousAt_id.prodMk G.mark_smooth.continuousAt
  have lift : Tendsto (fun p : P => (p,G.mark p)) (𝓝 p₀) (𝓝 (p₀,k₀)) := by
    simpa only [G.mark_at] using ct.tendsto
  exact lift.eventually (smooth_vertical_injection S Ω op sm (p₀,k₀) mem inj)

private theorem outside_at_single_chart (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧ Submodule.span ℝ (range fun i => fr i y)=
      (nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U)
    (p : Par) (k : Model) (mem : yAt k.1∈U)
    (rank : allFourRankThree (energyHemisphereFamily R a.val p.1))
    (live : ∀ q : Marks, (p,q)∈Graph → q=chartMark z.oldRows basis pivot k)
    (inj : Injective (fderiv ℝ (fun v => Eqn fr (p,v)) k)) :
    (energyHemisphereFamily R a.val p.1,p.2)∉Exceptional := by
  apply outside_of_unique_simple (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R _ _ rank
  · intro q r hq hr
    exact (live q hq).trans (live r hr).symm
  · intro v L hl first
    have original : (p,leftRecord z.oldRows (AngleLift v) L hl)∈Graph :=
      (fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c _ _ v L hl).mpr first
    have eq := live _ original
    have graphHit : (p,chartMark z.oldRows basis pivot k)∈Graph :=
      (congrArg (fun q : Marks => (p,q)∈Graph) eq).mp original
    have root := (fullEnergy_graph_chart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a basis pivot p k).mp graphHit
    have vertical := original_simple_of_chart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b basis pivot hf hsol
      fr U hU hs ker sr (energyHemisphereFamily R a.val p.1) p.2 k mem root inj
    exact simple_transfer (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c v k.1 L (chartLeft basis pivot k.2) hl
      (chartLeft_ne basis pivot k.2) _ _ eq vertical

private theorem remaining_in_chart (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (hs : ∀ j,ContDiffOn ℝ ∞ (fr j) U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧ Submodule.span ℝ (range fun i => fr i y)=
      (nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U)
    (hR : ∀ i,0<R i) (u : Pol) (k : Model) (mem : yAt k.1∈U)
    (G : RegularProjectionGerm (Eqn fr) (0,u) k)
    (O : Set Par) (hO : IsOpen O) (ctr : (0,u)∈O)
    (live : ∀ p∈O, ∀ q : Marks,(p,q)∈Graph → q=chartMark z.oldRows basis pivot (G.mark p))
    (nearRank : ∀ᶠ p : Par in 𝓝 (0,u), allFourRankThree (energyHemisphereFamily R a.val p.1)) :
    ∀ᶠ p : Par in 𝓝 (0,u),(energyHemisphereFamily R a.val p.1,p.2)∉Exceptional := by
  let foot (p : Par×Model) := yAt p.2.1
  have ho : IsOpen (foot ⁻¹' U) := hU.preimage (continuous_const.prodMk
    ((continuous_fst.comp continuous_snd).prodMk continuous_const))
  have diff : ContDiffOn ℝ ∞ (Eqn fr) (foot ⁻¹' U) :=
    spherePolynomialEquation_smooth (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) D raw z sf ds x s c b R a basis pivot hR fr U hs sr
  have goodMark := germ_vertical_injection (Eqn fr) (0,u) k G (foot ⁻¹' U) ho diff mem
  filter_upwards [nearRank,hO.mem_nhds ctr,goodMark] with p rank good test
  exact outside_at_single_chart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis pivot hf hsol fr U hU hs ker sr
    p (G.mark p) test.1 rank (live p good) test.2

private theorem remaining_with_root (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (u : Pol) (remaining : (a.val,u)∉Exceptional)
    (nearRank : ∀ᶠ p : Par in 𝓝 (0,u), allFourRankThree (energyHemisphereFamily R a.val p.1))
    (mark : Marks) (hit : AtMark a.val u mark) :
    ∀ᶠ p : Par in 𝓝 (0,u),(energyHemisphereFamily R a.val p.1,p.2)∉Exceptional := by
  have charted :=
    full_energy_discriminant_slice_with_frame (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a metric
      hn hiRef κ frames hR hf hsol u remaining mark hit
  refine Exists.elim charted ?_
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
  have hO : IsOpen O := data.2.2.1
  have ctr : (0,u) ∈ O := data.2.2.2.1
  have live := data.2.2.2.2.2.2.2.2.1
  refine Exists.elim data.2.1 ?_
  intro U frameData
  have hU : IsOpen U := frameData.1
  have mem : yAt k.1 ∈ U := frameData.2.1
  have hs := frameData.2.2.1
  have ker := frameData.2.2.2.1
  have sr := frameData.2.2.2.2
  exact remaining_in_chart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a basis idx.pivot hf hsol fr U hU hs ker sr
    hR u k mem G O hO ctr (fun p hp => (live p hp).2) nearRank

private theorem empty_fiber_near {P Q : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] [CompactSpace Q] (S : Set (P × Q)) (p : P)
    (closed : IsClosed S) (empty : ∀ q, (p,q) ∉ S) :
    ∀ᶠ y in 𝓝 p, ∀ q, (y,q) ∉ S := by
  have cl : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ closed
  have out : p ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨x,q⟩,h,e⟩
    change x = p at e
    subst x
    exact empty q h
  filter_upwards [cl.isOpen_compl.mem_nhds out] with y hy
  exact fun q hq => hy ⟨(y,q),hq,rfl⟩

private theorem unmarked_regular (A : HostCoeffs) (u : Pol) (rank : allFourRankThree A)
    (empty : ∀ q : Marks, ¬ AtMark A u q) : (A,u)∉Exceptional := by
  apply outside_of_unique_simple (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R A u rank
  · exact fun q _ hq _ => (empty q hq).elim
  · intro v L hl hL
    have root := (fullEnergyMarkedRoot_left (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c A u v L hl).mpr hL
    exact (empty _ root).elim

set_option maxHeartbeats 1000000 in
private theorem rank_three_near_energy (hR : ∀ i,0<R i) (u : Pol)
    (rank : allFourRankThree a.val) :
    ∀ᶠ p : Par in 𝓝 (0,u), allFourRankThree (energyHemisphereFamily R a.val p.1) := by
  let F : Par → HostCoeffs := fun p => energyHemisphereFamily R a.val p.1
  have cont : Continuous F := (energyHemisphere_smooth R hR a.val).continuous.comp continuous_fst
  have at0 : F (0,u) = a.val := energyHemisphere_zero R hR a.val
  have inside : allFourRankThree (F (0,u)) :=
    (congrArg (fun A : HostCoeffs => allFourRankThree A) at0.symm).mp rank
  exact ((isOpen_allFourRankThree n).preimage cont).mem_nhds (x := ((0,u) : Par)) inside

set_option maxHeartbeats 1000000 in
private theorem absent_near_energy (hR : ∀ i,0<R i) (u : Pol) (cl : IsClosed Graph)
    (empty : ¬ ∃ q : Marks, AtMark a.val u q) :
    ∀ᶠ p : Par in 𝓝 (0,u), ∀ q : Marks, ¬ AtMark (energyHemisphereFamily R a.val p.1) p.2 q := by
  refine empty_fiber_near (P := Par) (Q := Marks) Graph (0,u) cl ?_
  intro q hq
  have at0 : AtMark (energyHemisphereFamily R a.val 0) u q := hq
  exact empty ⟨q,(congrArg (fun A : HostCoeffs => AtMark A u q)
    (energyHemisphere_zero R hR a.val)).mp at0⟩

/-- Remaining parameters in one actual product-of-spheres chart form
a neighborhood, including when the center has no original marked root. -/
theorem remaining_energy_neighborhood (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (u : Pol) (remaining : (a.val,u)∉Exceptional) :
    ∀ᶠ p : Par in 𝓝 (0,u),(energyHemisphereFamily R a.val p.1,p.2)∉Exceptional := by
  have start := not_exceptional_energy (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a u remaining
  have nearRank := rank_three_near_energy (f := f) (J := J) x R a hR u start.1
  by_cases marked : ∃ q : Marks,AtMark a.val u q
  · exact Exists.elim marked (remaining_with_root (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a
      metric hn hiRef κ frames hR hf hsol u remaining nearRank)
  · have dim := referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x hiRef
    let B₀ : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
    have closedGraph : IsClosed Graph := fullEnergyRootGraph_closed (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε
      x s c b R a B₀ metric κ frames hR hf hsol
    have absent := absent_near_energy (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R a hR u closedGraph marked
    exact (nearRank.and absent).mono fun p hp =>
      unmarked_regular (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
        (energyHemisphereFamily R a.val p.1) p.2 hp.1 hp.2

def remainingEnergyParameters : Set ((EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R) × Pol) :=
  {p | (p.1.val,p.2)∉Exceptional}

local notation "Good" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R

private theorem mem_of_product_chart {T X Y : Type*}
    [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph T X) (t : T) (x : X) (y : Y) (S : Set (X × Y))
    (src : t ∈ e.source) (center : e t = x)
    (good : ∀ᶠ p : T × Y in 𝓝 (t,y), (e p.1,p.2) ∈ S) : S ∈ 𝓝 (x,y) := by
  have hx : x ∈ e.target := by rw [← center]; exact e.map_source src
  have inv : e.symm x = t := (congrArg e.symm center).symm.trans (e.left_inv src)
  have left : ContinuousAt (Prod.fst : X × Y → X) (x,y) := continuous_fst.continuousAt
  have back : ContinuousAt (fun q : X × Y => (e.symm q.1,q.2)) (x,y) :=
    (ContinuousAt.comp (f := Prod.fst) (g := ⇑e.symm) (x := (x,y))
      (e.symm.continuousAt hx) left).prodMk continuous_snd.continuousAt
  have lift : Tendsto (fun q : X × Y => (e.symm q.1,q.2)) (𝓝 (x,y)) (𝓝 (t,y)) := by
    simpa only [inv] using back.tendsto
  have win : ∀ᶠ q : X × Y in 𝓝 (x,y), q.1 ∈ e.target :=
    left.tendsto (e.open_target.mem_nhds hx)
  filter_upwards [lift.eventually good,win] with q hq he
  change (e (e.symm q.1),q.2) ∈ S at hq
  rw [e.right_inv he] at hq
  exact hq

/-- The complement of the actual counted exceptional set is open in the
whole prescribed energy-sphere product times the polynomial space. In
particular the ordinary regular discriminant can use subsets of these
spaces as its ambient manifolds. -/
theorem isOpen_remainingEnergyParameters (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) : IsOpen Good := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨A,u⟩ atCenter
  exact mem_of_product_chart (energyProductHemisphere R hR A) 0 A u Good
    (mem_univ _) (energyChart_center R hR A)
    (remaining_energy_neighborhood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R A
      metric hn hiRef κ frames hR hf hsol u atCenter)

theorem isClosed_energyExceptional (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    IsClosed {p : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)×Pol | (p.1.val,p.2)∈Exceptional} := by
  simpa only [remainingEnergyParameters,Set.compl_setOf,not_not] using
    (isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R metric
      hn hiRef κ frames hR hf hsol).isClosed_compl

local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R

def incidenceEnergyParameter (y : EnergyInc) : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R) × Pol :=
  (⟨y.val.2.1,fun i => (y.property.1 i).1⟩,y.val.2.2)

theorem incidenceEnergyParameter_continuous :
    Continuous (incidenceEnergyParameter (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- The two actual parameter and incidence deletions have relatively
closed exceptional sets, with the same tests on the zero-polynomial
subspace and on every original nonpolar marked point. -/
theorem energy_exceptional_closed_on_small_and_marked (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    IsClosed {A : EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R | (A.val,(0:Pol))∈Exceptional} ∧
    IsClosed {y : EnergyInc | (y.val.2.1,y.val.2.2)∈Exceptional} ∧
    IsClosed {y : {v : EnergyInc // v.val.2.2=0} | (y.val.val.2.1,y.val.val.2.2)∈Exceptional} := by
  have closed : IsClosed {p : (EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)×Pol |
      (p.1.val,p.2)∈Exceptional} := isClosed_energyExceptional (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R metric
    hn hiRef κ frames hR hf hsol
  have marked : IsClosed {y : EnergyInc | (y.val.2.1,y.val.2.2)∈Exceptional} :=
    closed.preimage (incidenceEnergyParameter_continuous (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R)
  exact ⟨closed.preimage (continuous_id.prodMk continuous_const),marked,marked.preimage continuous_subtype_val⟩

#print axioms energy_exceptional_closed_on_small_and_marked
#print axioms original_simple_of_chart
#print axioms remaining_energy_neighborhood
#print axioms isOpen_remainingEnergyParameters
#print axioms isClosed_energyExceptional
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
