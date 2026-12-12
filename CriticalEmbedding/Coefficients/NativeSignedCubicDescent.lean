import CriticalEmbedding.Coefficients.NativeRegularCubicPencil

/-! # Signed corank descent inside the chosen real material plane

The path stays in the affine normalization of the same real plane
through the high node. Both the restricted-plane normal and the
original registered normal are retained at each sufficiently small
nonzero point, together with the sign of the nominated original stress.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Descent

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance descentHeldGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

local notation "op" => originalDirectionOperator W C
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ (LinearMap.ker C))

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
private theorem radial_plane_lift {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (A : X →L[ℝ] F) (N : F →L[ℝ] T) (P : Submodule ℝ X) (u : X) (piv : CubicWitnessPivot X ℝ) (hu : piv.read u = 1) (inside : u ∈ P)
    (radial : N (A u) = 0) (onP : Surjective (N.comp (A.comp P.subtypeL))) :
    Surjective (N.comp (A.comp (P ⊓ piv.read.ker).subtypeL)) := by
  intro y
  obtain ⟨v,hv⟩ := onP y
  refine ⟨⟨(v:X) - piv.read (v:X) • u, P.sub_mem v.property (P.smul_mem _ inside), ?_⟩, ?_⟩
  · change piv.read ((v:X) - piv.read (v:X) • u) = 0
    simp [hu]
  · change N (A ((v:X) - piv.read (v:X) • u)) = y
    rw [map_sub, map_smul, map_sub, map_smul, radial, smul_zero, sub_zero]
    exact hv

set_option maxHeartbeats 1400000 in
private theorem pencil_normal_lift {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (V : X →L[ℝ] (X →L[ℝ] T)) (P : Submodule ℝ X) (u : X) (piv : CubicWitnessPivot X ℝ)
    (hu : piv.read u=1) (inside : u ∈ P) (onP : Surjective ((rankQNormalBlock (V u)).comp (V.comp P.subtypeL))) :
    Surjective ((rankQNormalBlock (V u)).comp (V.comp (P ⊓ piv.read.ker).subtypeL)) := by
  let B := V u
  exact radial_plane_lift (X := X) (F := X →L[ℝ] T) (T := B.ker →L[ℝ] B.rangeᗮ)
    V (rankQNormalBlock B) P u piv hu inside (rankQBlockD_self B) onP


/-- Removing the radial variation keeps every actual normal reading.
Here the difference remains in the original allowed plane. -/
theorem original_plane_tangent_onto («D» : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (u : X) (inside : u∈«D») (normed : pivot.read u=1)
    (schur : Surjective ((rankQNormalBlock (op u)).comp ((originalDirectionOperator W C).comp «D».subtypeL))) :
    Surjective ((rankQNormalBlock (op u)).comp ((originalDirectionOperator W C).comp («D» ⊓ pivot.read.ker).subtypeL)) := by
  exact pencil_normal_lift (X := X) (T := Y) (op) «D» u pivot normed inside schur

private theorem square_operator (square : finrank ℝ C.ker=finrank ℝ X) :
    finrank ℝ X=finrank ℝ Y :=
  square.symm.trans (Subspace.dual_finrank_eq.symm.trans
    (cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)).finrank_eq)

private theorem eval_same_stress (τ : C.ker) (sign : ℝ) :
    Continuous (fun x : X => sign*kernelForm W C τ x x) := by
  let B : X →L[ℝ] (X →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x => ((kernelForm W C τ) x).toContinuousLinearMap
      map_add' := fun x y => by ext v; exact DFunLike.congr_fun (map_add (kernelForm W C τ) x y) v
      map_smul' := fun a x => by ext v; exact DFunLike.congr_fun (map_smul (kernelForm W C τ) a x) v }
  exact continuous_const.mul (B.continuous.clm_apply continuous_id)

/-- An analytic arc through the actual signed high node, in a
specified neighborhood of that node. Its points have exactly the
requested smaller nullity, with both transverse normals still onto. -/
theorem original_signed_descent_in_plane (square : finrank ℝ C.ker=finrank ℝ X)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) (inside : u∈«D»)
    (normed : pivot.read u=1) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    {k r : ℕ} (fee : r≤k) (rank : finrank ℝ (rightAt W C u)=k)
    (onD : Surjective (intrinsicTerminalSchur W «D» C u)) (onP : Surjective (intrinsicTerminalSchur W P C u))
    (G : Set X) (hG : G∈𝓝 u) :
    let H := «D» ⊓ pivot.read.ker
    ∃ γ : ℝ → H,γ 0=0 ∧ AnalyticAt ℝ γ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),
      let v := u+(γ t:X)
      v∈G ∧ v∈«D» ∧ pivot.read v=1 ∧ 0<sign*kernelForm W C τ v v ∧
      finrank ℝ (rightAt W C v)=r ∧ Surjective (intrinsicTerminalSchur W H C v) ∧
      Surjective (intrinsicTerminalSchur W P C v) := by
  intro H
  let B := op u
  let shift (h : H) := u+(h:X)
  let planeDir := (originalDirectionOperator W C).comp H.subtypeL
  let P₀ := (originalDirectionOperator W C).comp P.subtypeL
  let value (x : X) := sign*kernelForm W C τ x x
  have hs : Continuous shift := continuous_const.add H.subtypeL.continuous
  have hs0 : shift 0=u := by simp [shift]
  let guard := {h : H | shift h∈G ∧ 0<value (shift h) ∧ Surjective ((rankQNormalBlock (op (shift h))).comp P₀)}
  have hnormal := (original_schur_normal_onto_iff W C square P u).mpr onP
  have first : ∀ᶠ h : H in 𝓝 0,shift h∈G :=
    hs.continuousAt.preimage_mem_nhds (hs0.symm ▸ hG)
  have signnear : ∀ᶠ h : H in 𝓝 0,0<value (shift h) :=
    ((isOpen_Ioi.preimage ((eval_same_stress W C τ sign).comp hs)).mem_nhds
      (by change 0<value (shift 0); rw [hs0]; exact positive))
  have normnear : ∀ᶠ h : H in 𝓝 0,Surjective ((rankQNormalBlock (op (shift h))).comp P₀) :=
    ((isOpen_surjective_angular_normal P₀).preimage ((originalDirectionOperator W C).continuous.comp hs)).mem_nhds
      ((congrArg (fun x : X => Surjective ((rankQNormalBlock (op x)).comp P₀)) hs0).mpr hnormal)
  have hr : finrank ℝ B.ker=k := by rw [show B.ker=rightAt W C u from originalDirectionOperator_ker W C u,rank]
  have ht : Surjective ((rankQNormalBlock B).comp planeDir) := original_plane_tangent_onto W C «D» pivot u inside normed
    ((original_schur_normal_onto_iff W C square «D» u).mpr onD)
  obtain ⟨γ,start,analytic,«near»⟩ := guarded_transverse_exact_corank_arc fee B (square_operator W C square) hr
    planeDir ht guard (first.and (signnear.and normnear))
  refine ⟨γ,start,analytic,«near».mono ?_⟩
  rintro t ⟨rank',⟨hG',positive',hP⟩,hD⟩
  have he : op (shift (γ t))=B+planeDir (γ t) := map_add op u ((γ t):X)
  have actualRank : finrank ℝ (rightAt W C (shift (γ t))) = r :=
    (congrArg (fun L : Submodule ℝ X => finrank ℝ L) (originalDirectionOperator_ker W C (shift (γ t)))).symm.trans
      ((congrArg (fun L : X →L[ℝ] Y => finrank ℝ L.ker) he).trans rank')
  have actualNormal := (congrArg (fun L : X →L[ℝ] Y => Surjective ((rankQNormalBlock L).comp planeDir)) he).mpr hD
  have normalized : pivot.read (shift (γ t))=1 := by
    simp only [shift,map_add,normed,show pivot.read (γ t:X)=0 from (γ t).property.2,add_zero]
  exact ⟨hG',«D».add_mem inside (γ t).property.1,normalized,positive',actualRank,
    (original_schur_normal_onto_iff W C square H _).mp actualNormal,(original_schur_normal_onto_iff W C square P _).mp hP⟩

/-- Once an exact node has been opened, an affine neighborhood inside
the same plane yields all the nearby points of that nullity. The
dimension lost to normalization is precisely one. -/
theorem original_signed_exact_plane_sheet (square : finrank ℝ C.ker=finrank ℝ X)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) (inside : u∈«D»)
    (normed : pivot.read u=1) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    {r : ℕ} (rank : finrank ℝ (rightAt W C u)=r)
    (onH : Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C u))
    (onP : Surjective (intrinsicTerminalSchur W P C u)) :
    let H := «D»⊓pivot.read.ker
    ∃ d : ℕ,d+1+r*r=finrank ℝ «D» ∧ ∃ (ψ : (Fin d → ℝ) → H) (read : H →L[ℝ] (Fin d → ℝ))
      (U : Set (Fin d → ℝ)) (O : Set H),
      IsOpen U ∧ 0∈U ∧ IsOpen O ∧ 0∈O ∧ ψ 0=0 ∧ AnalyticOnNhd ℝ ψ U ∧
      BijOn ψ U (O∩{h | finrank ℝ (rightAt W C (u+(h:X)))=r}) ∧ (∀ y∈U,read (ψ y)=y) ∧
      ∀ h∈O,let v := u+(h:X)
        v∈«D» ∧ pivot.read v=1 ∧ 0<sign*kernelForm W C τ v v ∧
        Surjective (intrinsicTerminalSchur W H C v) ∧ Surjective (intrinsicTerminalSchur W P C v) := by
  intro H
  let B := op u
  let F := (originalDirectionOperator W C).comp H.subtypeL
  let T := (originalDirectionOperator W C).comp P.subtypeL
  let shift (h : H) := u+(h:X)
  let value (x : X) := sign*kernelForm W C τ x x
  let guard := {h : H | 0<value (shift h) ∧ Surjective ((rankQNormalBlock (op (shift h))).comp F) ∧
    Surjective ((rankQNormalBlock (op (shift h))).comp T)}
  have hs : Continuous shift := continuous_const.add H.subtypeL.continuous
  have openG : IsOpen guard := (isOpen_Ioi.preimage ((eval_same_stress W C τ sign).comp hs)).inter
    (((isOpen_surjective_angular_normal F).preimage ((originalDirectionOperator W C).continuous.comp hs)).inter
      ((isOpen_surjective_angular_normal T).preimage ((originalDirectionOperator W C).continuous.comp hs)))
  have hs0 : shift 0=u := by simp [shift]
  have full := (original_schur_normal_onto_iff W C square H u).mpr onH
  have zero : (0:H)∈guard :=
    ⟨(congrArg (fun x : X => 0<value x) hs0).mpr positive,
      (congrArg (fun x : X => Surjective ((rankQNormalBlock (op x)).comp F)) hs0).mpr full,
      (congrArg (fun x : X => Surjective ((rankQNormalBlock (op x)).comp T)) hs0).mpr
        ((original_schur_normal_onto_iff W C square P u).mpr onP)⟩
  have center : finrank ℝ B.ker=r := by rw [show B.ker=rightAt W C u from originalDirectionOperator_ker W C u,rank]
  obtain ⟨d,dim,ψ,read,U,O,openU,zu,openO,zo,good,start,analytic,bij,inv,_⟩ :=
    exists_exact_corank_sheet_coordinates B (square_operator W C square) center F full guard (openG.mem_nhds zero)
  let L := pivot.read.comp «D».subtype
  let e : L.ker ≃ₗ[ℝ] H :=
    { toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
      invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Surjective L := fun a => ⟨a • (⟨u,inside⟩ : «D»),by change pivot.read (a • u)=a; simp [normed]⟩
  have dimL := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL,finrank_top,Module.finrank_self,e.finrank_eq] at dimL
  have levels : {h : H | finrank ℝ (B+F h).ker=r}={h | finrank ℝ (rightAt W C (shift h))=r} := by
    ext h
    have he : op (shift h)=B+F h := map_add op u (h:X)
    change finrank ℝ (B+F h).ker=r ↔ finrank ℝ (rightAt W C (shift h))=r
    have eq : finrank ℝ (rightAt W C (shift h))=finrank ℝ (B+F h).ker :=
      (congrArg (fun L : Submodule ℝ X => finrank ℝ L) (originalDirectionOperator_ker W C (shift h))).symm.trans
        (congrArg (fun L : X →L[ℝ] Y => finrank ℝ L.ker) he)
    exact ⟨fun h => eq.trans h,fun h => eq.symm.trans h⟩
  rw [levels] at bij
  refine ⟨d,by omega,ψ,read,U,O,openU,zu,openO,zo,start,analytic,bij,inv,?_⟩
  intro h hh
  obtain ⟨positive',full',given⟩ := good hh
  have normalized : pivot.read (shift h)=1 := by simp only [shift,map_add,normed,show pivot.read (h:X)=0 from h.property.2,add_zero]
  exact ⟨«D».add_mem inside h.property.1,normalized,positive',
    (original_schur_normal_onto_iff W C square H _).mp full',(original_schur_normal_onto_iff W C square P _).mp given⟩

/-- The actual projective sheet object consumed by the signed group
election. Its coordinates lie in the prescribed plane, meet the chosen
neighborhood, and keep both normals onto. The affine inverse is extended
linearly from the normalized tangent plane to the ambient directions. -/
theorem original_plane_signed_projective_sheet (square : finrank ℝ C.ker=finrank ℝ X)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) (inside : u∈«D»)
    (normed : pivot.read u=1) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    {k r : ℕ} (fee : r≤k) (rank : finrank ℝ (rightAt W C u)=k)
    (onD : Surjective (intrinsicTerminalSchur W «D» C u)) (onP : Surjective (intrinsicTerminalSchur W P C u))
    (G : Set X) (openG : IsOpen G) (base : u∈G) :
    let sheet := G∩(«D»:Set X)∩{v | pivot.read v=1}
    ∃ Q : ExactSignedProjectiveSheet W C τ sign sheet r,
      Q.d+1+r*r=finrank ℝ «D» ∧ AnalyticOnNhd ℝ Q.φ Q.U ∧
      (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (Q.φ y))) ∧
      ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W P C (Q.φ y)) := by
  intro sheet
  let H := «D»⊓pivot.read.ker
  obtain ⟨γ,_,_,«near»⟩ :=
    original_signed_descent_in_plane W C square «D» P pivot u inside normed τ sign positive fee rank onD onP G (openG.mem_nhds base)
  obtain ⟨t,hg,hd,hn,hpos,hr,hH,hP⟩ := «near».exists
  let v := u+(γ t:X)
  obtain ⟨d,dim,ψ,read,U,O,openU,zu,_,_,ψ0,an,bij,inv,guard⟩ :=
    original_signed_exact_plane_sheet W C square «D» P pivot v hd hn τ sign hpos hr hH hP
  let φ (y : Fin d → ℝ) := v+(ψ y:X)
  have analytic : AnalyticOnNhd ℝ φ U := fun y hy => analyticAt_const.add ((H.subtypeL.analyticAt _).comp (an y hy))
  let V := U∩interior (φ ⁻¹' G)
  have openV : IsOpen V := openU.inter isOpen_interior
  have zv : (0 : Fin d → ℝ)∈V := by
    refine ⟨zu,mem_interior_iff_mem_nhds.mpr ((analytic 0 zu).continuousAt.preimage_mem_nhds (openG.mem_nhds ?_))⟩
    simpa only [φ,ψ0,Submodule.coe_zero,add_zero] using hg
  obtain ⟨π,left⟩ := H.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  let readX := read.comp π.toContinuousLinearMap
  have undo (h : H) : π (h:X)=h := DFunLike.congr_fun left h
  have readback (y) (hy : y∈V) : readX (φ y) + (-readX v)=y := by
    change readX (v+(ψ y:X))+(-readX v)=y
    rw [map_add,add_right_comm,add_neg_cancel,zero_add]
    change read (π (ψ y:X))=y
    rw [undo,inv y hy.1]
  let Q : ExactSignedProjectiveSheet W C τ sign sheet r :=
    { d := d
      φ := φ
      read := readX
      offset := -readX v
      ell := pivot.read
      U := V
      openU := openV
      nonemptyU := ⟨0,zv⟩
      smooth := fun y hy => (analytic y hy.1).contDiffAt.contDiffWithinAt
      read_eq := readback
      normalized := fun y hy => (guard _ (bij.mapsTo hy.1).1).2.1
      onSheet := fun y hy => ⟨⟨(show y ∈ φ ⁻¹' G from interior_subset hy.2),(guard _ (bij.mapsTo hy.1).1).1⟩,(guard _ (bij.mapsTo hy.1).1).2.1⟩
      signed := fun y hy => (guard _ (bij.mapsTo hy.1).1).2.2.1
      rightDimension := fun y hy => (bij.mapsTo hy.1).2 }
  exact ⟨Q,dim,fun y hy => analytic y hy.1,fun y hy => (guard _ (bij.mapsTo hy.1).1).2.2.2.1,
    fun y hy => (guard _ (bij.mapsTo hy.1).1).2.2.2.2⟩

private theorem signedSheetDim {d m t r : ℕ} (h : d+1+r*r=m) (hm : m=t) : d=t-1-r*r := by
  omega

end Descent

section Physical
open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section CubicPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

set_option maxHeartbeats 1300000 in
/-- Opening the elected material compression in the prescribed signed
plane. The point, stress, sign, allowed plane, integer register and
rotation parameter are those of the inputs. -/
theorem MaterialKernelPatch.original_signed_plane_descent (hn : 2≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (A : Submodule ℝ Cov) (dimA : finrank ℝ A=n/9) (pivot : CubicWitnessPivot Cov ℝ)
    (u : Cov) (inside : u∈A) (hu : pivot.read u=1) (k : ℕ) (hk : 96≤k)
    (G : Set Cov) (openG : IsOpen G) (base : u∈G) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    ∀ (τ : C₀.ker) (sign : ℝ),0<sign*kernelForm W C₀ τ u u →
      finrank ℝ (rightAt W C₀ u)=k → Surjective (intrinsicTerminalSchur W A C₀ u) →
      Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ u) →
      ∃ Q : ExactSignedProjectiveSheet W C₀ τ sign (G∩(A:Set Cov)∩{v | pivot.read v=1}) 96,
        Q.d=n/9-1-96*96 ∧ AnalyticOnNhd ℝ Q.φ Q.U ∧
        (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W (A⊓pivot.read.ker) C₀ (Q.φ y))) ∧
        ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ (Q.φ y)) := by
  intro W hs C₀ τ sign positive rank onA onP
  have dims := P.original_direction_geometry b g hn imm geom q s hq onto
  have sheets := original_plane_signed_projective_sheet (r := 96) (k := k) W C₀
    (dims.2.2.1.trans dims.1.symm) A (RegSpace P s) pivot u inside hu τ sign positive hk rank onA onP G openG base
  exact ⟨sheets.choose, signedSheetDim sheets.choose_spec.1 dimA, sheets.choose_spec.2⟩

end CubicPatchProofs
end Physical

#print axioms original_plane_tangent_onto
#print axioms original_signed_descent_in_plane
#print axioms original_signed_exact_plane_sheet
#print axioms original_plane_signed_projective_sheet
#print axioms MaterialKernelPatch.original_signed_plane_descent

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
