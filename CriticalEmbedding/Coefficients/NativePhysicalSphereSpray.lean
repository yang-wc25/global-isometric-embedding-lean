import Mathlib.Topology.Algebra.Group.ZPow
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy
import CriticalEmbedding.Stress.ReferenceNormalSprayPhysicalCompression
import CriticalEmbedding.Coefficients.NativeSprayPhysicalRows
import CriticalEmbedding.Coefficients.NativeGoodPathHurewicz
import CriticalEmbedding.Coefficients.NativeGenuinePathSection
import CriticalEmbedding.Reference.C1Realization

/-! # One true normal-coefficient spray on the entire material slab

Apply the physical normal-spray theorem to the previously constructed
independent slow field. The closed set on which its approximation is
prescribed is the whole unit pulse slab. Thus the field at the origin
is exactly the elected field. Both value and angular velocity are read
at the same original integer character, and the tested compression is
the original masked Fourier measurement on its original held kernel. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

/- Only the comparison hypothesis at the chosen radii is needed here.
   Work in intrinsic normal columns and transport the resulting relative
   fillings back to the ambient coefficient arrays. This construction
   does not require the unconditional global Thom comparison. -/
namespace SprayComparison

open CategoryTheory CategoryTheory.Limits ColorCarrier ColorCarrier.RelativeDisks

section NormalColumns
variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Apply a fixed linear map to the four physical energy columns. -/
private def changeColumns (T : F →L[ℝ] V) : EnergyColumnSpace F →L[ℝ] EnergyColumnSpace V :=
  columnCoordinates.comp (((ContinuousLinearMap.compL ℝ FourEnergy F V) T).comp energyColumnOperator)

private theorem changeColumns_operator (T : F →L[ℝ] V) (a : EnergyColumnSpace F) :
    energyColumnOperator (changeColumns T a)=T.comp (energyColumnOperator a) :=
  operator_coordinates _

private theorem changeColumns_linear (T : F →L[ℝ] V) (a : EnergyColumnSpace F) :
    energyColumnEquiv.symm (changeColumns T a)=T.toLinearMap.comp (energyColumnEquiv.symm a) :=
  congrArg ContinuousLinearMap.toLinearMap (changeColumns_operator T a)

private theorem changeColumns_entry (T : F →L[ℝ] V) (a : EnergyColumnSpace F) (i : Fin 4) :
    changeColumns T a i=T (a i) := by
  have entry := congrArg (fun B : EnergyColumnSpace F => B i) (coordinates_operator a)
  exact congrArg T entry

private theorem normal_column_norm (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    ‖changeColumns N.subtypeL a‖=‖a‖ := by
  have sq : ‖changeColumns N.subtypeL a‖^2=‖a‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [changeColumns_entry]
    rfl
  nlinarith [norm_nonneg (changeColumns N.subtypeL a),norm_nonneg a]

private theorem normal_column_rank (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (changeColumns N.subtypeL a)).range =
      Module.finrank ℝ ((energyColumnEquiv (V := N)).symm a).range := by
  rw [changeColumns_linear,LinearMap.range_comp]
  exact (((energyColumnEquiv (V := N)).symm a).range.equivMapOfInjective N.subtype Subtype.val_injective).finrank_eq.symm

private theorem normal_columns_read_back (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    changeColumns N.orthogonalProjectionOnto (changeColumns N.subtypeL a)=a := by
  apply PiLp.ext
  intro i
  rw [changeColumns_entry,changeColumns_entry]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := N) (a i)

private theorem projected_lift_operator (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    (N.orthogonalProjectionOnto.comp (energyColumnOperator (changeColumns N.subtypeL a))).toLinearMap =
      (energyColumnEquiv (V := N)).symm a :=
  (congrArg ContinuousLinearMap.toLinearMap
    (changeColumns_operator N.orthogonalProjectionOnto (changeColumns N.subtypeL a)).symm).trans
    (congrArg (energyColumnEquiv (V := N)).symm (normal_columns_read_back N a))

private theorem ambient_columns_read_back (N : Submodule ℝ V) (a : EnergyColumnSpace V) :
    changeColumns N.subtypeL (changeColumns N.orthogonalProjectionOnto a)=projectColumns N.starProjection a := by
  change _ = changeColumns N.starProjection a
  apply PiLp.ext
  intro i
  rw [changeColumns_entry,changeColumns_entry,changeColumns_entry]
  rfl
end NormalColumns

/-- Transport relative fillings along explicit inverse continuous coordinate
maps. Membership in the distinguished subspace is preserved in both
directions, including for all intermediate boundary positions. -/
private theorem relative_via_coordinates {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (r : C(Y,Z)) (l : C(Z,Y)) (fixed : ∀ y,l (r y)=y) (S : Set Y) (T : Set Z)
    (restrict : ∀ y∈S,r y∈T) (recover : ∀ z∈T,l z∈S)
    (d : ℕ) (fill : RelativeDiskContractions d T) : RelativeDiskContractions d S := by
  intro m fee f side
  obtain ⟨H,start,last,boundary⟩ := fill m fee (r.comp f) (fun s => restrict _ (side s))
  exact ⟨l.comp H,fun v => (congrArg l (start v)).trans (fixed _),fun v => recover _ (last v),
    fun t s => recover _ (boundary t s)⟩

private theorem relative_homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (S : Set Y) (T : Set Z) (zero : ∀ y, e y ∈ T ↔ y ∈ S)
    (d : ℕ) (fill : RelativeDiskContractions d T) : RelativeDiskContractions d S := by
  refine relative_via_coordinates ⟨e,e.continuous⟩ ⟨e.symm,e.symm.continuous⟩
    e.symm_apply_apply S T (fun y hy => (zero y).mpr hy) ?_ d fill
  intro z hz
  apply (zero (e.symm z)).mp
  rwa [e.apply_symm_apply]

private theorem three_positive_windows {P : ℝ → Prop} {a b c : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (build : ∀ t : ℝ,t∈Ioc 0 a → t∈Ioc 0 b → t∈Ioc 0 c → |t|≤c → P t) :
    ∃ η : ℝ,0<η ∧ ∀ t∈Ioc 0 η,P t := by
  refine ⟨min a (min b c),lt_min ha (lt_min hb hc),?_⟩
  intro t ht
  obtain ⟨ta,tbc⟩ := le_min_iff.mp ht.2
  obtain ⟨tb,tc⟩ := le_min_iff.mp tbc
  exact build t ⟨ht.1,ta⟩ ⟨ht.1,tb⟩ ⟨ht.1,tc⟩ ((abs_of_pos ht.1).le.trans tc)

private theorem lift_read_on_image {X Y : Type*} (lift : X → Y) (read : Y → X)
    (back : ∀ x, read (lift x) = x) (x : X) :
    lift (read (lift x)) = lift x :=
  congrArg lift (back x)

private def sectionHomeomorph {A X T : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace T] {S : A → Prop}
    (U : X → Prop) {V : Subtype U × T → Prop}
    (read : C(A,X × T)) (lift : C(X × T,A))
    (left : ∀ p : Subtype S, lift (read p.val)=p.val)
    (right : ∀ u, read (lift u)=u)
    (radius : ∀ p : Subtype S,U (read p.val).1)
    (forward : ∀ p : Subtype S,V (⟨(read p.val).1,radius p⟩,(read p.val).2))
    (back : ∀ q : Subtype V,S (lift (q.val.1.val,q.val.2))) :
    Subtype S ≃ₜ Subtype V where
  toFun p := ⟨(⟨(read p.val).1,radius p⟩,(read p.val).2),forward p⟩
  invFun q := ⟨lift (q.val.1.val,q.val.2),back q⟩
  left_inv p := Subtype.ext (left p)
  right_inv q := by
    have inv := right (q.val.1.val,q.val.2)
    have fstEq := congrArg Prod.fst inv
    have sndEq := congrArg Prod.snd inv
    exact Subtype.ext (Prod.ext (Subtype.ext fstEq) sndEq)
  continuous_toFun := by
    have cr : Continuous (fun p : Subtype S => read p.val) := read.continuous.comp continuous_subtype_val
    exact ((cr.fst.subtype_mk _).prodMk cr.snd).subtype_mk _
  continuous_invFun := by
    have cf : Continuous (fun q : Subtype V => (q.val.1.val,q.val.2)) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (lift.continuous.comp cf).subtype_mk _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'

variable (e : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε)
  («λ₀» : ℝ) (R : OldLine n → M × Icc lo hi → ℝ) (hR : ∀ i y,0<R i y)

local notation "Ept" => materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
  (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
  (lo := lo) (hi := hi) (f := f) (seed := seed) (e := e) («λ₀» := «λ₀») R hR
local notation "Pol" => (e.samples → G →L[ℝ] Amb)
local notation "Vary" => Variables (OldLine n) EC Pol
local notation "Point" => (Slo × Vary) × unitInterval
local notation "Good" => materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) «D» raw z m ρ sf θ d ds ε δ C e.fourier

local notation "TruePath" y:max => {p : C(unitInterval,Arr × Pol) // Endpoint.Genuine (Ept y) (Good y) p}
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)

local notation "NF" y:max => EnergyColumnSpace (Nrm (Prod.fst (y : Slo)))
local notation "NP" y:max => (e.samples → Old (Prod.fst (y : Slo)) →L[ℝ] Nrm (Prod.fst y))
local notation "Intr" y:max => ((OldLine n → NF y) × NP y)
local notation "Sect" y:max => Endpoint.goodSpace (Ept y) (Good y)
local notation "IntGood" y:max => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) (P := NP y) «D» raw z m ρ sf θ d ds δ C ε (Prod.fst (y : Slo)) (Prod.snd y)
  e.fourier (fun i => R i y) (ContinuousLinearMap.id ℝ (NP y))
local notation "Pair" y:max => nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε (Prod.fst (y : Slo)) (Prod.snd y) e.fourier (fun i => R i y)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g e «λ₀» R hR}

private def liftState (y : Slo) : C(Intr y, Arr × Pol) where
  toFun p := (fun i => changeColumns (Nrm y.1).subtypeL (p.1 i),fun j => liftPoly «D» (f := f) y.1 (p.2 j))
  continuous_toFun := (continuous_pi (fun i => (changeColumns (Nrm y.1).subtypeL).continuous.comp
    ((continuous_apply i).comp continuous_fst))).prodMk (continuous_pi (fun j => by
      change Continuous (fun p : Intr y => (Nrm y.1).subtypeL.comp ((p.2 j).comp (ProbeRetraction.original «D» y.1)))
      exact continuous_const.clm_comp (((continuous_apply j).comp continuous_snd).clm_comp continuous_const)))

private def readState (y : Slo) : C(Arr × Pol, Intr y) where
  toFun p := (fun i => changeColumns (Nrm y.1).orthogonalProjectionOnto (p.1 i),fun j => compressPoly «D» (f := f) y.1 (p.2 j))
  continuous_toFun := (continuous_pi (fun i => (changeColumns (Nrm y.1).orthogonalProjectionOnto).continuous.comp
    ((continuous_apply i).comp continuous_fst))).prodMk (continuous_pi (fun j => by
      change Continuous (fun p : Arr × Pol => (Nrm y.1).orthogonalProjectionOnto.comp
        ((p.2 j).comp (originalProbes «D».atlas y.1)))
      exact continuous_const.clm_comp (((continuous_apply j).comp continuous_snd).clm_comp continuous_const)))

local notation "liftY" y:max => liftState («D» := «D») (f := f) (e := e) y
local notation "readY" y:max => readState («D» := «D») (f := f) (e := e) y

private theorem read_lift (y : Slo) (p : Intr y) : (readY y) ((liftY y) p)=p := by
  apply Prod.ext
  · funext i
    exact normal_columns_read_back (Nrm y.1) (p.1 i)
  · funext j
    exact compress_liftPoly «D» (f := f) y.1 (p.2 j)

private theorem lift_read (y : Slo) (p : Sect y) : (liftY y) ((readY y) p.val)=p.val := by
  apply Prod.ext
  · funext i
    exact (ambient_columns_read_back (Nrm y.1) (p.val.1 i)).trans (p.property.1 i).1
  · exact p.property.2.1

private theorem liftedGood_iff (y : Slo) (p : Intr y) :
    (liftY y) p ∈ Good y ↔
      (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm y.1)).symm (p.1 i)).range) ∧
      ∀ k,Surjective (fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 e.fourier p.1 p.2 k) := by
  have B (i) : ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (((liftY y) p).1 i))).toLinearMap =
      (energyColumnEquiv (V := Nrm y.1)).symm (p.1 i) :=
    projected_lift_operator (Nrm y.1) (p.1 i)
  have U : (fun j => compressPoly «D» (f := f) y.1 (((liftY y) p).2 j))=p.2 := funext fun j => compress_liftPoly «D» (f := f) y.1 (p.2 j)
  change ((∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Amb)).symm (changeColumns (Nrm y.1).subtypeL (p.1 i))).range) ∧
    ∀ k,Surjective (indexedOperator (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f)
      (code := code) «D» raw z sf ds m ρ θ d δ C ε e.fourier y.1 y.2
      (fun i => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (((liftY y) p).1 i))).toLinearMap)
      (fun j => compressPoly «D» (f := f) y.1 (((liftY y) p).2 j)) k)) ↔ _
  simp_rw [normal_column_rank,B,U]
  rfl

/-- The two actual good spaces in the same slow fiber are homeomorphic.
The first coordinates preserve the Hilbert norms of all four-column arrays. -/
private def materialGoodCoordinates (y : Slo) : Sect y ≃ₜ IntGood y := by
  let r (p : Sect y) := (readY y) p.val
  have radius (p : Sect y) (i) : ‖(r p).1 i‖=R i y := by
    have restore := congrArg (fun z : Arr × Pol => z.1 i) (lift_read (e := e) (R := R) (hR := hR) («λ₀» := «λ₀») y p)
    exact (normal_column_norm (Nrm y.1) ((r p).1 i)).symm.trans ((congrArg norm restore).trans (p.property.1 i).2)
  let forget (q : IntGood y) : Intr y := (q.val.1.val,q.val.2)
  refine sectionHomeomorph (A := Arr × Pol) (X := OldLine n → NF y) (T := NP y)
    (V := IntGood y) (fun z : OldLine n → NF y => ∀ i, ‖z i‖=R i y)
    (readY y) (liftY y) (lift_read (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y)
    (read_lift (e := e) y) radius ?_ ?_
  · intro p
    exact (liftedGood_iff (e := e) y (r p)).mp ((lift_read (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y p).symm ▸ p.property.2.2)
  · intro q
    let u := forget q
    refine ⟨fun i => ⟨?_,(normal_column_norm (Nrm y.1) (u.1 i)).trans (q.val.1.property i)⟩,?_,?_⟩
    · have fixed := lift_read_on_image (changeColumns (Nrm y.1).subtypeL)
        (changeColumns (Nrm y.1).orthogonalProjectionOnto) (normal_columns_read_back (Nrm y.1)) (u.1 i)
      exact (ambient_columns_read_back (Nrm y.1) (changeColumns (Nrm y.1).subtypeL (u.1 i))).symm.trans fixed
    · funext j
      have fixed := lift_read_on_image (liftPoly «D» (f := f) y.1) (compressPoly «D» (f := f) y.1)
        (compress_liftPoly «D» (f := f) y.1) (u.2 j)
      exact fixed
    · exact (liftedGood_iff (e := e) y u).mpr q.property

local notation "Ecoord" y:max => materialGoodCoordinates (e := e) (R := R) (hR := hR) («λ₀» := «λ₀») y

/-- On the literal zero-polynomial locus both presentations use the same
zero. No angular or polynomial evaluation has been discarded. -/
private theorem materialGoodCoordinates_zero (y : Slo) (p : Sect y) :
    ((Ecoord y) p).val.2=0 ↔ p.val.2=0 := by
  constructor
  · intro small
    have restore := congrArg Prod.snd (lift_read (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y p)
    change (fun j => liftPoly «D» (f := f) y.1 (((Ecoord y) p).val.2 j))=p.val.2 at restore
    rw [small] at restore
    exact restore.symm.trans (by funext j; ext v; simp [liftPoly])
  · intro small
    change (fun j => compressPoly «D» (f := f) y.1 (p.val.2 j))=0
    rw [small]
    funext j
    ext v
    simp [compressPoly]

/-- The connectivity proved in the intrinsic normal and polynomial
coordinates gives the required genuine-path spheres in the material
coordinates, at the chosen enlarged endpoint in the same fiber. -/
private theorem material_genuine_spheres_of_comparison (y : Slo) (paid : ((Ept y).value,(Ept y).poly)∈Good y)
    (hn : 100≤n) (inj : Injective (mfderiv IM 𝓘(ℝ,Amb) f y.1)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := IM) (code := code) «D» raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (compare : ∀ k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map (Pair y))) :
    SphereNullhomotopies (n+1) (TruePath y) := by
  have rel := (original_good_path_spheres_of_comparison (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 e.fourier b
    (fun i => R i y) g hn inj κ frames (fun i => hR i y) hf hsol compare).1
  apply Endpoint.genuine_spheres_of_relative_disks (Ept y) (Good y) paid
  exact relative_homeomorph (Ecoord y) ((Ept y).smallSpace (Good y))
    {w : IntGood y | w.val.2=0}
    (materialGoodCoordinates_zero (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y) (n+1) rel

/-- Start from the elected exact held window once. The polynomial samples
are chosen before the independent radii. Original relative comparison
at the resulting samples then produces a smooth bare endpoint together
with a uniform norm bound for solutions at every material and pulse mark. -/
private theorem elect_smooth_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε' y.1 y.2 E.fourier (fun i => radius i (y.1,y.2.val))))) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
          (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧
            ∃ Q : (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' k).ker,
            (Q : Old k.1)=heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' g k (ProbeRetraction.original «D» k.1 t) ∧
            SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨a,ha,elect⟩ := elect_prescribed_radii_endpoint (b := b) («D» := «D») (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (seed := seed) (g := g) (by omega) hf hflag hsite hinner href imm win
  obtain ⟨b₀,κ,hb,_,frames⟩ := NativeExactHeldWindow.optional_frames «D» raw z sf ds b m ρ θ d g lo hi δ C code
    hn hf hflag hsite hinner win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine three_positive_windows ha hb ha₀ ?_
  intro ε' ea eb es epsAbs
  have smooth := (works ε' epsAbs).1
  have onto (k : Marks) := ((paid ε' es).2.2.2 k).1.1
  obtain ⟨E,threshold⟩ := elect ε' ea
  refine ⟨E,?_⟩
  intro radius rad hr compare
  let r (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have rc (i) : Continuous (r i) := (rad i).continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))
  obtain ⟨μ,_,_,_,_,endpoint⟩ := threshold r rc hr
  apply smooth_small_of_genuine_path_spheres b «D» raw z m ρ sf θ d ds ε' δ C code seed g E μ r hr ord
    radius rc (fun _ _ => rfl) href imm rad hf hflag hsite hinner smooth onto
  intro y
  exact material_genuine_spheres_of_comparison (e := E) («λ₀» := μ) (R := r) (hR := hr) (g := g)
    y (endpoint μ le_rfl y) hn (imm y.1) κ (frames ε' eb) hf smooth (compare y)

end SprayComparison

attribute [local instance] NewBatch05.realAngleChartedSpace

private theorem harmonicReadContinuous {X : Type*} [TopologicalSpace X] {p : ℕ}
    (k : Fin p → ℤ) (j : Fin 2) :
    Continuous (fun v : X × (Fin p → Real.Angle) =>
      ![Stress.fourHarmonicAccelerationColumn (markedIntegerAngle k v.2),
        Stress.fourHarmonicAccelerationVelocity (markedIntegerAngle k v.2)] j) := by
  let angle (v : X × (Fin p → Real.Angle)) := markedIntegerAngle k v.2
  have hrow : Continuous (fun t : Fin p → AddCircle (2*Real.pi) =>
      ∑ l, k l • t l) :=
    continuous_finsetSum _ fun l _ => (continuous_zsmul (k l)).comp (continuous_apply l)
  have char : Continuous angle := hrow.comp continuous_snd
  fin_cases j
  · change Continuous (fun v : X × (Fin p → Real.Angle) => Stress.fourHarmonicAccelerationColumn (angle v))
    exact Stress.fourHarmonicAcceleration_readings.1.continuous.comp char
  · change Continuous (fun v : X × (Fin p → Real.Angle) => Stress.fourHarmonicAccelerationVelocity (angle v))
    exact Stress.fourHarmonicAcceleration_readings.2.1.continuous.comp char

private theorem readbackOnKernel {I J X V : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Submodule ℝ X) (N : Submodule ℝ V) (e : I ≃ J) (row : J → X →L[ℝ] ℝ)
    (B : I → FourEnergy →L[ℝ] V) (normal : ∀ i t,B i t∈N)
    (u : J → FourEnergy) (w : P) :
    (∑ i : I,((row (e i)).comp P.subtypeL).smulRight ((B i).codRestrict N (normal i) (u (e i)))) w =
    (∑ l : J,(row l).toLinearMap.smulRight
      ((N.orthogonalProjectionOnto.comp (energyColumnOperator (columnCoordinates (B (e.symm l))))).toLinearMap
        (u l))) w.val := by
  let a (l : J) : N := row l w.val • N.orthogonalProjectionOnto (B (e.symm l) (u l))
  calc
    _ = ∑ i : I,a (e i) := by
      simp only [ContinuousLinearMap.sum_apply,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      change row (e i) w.val • ((B i).codRestrict N (normal i) (u (e i))) = a (e i)
      simp only [a,Equiv.symm_apply_apply]
      apply congrArg (fun y : N => row (e i) w.val • y)
      apply Subtype.ext
      exact (N.starProjection_eq_self_iff.mpr (normal i (u (e i)))).symm
    _ = ∑ l : J,a l := e.sum_comp a
    _ = _ := by
      simp only [a,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,operator_coordinates,
        ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply]

private theorem surjectiveAlongEquiv {A B Y : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B) (L : A → Y) (R : B → Y)
    (read : ∀ w,L w=R (e w)) : Surjective L ↔ Surjective R := by
  constructor
  · intro h y
    obtain ⟨w,hw⟩ := h y
    exact ⟨e w,(read w).symm.trans hw⟩
  · intro h y
    obtain ⟨v,hv⟩ := h y
    exact ⟨e.symm v,(read _).trans ((congrArg R (e.apply_symm_apply v)).trans hv)⟩

private theorem energyOfColumn {m : ℕ} (a : EnergyColumnSpace (EuclideanSpace ℝ (Fin m)))
    {r : ℝ} (hr : ‖a‖=r) : seedColumnEnergy (energyColumnOperator a)=r^2 := by
  have h := energyColumn_norm_sq (energyColumnOperator a).toLinearMap
  change ‖columnCoordinates (energyColumnOperator a)‖^2=seedColumnEnergy (energyColumnOperator a) at h
  rw [coordinates_operator,hr] at h
  exact h.symm

private theorem orderedSeedEq {I Y Z : Type*} (A A' : I → Y → Z)
    (agree : Set.EqOn (fun y i => A' i y) (fun y i => A i y) univ) : A'=A :=
  funext fun i => funext fun y => congrFun (agree (mem_univ y)) i

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

def sprayTwoReads (v : UnitMark) (i : Label) : Fin 2 → FourEnergy :=
  ![integerEnergyValue z.oldRows v.2 (ℓ i),
    accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows (ℓ i)) v.2))]

theorem sprayTwoReads_independent (v : UnitMark) (i : Label) : LinearIndependent ℝ (sprayTwoReads z v i) :=
  Stress.fourHarmonicAcceleration_readings.2.2.2.1
    (markedIntegerAngle (z.oldRows (ℓ i)) v.2)

theorem sprayTwoReads_continuous (i : Label) (j : Fin 2) : Continuous (fun v : UnitMark => sprayTwoReads z v i j) := by
  exact harmonicReadContinuous (X := UnitSlow) (z.oldRows (ℓ i)) j

/-- The TB01 compressed map, evaluated on an original held stress,
is the identical physical weak operator, with the old batch order restored.
This holds at every table of genuine normal columns. -/
theorem spray_compression_eq (ord : lo≤hi) (v : UnitMark) (B : Raw)
    (normal : ∀ i t,B i t∈Nrm v.1.1) (Q : (Held ord v).ker) :
    let old : (Hold (sprayMark ord v)).ker := ⟨Q.val,(sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v) ▸ Q.property⟩
    (∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0))) Q =
    wk (fun l => columnCoordinates (B ((sprayLabel n).symm l))) (sprayMark ord v) old := by
  intro old
  exact readbackOnKernel (Held ord v).ker (Nrm v.1.1) (sprayLabel n)
    (originalMaskedOptional (I := IM) «D» raw z sf ds v.1.1) B normal (integerEnergyValue z.oldRows v.2) Q

private theorem spray_compression_clm_iff (ord : lo≤hi) (v : UnitMark) (B : Raw)
    (normal : ∀ i t,B i t∈Nrm v.1.1) :
    Surjective ((∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0))) : (Held ord v).ker →L[ℝ] Nrm v.1.1) ↔
      Surjective (wk (fun l => columnCoordinates (B ((sprayLabel n).symm l))) (sprayMark ord v)) := by
  let e : (Held ord v).ker ≃ₗ[ℝ] (Hold (sprayMark ord v)).ker :=
    LinearEquiv.ofEq _ _ (sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v)
  exact surjectiveAlongEquiv e _ _ (spray_compression_eq (f := f) «D» raw z m ρ sf θ d ds ε δ C code ord v B normal)

theorem spray_compression_surjective_iff (ord : lo≤hi) (v : UnitMark) (B : Raw)
    (normal : ∀ i t,B i t∈Nrm v.1.1) :
    Surjective (∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0))) ↔
      Surjective (wk (fun l => columnCoordinates (B ((sprayLabel n).symm l))) (sprayMark ord v)) := by
  simpa only [Surjective, Finset.sum_apply, ContinuousLinearMap.sum_apply] using
    (spray_compression_clm_iff «D» raw z m ρ sf θ d ds ε δ C code ord v B normal)

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

/-- The whole raw ball, expressed with the elected old labels and
the original weak operator on the original held kernel. -/
def NativePhysicalSprayAt (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) : Prop :=
    let Ω := Ωat B radius ord
    ∃ hnΩ : ∀ q y i t,Ω q y i t∈Nrm y.1,
      let «G» := fun (v : UnitMark) (q : Raw) i j =>
        (Ω q v.1 i).codRestrict (Nrm v.1.1) (hnΩ q v.1 i) (sprayTwoReads z v i j)
      ContMDiff (𝓘(ℝ,Raw).prod UnitModel) 𝓘(ℝ,Raw) ∞ (fun t : Raw×UnitSlow => Ω t.1 t.2) ∧
      (∀ y i,Ω 0 y i=(Coeffs B ord) i y) ∧
      (∀ q y i,seedColumnEnergy (Ω q y i)=(Rads radius ord) i y ^ 2) ∧
      ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
        (∀ i,3≤Module.finrank ℝ ((Ω q v.1 i).codRestrict (Nrm v.1.1) (hnΩ q v.1 i)).toLinearMap.range) ∧
        Surjective (wk (fun i => columnCoordinates (Ω q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
        HasFDerivAt («G» v) (fderiv ℝ («G» v) q) q ∧ Surjective (fderiv ℝ («G» v) q)

/-- The elected field is fixed at every pulse and material point
while TB01 supplies one raw ball, preserving all ranks, energies and
held epimorphisms together with both harmonic evaluation derivatives. -/
theorem physical_ball_of_elected_field (ord : lo≤hi)
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (V : Set (M×ℝ))
    (slab : (univ:Set M) ×ˢ Icc lo hi ⊆ V) (smooth : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y)
    (rank : ∀ y : Slo,allFourRankThree (B (y.1,y.2.val)))
    (epi : ∀ k : Marks,Surjective (wk (B (k.1,k.2.2.val)) k))
    (hR : ∀ i (y : Slo),0<radius i (y.1,y.2.val)) (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (hheld : ∀ k : Marks,Surjective (Hold k)) :
    NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B := by
  unfold NativePhysicalSprayAt
  intro Ω
  let A := Coeffs B ord
  let r := Rads radius ord
  have inV (y : UnitSlow) : Time ord y∈V := slab ⟨mem_univ _,(sprayPulse lo hi ord y.2).property⟩
  have hB : ContMDiff UnitModel 𝓘(ℝ,Arr) ∞ (fun y : UnitSlow => B (Time ord y)) :=
    smooth.comp_contMDiff (spraySlow_smooth (M := M) ord) inV
  have hA (i) : ContMDiff UnitModel 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A i) :=
    (energyColumnOperator (V := Amb)).contDiff.contMDiff.comp ((contMDiff_pi_module_iff.mp hB) (ℓ i))
  have oldNormal (i : Label) (y : UnitSlow) (t : FourEnergy) : A i y t∈Nrm y.1 :=
    (normal _ (inV y) _).1 t
  have energy (i : Label) (y : UnitSlow) : seedColumnEnergy (A i y)=r i y ^ 2 :=
    energyOfColumn (B (Time ord y) (ℓ i)) (normal _ (inV y) _).2
  have oldRank (i : Label) (y : UnitSlow) : 3≤Module.finrank ℝ (A i y).toLinearMap.range :=
    rank (spraySlow ord y) (ℓ i)
  let φ (i : HeldIndex) (x : M) := Sol x (sprayHeldIndex «D» i)
  let diagonal (i : HeldIndex) (v : UnitMark) :=
    pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord v.1.2).val (sprayHeldIndex «D» i)
  let amp (i : HeldIndex) (v : UnitMark) :=
    siteAmplitude (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) d (sprayHeldIndex «D» i) v.1.1
  let mask (i : Label) (v : UnitMark) := installedOptionalMask «D» sf ds (ℓ i) v.1.1
  have cm : ContMDiff MarkModel IM ∞ (fun v : UnitMark => v.1.1) := contMDiff_fst.fst
  have cd (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (diagonal i) := by
    by_cases eq : sprayHeldIndex «D» i=Fin.last «D».beforePulse
    · simp only [diagonal,pulseDiagonal,if_pos eq]
      exact ((spraySlow_smooth (M := M) ord).snd.comp contMDiff_fst)
    · simp only [diagonal,pulseDiagonal,if_neg eq]
      exact contMDiff_const
  have ca (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (amp i) := (siteAmplitude_contMDiff upperSiteLabel d hinner _).comp cm
  have cq (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (mask i) :=
    (installedOptionalMask_smooth «D» sf ds hflag hsite _).comp cm
  have initial (v : UnitMark) : Surjective ((∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((A i v.1).codRestrict (Nrm v.1.1) (oldNormal i v.1) (sprayTwoReads z v i 0))) : (Held ord v).ker →L[ℝ] Nrm v.1.1) := by
    apply (spray_compression_clm_iff (f := f) «D» raw z m ρ sf θ d ds ε δ C code
      ord v (fun i => A i v.1) (fun i => oldNormal i v.1)).mpr
    have old : (fun l => columnCoordinates (A ((sprayLabel n).symm l) v.1))=B (Time ord v.1) := by
      funext l
      simp only [A,Equiv.apply_symm_apply,coordinates_operator]
    rw [old]
    exact epi (sprayMark ord v)
  have result := referenceNormalSprayGlobalFamily_exists_natural_stress_physical_ball
    (n := n) (M := M) (n/20) f href imm r (fun _ _ => (1:ℝ)) A
    (fun i y => hR (ℓ i) (spraySlow ord y)) (fun i => (rad (ℓ i)).comp (spraySlow_smooth (M := M) ord))
    (fun _ => contMDiff_const) (fun i => (hA i).continuous) oldNormal energy oldRank
    (S₀ := univ) (O := univ) isClosed_univ Filter.univ_mem (fun i => (hA i).contMDiffOn)
    (sprayTwoReads z) (sprayTwoReads_continuous z) (sprayTwoReads_independent z) (fun _ _ => rfl)
    (Held ord) Row (count n) (colors n) (masterSlowMap axis raw) (masterSlowMap_smooth axis raw hf)
    φ (fun i => (contMDiff_pi_module_iff.mp hsol) (sprayHeldIndex «D» i))
    (fun a l => sprayMasterRow z a l 0) (fun a l => sprayMasterRow z a l 1)
    (fun i => z.oldRows (ℓ i)) (fun i => recv (sprayHeldIndex «D» i)) diagonal amp mask cd ca cq δ C
    (fun i => Detector (sprayHeldIndex «D» i)) (sprayHeld_surjective «D» raw z m ρ θ d ds ε δ C code ord hheld)
    (1:ℝ) zero_lt_one
    (fun v Q i => sprayHeld_natural «D» raw z m ρ θ d ds ε δ C code ord v Q i)
    (fun v Q i => sprayRow_natural «D» raw z sf ds v Q i) initial
  obtain ⟨A',hn',_,_,eq,_,_,ball⟩ := result
  rw [orderedSeedEq A A' eq] at ball
  obtain ⟨hnΩ,sm,origin,allEnergy,a,ha,all⟩ := ball
  refine ⟨hnΩ,?_⟩
  intro G₀
  refine ⟨sm,origin,?_,a,ha,?_⟩
  · intro q y i
    exact allEnergy q y i
  · intro q hq v
    obtain ⟨hRank,hOnto,hd,hD⟩ := all q hq v
    exact ⟨hRank,(spray_compression_clm_iff (f := f) «D» raw z m ρ sf θ d ds ε δ C code
      ord v (Ω q v.1) (hnΩ q v.1)).mp hOnto,hd,hD⟩

/-- Elect one table and one TB01 sphere spray for the same ε, integer
data, Fourier samples, independent radii and original material-pulse
interval. The original deleted-pair comparison is the only remaining
topological input. -/
theorem elect_physical_spray_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε' y.1 y.2 E.fourier (fun i => radius i (y.1,y.2.val))))) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
          (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧
            ∃ Q : (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' k).ker,
            (Q : Old k.1)=heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' g k (ProbeRetraction.original «D» k.1 t) ∧
            SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f (B (k.1,k.2.2.val)) k Q=v) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B := by
  obtain ⟨a,ha,all⟩ := SprayComparison.elect_smooth_from_original_comparison (b := b) («D» := «D»)
    (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min a a₀,lt_min ha ha₀,?_⟩
  intro ε' he
  have e₀ : ε'∈Ioc 0 a₀ := ⟨he.1,he.2.trans (min_le_right _ _)⟩
  obtain ⟨E,fields⟩ := all ε' ⟨he.1,he.2.trans (min_le_left _ _)⟩
  refine ⟨E,?_⟩
  intro radius rad hr compare
  obtain ⟨V,B,L,op,slab,price,smooth,normal,rank,solve⟩ := fields radius rad hr compare
  refine ⟨V,B,L,op,slab,price,smooth,normal,rank,solve,?_⟩
  have hs := (works ε' (by rw [abs_of_pos he.1]; exact e₀.2)).1
  refine physical_ball_of_elected_field (f := f) «D» raw z m ρ sf θ d ds ε' δ C code ord radius B V
    slab smooth normal rank ?_ hr rad href imm hf hflag hsite hinner hs (fun k => ((paid ε' e₀).2.2.2 k).1.1)
  intro k v
  obtain ⟨_,_,Q,_,hQ⟩ := solve k v
  exact ⟨Q,hQ⟩

#print axioms spray_compression_eq
#print axioms spray_compression_surjective_iff
#print axioms physical_ball_of_elected_field
#print axioms elect_physical_spray_from_original_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
