import CriticalEmbedding.Coefficients.NativeGoodPathHurewicz
import CriticalEmbedding.Coefficients.NativeGenuinePathSection
import CriticalEmbedding.Coefficients.NativeGlobalThom
import CriticalEmbedding.Reference.C1Realization

/-! # The original path fiber in ambient probe coordinates

The four normal columns embed isometrically in the ambient coefficient
arrays. The elected probe retraction writes each polynomial coefficient
as an actual map on original stresses. Reading and restoring these
coordinates preserves every Fourier equation and every individual
radius, including the distinguished zero-polynomial subspace. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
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

open CategoryTheory CategoryTheory.Limits ColorCarrier ColorCarrier.RelativeDisks

section NormalColumns
variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Apply a fixed linear map to the four physical energy columns. -/
def changeColumns (T : F →L[ℝ] V) : EnergyColumnSpace F →L[ℝ] EnergyColumnSpace V :=
  columnCoordinates.comp (((ContinuousLinearMap.compL ℝ FourEnergy F V) T).comp energyColumnOperator)

theorem changeColumns_operator (T : F →L[ℝ] V) (a : EnergyColumnSpace F) :
    energyColumnOperator (changeColumns T a)=T.comp (energyColumnOperator a) :=
  operator_coordinates _

theorem changeColumns_linear (T : F →L[ℝ] V) (a : EnergyColumnSpace F) :
    energyColumnEquiv.symm (changeColumns T a)=T.toLinearMap.comp (energyColumnEquiv.symm a) :=
  congrArg ContinuousLinearMap.toLinearMap (changeColumns_operator T a)

theorem changeColumns_entry (T : F →L[ℝ] V) (a : EnergyColumnSpace F) (i : Fin 4) :
    changeColumns T a i=T (a i) := by
  have entry := congrArg (fun B : EnergyColumnSpace F => B i) (coordinates_operator a)
  exact congrArg T entry

theorem normal_column_norm (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    ‖changeColumns N.subtypeL a‖=‖a‖ := by
  have sq : ‖changeColumns N.subtypeL a‖^2=‖a‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [changeColumns_entry]
    rfl
  nlinarith [norm_nonneg (changeColumns N.subtypeL a),norm_nonneg a]

theorem normal_column_rank (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (changeColumns N.subtypeL a)).range =
      Module.finrank ℝ ((energyColumnEquiv (V := N)).symm a).range := by
  rw [changeColumns_linear,LinearMap.range_comp]
  exact (((energyColumnEquiv (V := N)).symm a).range.equivMapOfInjective N.subtype Subtype.val_injective).finrank_eq.symm

theorem normal_columns_read_back (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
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

theorem ambient_columns_read_back (N : Submodule ℝ V) (a : EnergyColumnSpace V) :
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
theorem relative_via_coordinates {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (r : C(Y,Z)) (l : C(Z,Y)) (fixed : ∀ y,l (r y)=y) (S : Set Y) (T : Set Z)
    (restrict : ∀ y∈S,r y∈T) (recover : ∀ z∈T,l z∈S)
    (d : ℕ) (fill : RelativeDiskContractions d T) : RelativeDiskContractions d S := by
  intro m fee f side
  obtain ⟨H,start,last,boundary⟩ := fill m fee (r.comp f) (fun s => restrict _ (side s))
  exact ⟨l.comp H,fun v => (congrArg l (start v)).trans (fixed _),fun v => recover _ (last v),
    fun t s => recover _ (boundary t s)⟩

-- Transfer one part of an election without expanding its final assertion.
private theorem passChoice {α : Sort*} {P Q : α → Prop} (h : ∃ a, P a)
    (step : ∀ a, P a → Q a) : ∃ a, Q a :=
  h.elim fun a ha => ⟨a, step a ha⟩

private theorem passChoiceWith {α : Sort*} {A P Q : α → Prop} (h : ∃ a, A a ∧ P a)
    (step : ∀ a, A a → P a → Q a) : ∃ a, A a ∧ Q a :=
  h.elim fun a ha => ⟨a, ha.1, step a ha.1 ha.2⟩

private theorem passFact {A P Q : Prop} (h : A ∧ P) (step : A → P → Q) : A ∧ Q :=
  ⟨h.1, step h.1 h.2⟩

private theorem passFacts {A B P Q : Prop} (h : A ∧ B ∧ P) (step : A → B → P → Q) : A ∧ B ∧ Q :=
  ⟨h.1, h.2.1, step h.1 h.2.1 h.2.2⟩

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
def materialGoodCoordinates (y : Slo) : Sect y ≃ₜ IntGood y := by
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
theorem materialGoodCoordinates_zero (y : Slo) (p : Sect y) :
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
theorem material_genuine_spheres_of_comparison (y : Slo) (paid : ((Ept y).value,(Ept y).poly)∈Good y)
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
theorem elect_smooth_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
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

/-- Fix one coupling and polynomial before prescribing the radii. Comparison
of the original good pair at each slow point gives a continuous path section
and smooth coefficients at every scale beyond the radius-dependent bound. -/
theorem choose_prescribed_radii_smooth_endpoint_of_original_comparison
    (hn : 100≤n) (ord : lo≤hi)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames «D» raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε) ∧
      ∃ endpoint : Endp ε,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) «D» raw z m ρ sf θ d ds ε δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i (y : Slo),ηR<radius i (y.1,y.2.val)) ∧
            ∀ scale≥μ,
              let atPoint := materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
                (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
                (f := f) (seed := seed) (e := endpoint) («λ₀» := scale)
                (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
              (∀ y : Slo, ((atPoint y).value,(atPoint y).poly) ∈ good y) ∧
              ((∀ (y : Slo) (k : ℕ), 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
                  (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
                    (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 endpoint.fourier
                    (fun i => radius i (y.1,y.2.val))))) →
              ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
                (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
                ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
                  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds ε δ C f radius A ∧
                  ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                    IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                    (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                    (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                    (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                      (Q : Old k.1)=project k (ProbeRetraction.original «D» k.1 t) ∧
                      SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f (B (k.1,k.2.2.val)) k Q=v)) := by
  obtain ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,paid,endpoint,thresholds⟩ :=
    choose_prescribed_radii_endpoint_with_solution (b := b) («D» := «D») (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) (by omega : 11≤n) hf hflag hsite hcut href imm full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,endpoint,?_⟩
  intro good held project radius rad positive
  let restricted (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have rc (i : OldLine n) : Continuous (restricted i) :=
    (rad i).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨μ,ηR,hμ,hηR,floorRad,endpointGood⟩ := thresholds restricted rc positive
  refine ⟨μ,ηR,hμ,hηR,floorRad,?_⟩
  intro scale hscale atPoint
  refine ⟨endpointGood scale hscale,?_⟩
  intro compare
  have spheres (y : Slo) : SphereNullhomotopies (n+1)
      {p : C(unitInterval,Arr × (endpoint.samples → G →L[ℝ] Amb)) // (atPoint y).Genuine (good y) p} :=
    material_genuine_spheres_of_comparison (b := b) («D» := «D») (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) (g := g) («λ₀» := scale)
      (R := restricted) (hR := positive) y (endpointGood scale hscale y) hn (imm y.1) κ geometry.2.1
      hf hs (compare y)
  obtain ⟨H,admissible⟩ := material_section_of_genuine_paths (b := b) («D» := «D») (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) (e := endpoint) («λ₀» := scale)
    (R := restricted) (hR := positive) ord rc href imm hf hflag hsite hcut hs paid spheres
  obtain ⟨A,hA⟩ := bare_of_path_section (b := b) («D» := «D») (raw := raw) (z := z) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) («λ₀» := scale) (R := restricted)
    (hR := positive) radius rc (fun _ _ => rfl) href imm H H.continuous admissible
  refine ⟨H,admissible,A,hA,?_⟩
  intro η hη
  exact SmallEndpoint.smooth_small_endpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) b «D» raw z m ρ sf θ d ds ε δ C g f radius A ord hA
    href imm rad (fun y i => positive i y) hf hflag hsite hcut hs paid hη

/-- Elect one coupling and finite endpoint for all positive prescribed radii.
The integral comparison for the original good pair supplies a global
continuous path section, then smooth coefficients with bounded solves on
the original held kernels, at every sufficiently large multiplier. -/
theorem choose_prescribed_radii_smooth_endpoint
    (hn : 100≤n) (ord : lo≤hi)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames «D» raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε) ∧
      ∃ endpoint : Endp ε,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) «D» raw z m ρ sf θ d ds ε δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i (y : Slo),ηR<radius i (y.1,y.2.val)) ∧
            ∀ scale≥μ,
              let atPoint := materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
                (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
                (f := f) (seed := seed) (e := endpoint) («λ₀» := scale)
                (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
              (∀ y : Slo, ((atPoint y).value,(atPoint y).poly) ∈ good y) ∧
              ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
                (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
                ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
                  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds ε δ C f radius A ∧
                  ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                    IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                    (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                    (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                    (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                      (Q : Old k.1)=project k (ProbeRetraction.original «D» k.1 t) ∧
                      SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,endpoint,radii⟩ :=
    choose_prescribed_radii_smooth_endpoint_of_original_comparison
      (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
      (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g)
      hn ord hf hflag hsite hcut href imm full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,endpoint,?_⟩
  intro good held project radius rad positive
  obtain ⟨μ,ηR,hμ,hηR,lower,atScale⟩ := radii radius rad positive
  refine ⟨μ,ηR,hμ,hηR,lower,?_⟩
  intro scale hscale atPoint
  obtain ⟨endpointGood,afterComparison⟩ := atScale scale hscale
  refine ⟨endpointGood,afterComparison ?_⟩
  intro y k low high
  exact Equatorial.original_native_good_pair_isIso (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 endpoint.fourier b
    (fun i => radius i (y.1,y.2.val)) g hn (imm y.1) κ geometry.2.1 (fun i => positive i y)
    hf hs k low high

/-- The smooth endpoint at a fixed coupling and a fixed geometry floor.
The selected finite Fourier family is shared by every prescribed radius. -/
def PrescribedRadiiSmoothAt (coupling floor : ℝ) : Prop :=
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C coupling floor ∧
      InstalledMixedFrames «D» raw z sf ds b m ρ θ d lo hi δ C code seed coupling ∧
      KernelTransport.ActualKernelComparison b g «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) coupling ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds coupling) ∧
      ∃ endpoint : Endp coupling,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) «D» raw z m ρ sf θ d ds coupling δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C coupling
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C coupling g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i (y : Slo),ηR<radius i (y.1,y.2.val)) ∧
            ∀ scale≥μ,
              let atPoint := materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
                (θ := θ) (d := d) (ds := ds) (ε := coupling) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
                (f := f) (seed := seed) (e := endpoint) («λ₀» := scale)
                (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
              (∀ y : Slo, ((atPoint y).value,(atPoint y).poly) ∈ good y) ∧
              ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
                (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
                ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
                  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds coupling δ C f radius A ∧
                  ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                    IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                    (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                    (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                    (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                      (Q : Old k.1)=project k (ProbeRetraction.original «D» k.1 t) ∧
                      SmallEndpoint.weak «D» raw z m ρ sf θ d ds coupling δ C code f (B (k.1,k.2.2.val)) k Q=v)

/-- A single seed on the reference immersion works for every upper bound
and all the radius families on the elected slow slab. -/
theorem choose_seed_and_prescribed_radii_smooth_endpoint
    (hn : 100≤n) (ord : lo≤hi)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C) :
    ∃ reference : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∀ upper : ℝ, 0<upper →
      ∃ coupling∈Ioo 0 upper, ∃ floor : ℝ, 0<floor ∧
        PrescribedRadiiSmoothAt (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
          (θ := θ) (d := d) (ds := ds) (lo := lo) (hi := hi) (δ := δ) (C := C) (code := code)
          (seed := reference) (g := g) coupling floor := by
  obtain ⟨reference⟩ := exists_unitReferenceSeed (by omega : 11≤n)
    (show Module.finrank ℝ (CriticalEmbedding.E n)=n by simp [CriticalEmbedding.E]) f href imm
  refine ⟨reference,?_⟩
  intro upper hu
  exact choose_prescribed_radii_smooth_endpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
    (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
    (f := f) (seed := reference) (g := g) hn ord hf hflag hsite hcut href imm full upper hu

section FiberElection



/-- The original terminal fiber with smooth endpoints on its own coupling,
normal ball and frame window for every positive upper bound. -/
def PrescribedRadiiSmoothFiber («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {f : M → ReferenceAmbient n}
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
            (pos := pos) (Nmin := Nmin) (code := code) «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code seed r ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held ∧
          ∃ κ : ℝ, 0<κ ∧ ∀ upper : ℝ, 0<upper → ∃ ε∈Ioo 0 upper,
            PrescribedRadiiSmoothAt (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
              (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
              (f := f) (seed := seed) (g := g) ε κ ∧
            (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
              TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
            ∀ (c x : M) (hx : x∈(extChartAt IM c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
              let y : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt IM c x,v,p.val)
              let H := nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
              ∃ U : Set (HeldChartMark (CriticalEmbedding.E n) (n/20)), IsOpen U ∧ y∈U ∧
                U⊆(extChartAt IM c).target ×ˢ univ ∧
                ∃ frame : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n,
                  (∀ i,ContDiffOn ℝ ∞ (frame i) U) ∧
                  (∀ t∈U, LinearIndependent ℝ (fun i => frame i t) ∧
                    Submodule.span ℝ (range fun i => frame i t)=(H t).ker) ∧
                  ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
                    MixedFrameAtParameter seed a z.oldRows x y (frameOptionalRow «D» raw z sf ds b c frame)

/-- Read the smooth switches and sites from the elected program. The terminal
fields, moving frames and prescribed-radius endpoint then use one coupling
and the same terminal geometry floor. -/
theorem prescribed_radii_smooth_of_terminal_fiber
    {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
    {f : M → ReferenceAmbient n} {Nmin : Fin 2 → ℕ}
    {f₀ : «D».Inputs → M → ℝ} {t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ}
    {b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {old : Set (OldLine n → M → ℝ)} {bank : Set (Fin 2 → M → ℝ)}
    {w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)}
    {region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)} {lo hi : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f} {r : ℝ}
    (hn : 100≤n) (ord : lo≤hi) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (href : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (fiber : NativeTerminalFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C) :
    PrescribedRadiiSmoothFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C := by
  unfold PrescribedRadiiSmoothFiber
  intro raw base
  refine passChoiceWith fiber ?_
  intro ρ _ firstData
  refine passChoiceWith firstData ?_
  intro sf _ secondData
  refine passChoiceWith secondData ?_
  intro θ _ thirdData
  refine passChoiceWith thirdData ?_
  intro sw _ properties
  refine passFacts properties ?_
  intro prog _ rowData
  refine passFact rowData ?_
  intro _ siteData
  refine passChoice siteData ?_
  intro K atK
  refine passChoice atK ?_
  intro O atO
  refine passChoice atO ?_
  intro d atD
  refine passChoice atD ?_
  intro ds atDS
  refine passChoice atDS ?_
  intro η atEta
  refine passFacts atEta ?_
  intro sites _ codeData
  refine passChoiceWith codeData ?_
  intro code _ detection
  refine passFact detection ?_
  intro _ election δ hδ J hJ hbase
  refine passChoice (election δ hδ J hJ hbase) ?_
  intro z atZ
  refine passChoice atZ ?_
  intro m atM
  refine passFacts atM ?_
  intro _ _ windows
  refine passFacts windows ?_
  intro paid terminal prefixData
  refine ⟨prefixData.1, prefixData.2, ?_⟩
  obtain ⟨a,κ,ha,hκ,works⟩ := terminal
  refine ⟨κ,hκ,?_⟩
  intro upper hu
  have hraw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i) :=
    fun i => (hf i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  obtain ⟨ε,hε,_,_,_,mixed,kernel,hs,endpoint,radii⟩ :=
    choose_prescribed_radii_smooth_endpoint («D» := «D») (b := b) (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g)
      hn ord hraw prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
      href imm paid (min upper a) (lt_min hu ha)
  obtain ⟨geometry,fields,frames⟩ := works ε ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,⟨geometry,mixed,kernel,hs,endpoint,radii⟩,fields,frames⟩

/-- Choose the reference seed and its normal ball once on the immersion,
before the receiver code, integer candidate, upper bound and radius family
are read from the original mainline fiber. -/
theorem choose_prescribed_radii_smooth_from_mainline_fiber
    {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
    {f : M → ReferenceAmbient n} {Nmin : Fin 2 → ℕ}
    {f₀ : «D».Inputs → M → ℝ} {t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ}
    {b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {old : Set (OldLine n → M → ℝ)} {bank : Set (Fin 2 → M → ℝ)}
    {w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)}
    {region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)} {lo hi : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    (hn : 100≤n) (ord : lo≤hi) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (href : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (fiber : NativeMainlineFiber (I := IM) (M := M) (n := n) (pos := pos)
      «D» Nmin f₀ t b g old bank w region lo hi C) :
    ∃ reference : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
      PrescribedRadiiSmoothFiber «D» reference r Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨reference⟩ := exists_unitReferenceSeed (by omega : 11≤n)
    (show Module.finrank ℝ (CriticalEmbedding.E n)=n by simp [CriticalEmbedding.E]) f href imm
  obtain ⟨r,hr,rank⟩ := reference.rank_neighborhood href imm
  have terminal := NativeMainlineFiber.terminal («D» := «D») (b := b) (g := g) (lo := lo) (hi := hi)
    (C := C) reference r rank Nmin f₀ t old bank w region fiber
  exact ⟨reference,r,hr,prescribed_radii_smooth_of_terminal_fiber hn ord hf href imm terminal⟩

/-- On the given immersion, choose the inventory inside its prescribed
neighborhoods, the common reference seed and normal ball, and the original
affine data. Every positive-volume code region then has the prescribed-radius
smooth fiber on that same election. -/
theorem exists_native_prescribed_radii_smooth (hn : nativeBasicRankThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<MeasureTheory.volume region →
          PrescribedRadiiSmoothFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C := by
  intro hd
  have h100 : 100≤n := by
    have h : nativeCoefficientThreshold 35≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    dsimp only [nativeCoefficientThreshold] at h
    omega
  refine passChoice (exists_native_terminal (n := n) (M := M) hn f hf hiF g U hU Nmin lo hi hl) ?_
  intro seed choices
  refine passChoiceWith choices ?_
  intro r _ parameters
  refine passChoice parameters ?_
  intro hpos inventories
  refine passChoice inventories ?_
  intro «D» bounded
  refine passFact bounded ?_
  intro _ codeChoices
  refine passChoice codeChoices ?_
  intro C codeFacts
  refine passFacts codeFacts ?_
  intro _ _ oldChoices
  refine passChoiceWith oldChoices ?_
  intro old _ bankChoices
  refine passChoice bankChoices ?_
  intro bank bankFacts
  refine passFacts bankFacts ?_
  intro _ _ characters
  refine passChoice characters ?_
  intro w jetChoices
  refine passChoice jetChoices ?_
  intro t data
  refine passFacts data ?_
  intro _ _ regions
  intro region hreg
  exact prescribed_radii_smooth_of_terminal_fiber («D» := «D») (f := f) (seed := seed) (r := r)
    (f₀ := fun _ _ => 0) h100 ord (fun _ => contMDiff_const) hf hiF (regions region hreg)

/-- Construct the horizontal immersion on the compact source and use its
actual differential throughout the original coefficient election. The same
seed and normal ball serve every positive-volume receiver region. -/
theorem exists_native_prescribed_radii_smooth_of_compact_manifold
    (hn : nativeBasicRankThreshold≤n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    ∃ f : M → ReferenceAmbient n, ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f ∧
      (∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) ∧
      let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
      ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
      ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
        (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
        let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
        let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
        ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
          (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
        ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
        ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
        ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
        ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
          NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
          NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
          ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<MeasureTheory.volume region →
            PrescribedRadiiSmoothFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C := by
  have dim : 2<n := by
    have h : nativeCoefficientThreshold 35≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    dsimp only [nativeCoefficientThreshold] at h
    omega
  obtain ⟨f,hf,imm⟩ := CriticalEmbedding.Reference.horizontalStart_of_compact_manifold (M := M) dim
  exact ⟨f,hf,imm,exists_native_prescribed_radii_smooth hn f hf imm g U hU Nmin lo hi hl ord⟩

end FiberElection

#print axioms changeColumns
#print axioms changeColumns_operator
#print axioms changeColumns_linear
#print axioms changeColumns_entry
#print axioms normal_column_norm
#print axioms normal_column_rank
#print axioms normal_columns_read_back
#print axioms ambient_columns_read_back
#print axioms relative_via_coordinates
#print axioms PrescribedRadiiSmoothAt
#print axioms PrescribedRadiiSmoothFiber
#print axioms materialGoodCoordinates
#print axioms materialGoodCoordinates_zero
#print axioms material_genuine_spheres_of_comparison
#print axioms elect_smooth_from_original_comparison
#print axioms choose_prescribed_radii_smooth_endpoint_of_original_comparison
#print axioms choose_prescribed_radii_smooth_endpoint
#print axioms choose_seed_and_prescribed_radii_smooth_endpoint
#print axioms prescribed_radii_smooth_of_terminal_fiber
#print axioms choose_prescribed_radii_smooth_from_mainline_fiber
#print axioms exists_native_prescribed_radii_smooth
#print axioms exists_native_prescribed_radii_smooth_of_compact_manifold
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

