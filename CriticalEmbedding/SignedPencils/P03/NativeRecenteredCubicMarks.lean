import CriticalEmbedding.SignedPencils.P03.RecenteredElectedSpray
import CriticalEmbedding.SignedPencils.P03.CarriedExactRegisteredGroups
import CriticalEmbedding.SignedPencils.P04.RegisteredLeadingSlice

/-! # Recentered physical cubic marks in the elected weak coordinates -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

local notation "Eu" a:arg => EuclideanSpace ℝ (Fin a)
local notation "Col" N:arg => (Eu 4 →L[ℝ] Eu N)

section Atlas

variable {n N : ℕ} {pos : 0<n} {M E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    {lo hi : ℝ} {Nmin : Fin 2 → ℕ}

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hp : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hp)) :=
  Fintype.ofFinite _

local notation "Slow" => (M × ℝ)
local notation "ISlow" => I.prod 𝓘(ℝ)
local notation "Raw" => (OldLine n → Col N)
local notation "Chart" => RealChartSpace (finrank ℝ Raw)

private abbrev nativeRecenteredAtCore (f : M → Eu N)
    (A' : OldLine n → Slow → Col N) (Ψ : Raw → Slow → OldLine n → Col N)
    (hn' : ∀ y j v, A' j y v ∈ normalSpace (I:=I) f y.1)
    (hΨ : ∀ q y j v, Ψ q y j v ∈ normalSpace (I:=I) f y.1)
    (b : Raw) (y : Slow) (axes : OldLine n → Fin 2 → Eu 4) : Prop :=
  (∀ j, 3≤finrank ℝ (((A' j y).codRestrict (normalSpace (I:=I) f y.1) (hn' y j)).toLinearMap.range)) ∧
  (∀ j, 3≤finrank ℝ (((Ψ b y j).codRestrict (normalSpace (I:=I) f y.1) (hΨ b y j)).toLinearMap.range)) ∧
  let readings := fun (b : Raw) (j : OldLine n) (k : Fin 2) => (⟨Ψ b y j (axes j k),
    hΨ b y j (axes j k)⟩ :
    normalSpace (I:=I) f y.1)
  HasFDerivAt readings (fderiv ℝ readings b) b ∧ Function.Surjective (fderiv ℝ readings b)

private abbrev nativeRecenteredResult
    («D» : NativeInventory I M n pos) (z : NativeInteger n pos Nmin) (T : NativeCompactMarkAtlas «D».atlas n lo hi)
    (f : M → Eu N) (R χ : OldLine n → Slow → ℝ) (A' : OldLine n → Slow → Col N) : Prop :=
  let Ψ : Raw → Slow → OldLine n → Col N := referenceNormalSprayGlobalFamily (I:=I) f Prod.fst R χ A'
  ∃ hn' : ∀ y j v, A' j y v∈normalSpace (I:=I) f y.1,
  ∃ hΨ : ∀ q y j v, Ψ q y j v∈normalSpace (I:=I) f y.1,
    (∀ j, ContMDiff ISlow 𝓘(ℝ,Col N) ∞ (A' j)) ∧
    (∀ y j, Ψ 0 y j=A' j y) ∧
    (∀ b y j, (∑ k : Fin 4, ‖Ψ b y j (EuclideanSpace.single k 1)‖^2)=R j y^2) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ b∈Metric.ball (0:Raw) δ, ∀ (i : T.ids) (a : HeldChartMark E (n/20)), a∈T.K i →
      let y := nativeOpenSlowPoint (I:=I) (n:=n) (T.center i:M) a
      nativeRecenteredAtCore (I:=I) (n:=n) f A' Ψ hn' hΨ b y (nativeFiniteAccelerationRows z a)

set_option Elab.async false in
set_option maxRecDepth 8192 in
/-- The compact parameter space here is the disjoint union of the
original finite atlas cores. Both rows use their actual integer phases. -/
theorem native_elected_recentered_cubic_field
    («D» : NativeInventory I M n pos) (z : NativeInteger n pos Nmin) (T : NativeCompactMarkAtlas «D».atlas n lo hi)
    (f : M → Eu N) (R χ : OldLine n → Slow → ℝ) (A : OldLine n → Slow → Col N)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ j y, 0<R j y) (hRs : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ISlow 𝓘(ℝ) ∞ (χ j)) (hA : ∀ j, ContMDiff ISlow 𝓘(ℝ,Col N) ∞ (A j))
    (hn : ∀ y j v, A j y v∈normalSpace (I:=I) f y.1)
    (henergy : ∀ y j, (∑ k : Fin 4, ‖A j y (EuclideanSpace.single k 1)‖^2)=R j y^2)
    (hcut : ∀ (i : T.ids) (a : HeldChartMark E (n/20)), a∈T.K i → ∀ j, χ j (nativeFiniteSlowPoint «D» T i a)=1)
    (hrank : ∀ (i : T.ids) (a : HeldChartMark E (n/20)), a∈T.K i → ∀ j, let y := nativeFiniteSlowPoint «D» T i a
      3≤finrank ℝ (((A j y).codRestrict (normalSpace (I:=I) f y.1) (hn y j)).toLinearMap.range))
    (elected : Set Chart) (ρ : ℝ) (hρ : 0<ρ) (he : ∀ᵐ q : Chart, q∈Metric.closedBall (0 : Chart) ρ → q∈elected) :
    ∃ θ : Chart, θ ∈ elected ∧ θ ∈ Metric.ball (0 : Chart) ρ ∧
      nativeRecenteredResult «D» z T f R χ (fun j y =>
        referenceNormalSprayGlobalFamily (I:=I) f Prod.fst R χ A
          (originalSprayRawDecode (OldLine n) N θ) y j) := by
  letI : ∀ i : T.ids, CompactSpace (T.K i) := fun i => isCompact_iff_compactSpace.mp (T.compactK i)
  let Z := Σ i : T.ids, T.K i
  let slow : Z → Slow := fun v => nativeFiniteSlowPoint «D» T v.1 v.2.val
  let axis := fun (v : Z) => nativeFiniteAccelerationRows z v.2.val
  have hs : Continuous slow := continuous_sigma (fun i => (nativeFiniteSlowPoint_continuousOn «D» T i).restrict)
  have hv (j k) : Continuous (fun v : Z => axis v j k) :=
    continuous_sigma (fun _ => (nativeFiniteAccelerationRows_smooth z j k).continuous.comp continuous_subtype_val)
  have chosen :=
    exists_elected_recentered_normal_spray («IM» := I) (IY := ISlow) f Prod.fst R χ A hf hi contMDiff_fst
      hR hRs hχ hA hn henergy slow axis hs hv (fun v j => nativeFiniteAccelerationRows_independent z v.2.val j)
      (fun v => hcut v.1 v.2.val v.2.property) (fun v => hrank v.1 v.2.val v.2.property)
      elected ρ hρ he
  let θ := chosen.choose
  have res := chosen.choose_spec
  let hN := res.2.2.choose
  have first := res.2.2.choose_spec
  let hΨ := first.2.2.2.choose
  have second := first.2.2.2.choose_spec
  let δ := second.2.2.2.2.choose
  have uniform := second.2.2.2.2.choose_spec
  refine Exists.intro θ (And.intro res.1 (And.intro res.2.1 ?_))
  unfold nativeRecenteredResult
  intro Ψ
  refine ⟨hN,hΨ,first.1,second.2.1,second.2.2.2.1,δ,uniform.1,?_⟩
  intro b hb i a ha y
  dsimp only [y]
  rw [nativeOpenSlowPoint_on_core «D» T i a ha]
  let u : Z := ⟨i,⟨a,ha⟩⟩
  exact ⟨first.2.2.1 u,(uniform.2 b hb u).1,(uniform.2 b hb u).2⟩

end Atlas

section PhysicalPoint

variable {n N q m s v d p : ℕ} {pos : 0<n} {Nmin : Fin 2 → ℕ}
    {E H M Z S F Y Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "Slow" => (M × ℝ)
local notation "Raw" => (OldLine n → Col N)
local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Jet" => (Eu n →L[ℝ] S →L[ℝ] F)
local notation "Rows" => (Fin (verticalSlotCount n) → ℝ)
local notation "ΦSpace" f:arg => ((y : Slow) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=I) f y.1)

/-- Feed the arbitrary-four-column formula into the second physical
spray. At its center the matching first reading invokes the signed
pair from the initial election. The velocity term is its actual
acceleration-weighted second harmonic reading. -/
theorem native_recentered_registered_cubic_at
    (z : NativeInteger n pos Nmin) (ref : M → Eu N) (R χ : OldLine n → Slow → ℝ)
    (A' : OldLine n → Slow → Col N) (hn : ∀ y l u, A' l y u∈normalSpace (I:=I) ref y.1)
    (hΨ : ∀ b y l u, referenceNormalSprayGlobalFamily (I:=I) ref Prod.fst R χ A' b y l u∈normalSpace (I:=I) ref y.1)
    (zero : ∀ y l, referenceNormalSprayGlobalFamily (I:=I) ref Prod.fst R χ A' 0 y l=A' l y)
    (packet : ΦSpace ref → Z → Data) (x : Z) (slow : Z → Slow) (a : Z → HeldChartMark E (n/20))
    (reader : ∀ t, normalSpace (I:=I) ref (slow t).1 ≃L[ℝ] Y)
    (β : Z → OldLine n → StrongDual ℝ (Eu n)) (mask : Z → OldLine n → ℝ)
    (square : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (heldJet : Z → Jet)
    (b₀ : Basis (Fin n) ℝ (Eu n)) (split : F ≃ₗ[ℝ] (Rows × Y))
    (held : PencilStressCoordinates n →ₗ[ℝ] Rows)
    (hR : ∀ l, 0<R l (slow x)) (hχ : ∀ l, χ l (slow x)=1)
    (hrank : ∀ l, 3≤finrank ℝ (((A' l (slow x)).codRestrict (normalSpace (I:=I) ref (slow x).1)
      (hn (slow x) l)).toLinearMap.range)) :
    let Ψ := referenceNormalSprayGlobalFamily (I:=I) ref Prod.fst R χ A'
    let field := fun (b : Raw) (y : Slow) l => (Ψ b y l).codRestrict (normalSpace (I:=I) ref y.1) (hΨ b y l)
    let values := fun (Φ : ΦSpace ref) l => reader x (Φ (slow x) l (nativeFiniteAccelerationRows z (a x) l 0))
    let reference := fun y l => (A' l y).codRestrict (normalSpace (I:=I) ref y.1) (hn y l)
    (∀ Φ, let «D» := packet Φ x
      «D».primal=b₀ ∧ «D».split=split ∧ «D».held=held ∧
      (∀ h, registeredPrimitiveResidual «D» h=∑ l, originalMaskedSquareEntry (terminalCovectorBasis b₀) (β x) (mask x) l h • values Φ l) ∧
      (values Φ=values reference → RegisteredSignedGroupPair «D» square (β x) (mask x))) →
    let «D» := fun (w : Raw × Z) => packet (field w.1) w.2
    let jet := fun (w : Raw × Z) =>
      let t := w.2
      let incl := («D» (0,t)).split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ Rows Y)
      heldJet t + residualShapeDerivative square (β t) (mask t) incl
        (fun l => reader t (field w.1 (slow t) l (nativeFiniteAccelerationRows z (a t) l 1)))
    ∀ stress : ((«D» (0,x)).full square).ker, stress≠0 →
    ∃ plus minus : CoordinatedReferenceCubicMarkRows (Y:=Y) («IM» := I) n ref Prod.fst R χ A' square (fun w => («D» w).full square) jet x,
      plus.y=slow x ∧ minus.y=slow x ∧ HEq plus.reader (reader x) ∧ HEq minus.reader (reader x) ∧
      plus.stress=stress ∧ minus.stress=stress ∧ plus.sign=1 ∧ minus.sign= -1 ∧
      plus.β=β x ∧ minus.β=β x ∧ plus.mask=mask x ∧ minus.mask=mask x := by
  intro Ψ field values reference formula «D» jet stress hstress
  have h0 := formula (field 0)
  have match0 : values (field 0)=values reference := by
    funext l
    apply congrArg (reader x)
    apply Subtype.ext
    exact DFunLike.congr_fun (zero (slow x) l) _
  have group := h0.2.2.2.2 match0
  apply coordinated_cubic_pair_of_registered_primitive («IM» := I) «D» square jet x (heldJet x) ref Prod.fst R χ A' (slow x)
    (hn (slow x)) (reader x) hR hχ (fun _ => fourHarmonicAccelerationCoordinates) (nativeFiniteMarkedAngle z (a x))
    hrank (β x) (mask x) group stress hstress
  · apply Filter.Eventually.of_forall
    intro q
    have hq := formula (field q)
    refine ⟨hq.1.trans h0.1.symm,hq.2.1.trans h0.2.1.symm,hq.2.2.1.trans h0.2.2.1.symm,?_⟩
    intro h
    rw [show («D» (0,x)).primal=b₀ from h0.1]
    exact hq.2.2.2.1 h
  · exact Filter.Eventually.of_forall (fun _ => rfl)

end PhysicalPoint
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_elected_recentered_cubic_field
#print axioms CriticalEmbedding.SignedPencils.P03.native_recentered_registered_cubic_at
