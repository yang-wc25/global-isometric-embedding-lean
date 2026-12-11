import CriticalEmbedding.SignedPencils.P03.OriginalEnergySeed

/-! # One original fixed-energy rotation across the material atlas

The reference stress bases, held frames, normal coordinates and actual
registered measurements belong to individual charts. The reference spray
and its raw rotation are global. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Stress
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff MeasureTheory InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

variable {«ι» E H M EY HY Y : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]

variable {n q m s v d p : ℕ} {S F V Reg Lab Donor Copy Z : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F V n q m s v d p
local notation "Idx" => Fin (Nat.choose (n+1) 2)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Raw" => RealChartSpace (finrank ℝ («ι» → Col N))

/-- All measurements in one compact material chart, before choosing the
scale or the raw parameter. -/
structure RegisteredEnergyMarkChart (Reg Lab Donor Copy S F V Z Mark : Type*)
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]
    (n q m s v d p b e : ℕ) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hnA : ∀ y i x, A i y x∈normalSpace (I := IM) f (π y))
    (hΩ : ∀ q y i x, referenceNormalSprayGlobalFamily (I := IM) f π R χ A q y i x∈
      normalSpace (I := IM) f (π y)) where
  K : Set Mark
  compact : IsCompact K
  slow : Mark → Y
  r : Mark → «ι» → Fin 2 → Eu 4
  angle : Mark → «ι» → Real.Angle
  riesz : «ι» → Real.Angle → Eu 4
  value : ∀ a∈K, ∀ i, r a i 0=riesz i (angle a i)
  slow_cont : ContinuousOn slow K
  reading_cont : ∀ i k, ContinuousOn (fun a => r a i k) K
  independent : ∀ a∈K, ∀ i, LinearIndependent ℝ (r a i)
  plateau : ∀ a∈K, ∀ i, χ i (slow a)=1
  rank : ∀ a∈K, ∀ i, 3≤finrank ℝ (((A i (slow a)).codRestrict (normalSpace (I := IM) f (π (slow a)))
    (hnA (slow a) i)).toLinearMap.range)
  tensor : S ≃ₗ[ℝ] SymmetricSquare (Eu n)
  coord : ∀ a, normalSpace (I := IM) f (π (slow a)) ≃L[ℝ] V
  basis : Mark → Basis (Fin n) ℝ (StrongDual ℝ (Eu n))
  held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)
  Jref : Mark → Z →L[ℝ] PencilStressCoordinates n
  ref_range : ∀ a∈K, (Jref a).range=(held a).ker
  ref_inj : ∀ a∈K, Function.Injective (Jref a)
  βref : Mark → «ι» → (StrongDual ℝ (Eu n))
  maskref : Mark → «ι» → ℝ
  fee : ∀ a∈K, e+b≤(Finset.univ.filter fun i => maskref a i≠0).card+1
  erase : ∀ a∈K, ∀ L : Finset «ι», L.card=e → (∀ i∈L, maskref a i≠0) →
    span ℝ (heldCubicSquare (measuredHeldForms (basis a) (held a)) (span ℝ (range (βref a)))
      (measuredTerminalLabel (βref a)) (maskref a) '' (L : Set «ι»))=⊤
  mark_dim : finrank ℝ Mark≤n+1+n/20
  seed_onto : ∀ a∈K, Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
    (V := fun _ : Y => PencilStressCoordinates n) slow held
    (fun z i => (maskref z i • measuredSquareRow (basis z) (βref z i)).toLinearMap)
    (fun y i => ((A i y).codRestrict (normalSpace (I := IM) f (π y)) (hnA y i)).toLinearMap) angle riesz a)
  O : Set (ℝ × (Raw × Mark))
  O_open : IsOpen O
  O_base : ∀ a∈K, ((0 : ℝ),(0 : Raw),a)∈O
  data : ℝ × (Raw × Mark) → RegisteredMaterialGroupData Reg Lab Donor Copy F V n q m s v d p
  vel : ℝ × (Raw × Mark) → «ι» → V
  vel_smooth : ContDiffOn ℝ ∞ vel O
  frame : ℝ × (Mark × («ι» → V)) → Z →L[ℝ] PencilStressCoordinates n
  read : ℝ → Mark × («ι» → V) → (StrongDual ℝ (Eu n)) →L[ℝ] (Fin n → ℝ)
  β : ℝ → Mark × («ι» → V) → «ι» → (StrongDual ℝ (Eu n))
  mask : ℝ → Mark × («ι» → V) → «ι» → ℝ
  U : Set (Mark × («ι» → V))
  U_open : IsOpen U
  image_mem : ∀ w∈O, (w.2.2,vel w)∈U
  frame_smooth : ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U)
  read_smooth : ∀ t, ContDiffOn ℝ ∞ (read t) U
  β_smooth : ∀ t i, ContDiffOn ℝ ∞ (fun z => β t z i) U
  mask_smooth : ∀ t i, ContDiffOn ℝ ∞ (fun z => mask t z i) U
  columns_smooth : ∀ h : Fin ((n+1).choose 2), ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O
  reference_columns : let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    let G := fun z : Raw × Mark => fun i k => coord z.2
      ⟨Ω (originalSprayRawDecode «ι» N z.1) (slow z.2) i (r z.2 i k),hΩ _ _ _ _⟩
    ∀ z : Raw × Mark, (0,z)∈O →
      vel (0,z)=(fun i => G z i 1) ∧ frame (0,z.2,fun i => G z i 1)=Jref z.2 ∧
      β 0 (z.2,fun i => G z i 1)=βref z.2 ∧ mask 0 (z.2,fun i => G z i 1)=maskref z.2 ∧
      ∀ h, registeredPrimitiveResidual (data (0,z)) h=∑ i, originalMaskedSquareEntry (basis z.2)
        (β 0 (z.2,fun i => G z i 1)) (mask 0 (z.2,fun i => G z i 1)) i h • G z i 0

variable {f : M → Eu N} {π : Y → M} {R χ : «ι» → Y → ℝ} {A : «ι» → Y → Col N}
    {hnA : ∀ y i x, A i y x∈normalSpace (I := IM) f (π y)}
    {hΩ : ∀ q y i x, referenceNormalSprayGlobalFamily (I := IM) f π R χ A q y i x∈normalSpace (I := IM) f (π y)}
    {b e : ℕ}

local notation "Chart" X:arg => RegisteredEnergyMarkChart Reg Lab Donor Copy S F V Z X n q m s v d p b e f π R χ A hnA hΩ

/-- Local identification with the actual installed table is tested at
the same scale, mark, second reading and raw coefficient. -/
def RegisteredEnergyMarkChart.groupsAt {Mark : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    [FiniteDimensional ℝ Mark] («D» : Chart Mark) (J l : ℕ) (t : ℝ) (u : Raw) (a : Mark) : Prop :=
  let w := (t,u,a)
  let z := (a,«D».vel w)
  «D».read t z=(terminalCovectorBasis («D».data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
  («D».frame (t,z)).range=(«D».data w).held.ker → Function.Injective («D».frame (t,z)) →
  RegisteredMaterialGroupConclusion («D».data w) «D».tensor («D».β t z) («D».mask t z) J b e l

/-- Every chart uses its own source space and its own measured frames.
Compact pivot selection and the raw almost-everywhere conclusion are
obtained separately from the same global fixed-energy seed and registered
columns, then intersected at the same rotation and same scale. -/
theorem original_energy_material_atlas_ae {I Material : Type*} [Fintype I]
    (X : I → Type*) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)] («D» : (i : I) → Chart (X i)) {J l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x))
    (hπ : ContMDiff IY IM ∞ π) (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (hb : 1≤b) (hZ : finrank ℝ Z=n+(n-1)) (hV : finrank ℝ V=n-1) (hl : l≤n/20)
    (mark : (i : I) → X i → Material) (K : Set Material)
    (hcover : ∀ a∈K, ∃ i x, x∈(«D» i).K ∧ mark i x=a) :
    ∃ δ > (0 : ℝ), ∀ t : ℝ, 0<t → t<δ →
      ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) δ →
        (∀ i x, x∈(«D» i).K → («D» i).groupsAt J l t u x) ∧
        ∀ a∈K, ∃ i x, x∈(«D» i).K ∧ mark i x=a ∧ («D» i).groupsAt J l t u x := by
  let good := fun i t u => ∀ x∈(«D» i).K, («D» i).groupsAt J l t u x
  have localAE (i : I) : ∃ r₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ, 0<t → t<δ →
      ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) r₀ → good i t u := by
    let B := «D» i
    obtain ⟨_,he⟩ := original_energy_seed_registered_groups_ae
      (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (F := F)
      (q := q) (m := m) (s := s) (v := v) (d := d) (p := p)
      c hc hn hJ B.K B.compact f π R χ A hf hinj hπ hR hRs hχ hA hnA henergy
      B.slow B.r B.angle B.riesz B.value B.slow_cont B.reading_cont B.independent B.plateau B.rank
      B.tensor B.coord B.basis B.held B.Jref B.ref_range B.ref_inj B.βref B.maskref hb B.fee B.erase
      hZ hV B.mark_dim hl B.seed_onto
    obtain ⟨δ,hδ,hall⟩ := he B.O B.O_open B.O_base B.data B.vel B.vel_smooth B.frame B.read B.β B.mask
      B.U B.U_open B.image_mem B.frame_smooth B.read_smooth B.β_smooth B.mask_smooth B.columns_smooth B.reference_columns
    refine ⟨δ,hδ,δ,hδ,?_⟩
    intro t ht htδ
    filter_upwards [hall t ht htδ] with u hu
    exact fun hb => (hu hb).1
  obtain ⟨δ,hδ,hall⟩ := finite_registered_raw_full_measure good localAE
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  filter_upwards [hall t ht htδ] with u hu
  intro hb
  refine ⟨hu hb,?_⟩
  intro a ha
  obtain ⟨i,x,hx,hmark⟩ := hcover a ha
  exact ⟨i,x,hx,hmark,hu hb i x hx⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.original_energy_material_atlas_ae
