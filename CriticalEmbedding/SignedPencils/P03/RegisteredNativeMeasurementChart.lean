import CriticalEmbedding.SignedPencils.P03.NativeRegisteredEnergyCharts

/-! # Registered energy charts with the original native held frame

The time-independent frame is chosen from the reference chart. Its
zero-scale equation is then exact. At positive installation scales the
complete measured-table identity determines where that same frame remains
the true held frame. No invariance of arbitrary raw held data is used.
-/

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

/-- Original measurement fields on a compact chart, before inserting a
held frame. The true material primal basis is fixed in these local
Euclidean coordinates. -/
structure RegisteredNativeMeasurementChart (Reg Lab Donor Copy S F V Mark : Type*)
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]
    (n q m s v d p b e : ℕ) (primal : Basis (Fin n) ℝ (Eu n))
    (held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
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
  βref : Mark → «ι» → (StrongDual ℝ (Eu n))
  maskref : Mark → «ι» → ℝ
  fee : ∀ a∈K, e+b≤(Finset.univ.filter fun i => maskref a i≠0).card+1
  erase : ∀ a∈K, ∀ L : Finset «ι», L.card=e → (∀ i∈L, maskref a i≠0) →
    span ℝ (heldCubicSquare (measuredHeldForms (terminalCovectorBasis primal) (held a)) (span ℝ (range (βref a)))
      (measuredTerminalLabel (βref a)) (maskref a) '' (L : Set «ι»))=⊤
  mark_dim : finrank ℝ Mark≤n+1+n/20
  seed_onto : ∀ a∈K, Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
    (V := fun _ : Y => PencilStressCoordinates n) slow held
    (fun z i => (maskref z i • measuredSquareRow (terminalCovectorBasis primal) (βref z i)).toLinearMap)
    (fun y i => ((A i y).codRestrict (normalSpace (I := IM) f (π y)) (hnA y i)).toLinearMap) angle riesz a)
  O : Set (ℝ × (Raw × Mark))
  O_open : IsOpen O
  O_base : ∀ a∈K, ((0 : ℝ),(0 : Raw),a)∈O
  data : ℝ × (Raw × Mark) → RegisteredMaterialGroupData Reg Lab Donor Copy F V n q m s v d p
  vel : ℝ × (Raw × Mark) → «ι» → V
  vel_smooth : ContDiffOn ℝ ∞ vel O
  β : ℝ → Mark × («ι» → V) → «ι» → (StrongDual ℝ (Eu n))
  mask : ℝ → Mark × («ι» → V) → «ι» → ℝ
  U : Set (Mark × («ι» → V))
  U_open : IsOpen U
  image_mem : ∀ w∈O, (w.2.2,vel w)∈U
  β_smooth : ∀ t i, ContDiffOn ℝ ∞ (fun z => β t z i) U
  mask_smooth : ∀ t i, ContDiffOn ℝ ∞ (fun z => mask t z i) U
  columns_smooth : ∀ h : Fin ((n+1).choose 2), ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O
  reference_columns : let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    let G := fun z : Raw × Mark => fun i k => coord z.2
      ⟨Ω (originalSprayRawDecode «ι» N z.1) (slow z.2) i (r z.2 i k),hΩ _ _ _ _⟩
    ∀ z : Raw × Mark, (0,z)∈O →
      vel (0,z)=(fun i => G z i 1) ∧
      β 0 (z.2,fun i => G z i 1)=βref z.2 ∧ mask 0 (z.2,fun i => G z i 1)=maskref z.2 ∧
      ∀ h, registeredPrimitiveResidual (data (0,z)) h=∑ i, originalMaskedSquareEntry (terminalCovectorBasis primal)
        (β 0 (z.2,fun i => G z i 1)) (mask 0 (z.2,fun i => G z i 1)) i h • G z i 0
variable {f : M → Eu N} {π : Y → M} {R χ : «ι» → Y → ℝ} {A : «ι» → Y → Col N}
    {hnA : ∀ y i x, A i y x∈normalSpace (I := IM) f (π y)}
    {hΩ : ∀ q y i x, referenceNormalSprayGlobalFamily (I := IM) f π R χ A q y i x∈normalSpace (I := IM) f (π y)}
    {b e : ℕ}

variable {Mark : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]
  {primal : Basis (Fin n) ℝ (Eu n)} {held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}

local notation "Source" => RegisteredNativeMeasurementChart Reg Lab Donor Copy S F V Mark n q m s v d p b e
  primal held f π R χ A hnA hΩ
local notation "Chart" => RegisteredEnergyMarkChart Reg Lab Donor Copy S F V Z Mark n q m s v d p b e f π R χ A hnA hΩ

/-- Insert the actual smooth frame on a neighborhood of the compact core.
The open parameter sets are restricted to that genuine chart. -/
def RegisteredNativeMeasurementChart.energyChart (P : Source) (W : Set Mark) (hW : IsOpen W) (hKW : P.K⊆W)
    (Jref : Mark → Z →L[ℝ] PencilStressCoordinates n) (hJ : ContDiffOn ℝ ∞ Jref W)
    (hker : ∀ a∈P.K, (Jref a).range=(held a).ker ∧ Function.Injective (Jref a)) : Chart where
  K := P.K
  compact := P.compact
  slow := P.slow
  r := P.r
  angle := P.angle
  riesz := P.riesz
  value := P.value
  slow_cont := P.slow_cont
  reading_cont := P.reading_cont
  independent := P.independent
  plateau := P.plateau
  rank := P.rank
  tensor := P.tensor
  coord := P.coord
  basis := fun _ => terminalCovectorBasis primal
  held := held
  Jref := Jref
  ref_range := fun a ha => (hker a ha).1
  ref_inj := fun a ha => (hker a ha).2
  βref := P.βref
  maskref := P.maskref
  fee := P.fee
  erase := P.erase
  mark_dim := P.mark_dim
  seed_onto := P.seed_onto
  O := P.O ∩ (fun w : ℝ × (Raw × Mark) => w.2.2) ⁻¹' W
  O_open := P.O_open.inter (hW.preimage (continuous_snd.comp continuous_snd))
  O_base := fun a ha => ⟨P.O_base a ha,hKW ha⟩
  data := P.data
  vel := P.vel
  vel_smooth := P.vel_smooth.mono inter_subset_left
  frame := fun z => Jref z.2.1
  read := fun _ _ => (terminalCovectorBasis primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  β := P.β
  mask := P.mask
  U := P.U ∩ (Prod.fst : Mark × («ι» → V) → Mark) ⁻¹' W
  U_open := P.U_open.inter (hW.preimage continuous_fst)
  image_mem := fun w hw => ⟨P.image_mem w hw.1,hw.2⟩
  frame_smooth := hJ.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ hz => hz.2.2)
  read_smooth := fun _ => contDiffOn_const
  β_smooth := fun t i => (P.β_smooth t i).mono inter_subset_left
  mask_smooth := fun t i => (P.mask_smooth t i).mono inter_subset_left
  columns_smooth := fun i => (P.columns_smooth i).mono inter_subset_left
  reference_columns := by
    intro Ω G z hz
    obtain ⟨hv,hβ,hm,hcol⟩ := P.reference_columns z hz.1
    exact ⟨hv,rfl,hβ,hm,hcol⟩

/-- The pointwise output on the actual registered material data and the
specified physical held table. The original mathematical rank and label
claims inside the group conclusion remain attached to that same data. -/
def RegisteredNativeMeasurementChart.groupsWithHeld (P : Source) (J l : ℕ) (t : ℝ) (u : Raw)
    (a : Mark) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) : Prop :=
  let w := (t,u,a)
  let z := (a,P.vel w)
  (P.data w).primal=primal → (P.data w).held=B →
    RegisteredMaterialGroupConclusion (P.data w) P.tensor (P.β t z) (P.mask t z) J b e l

/-- Whenever the physical carried primitive table is identified with the
original native held map, there are no additional range or injectivity
conditions on the elected groups. -/
theorem RegisteredNativeMeasurementChart.energyChart_groups
    (P : Source) (W : Set Mark) (hW : IsOpen W) (hKW : P.K⊆W)
    (Jref : Mark → Z →L[ℝ] PencilStressCoordinates n) (hJ : ContDiffOn ℝ ∞ Jref W)
    (hker : ∀ a∈P.K, (Jref a).range=(held a).ker ∧ Function.Injective (Jref a))
    (J l : ℕ) (t : ℝ) (u : Raw) (a : Mark) (ha : a∈P.K) :
    let w := (t,u,a)
    let z := (a,P.vel w)
    (P.energyChart W hW hKW Jref hJ hker).groupsAt J l t u a →
    (P.data w).primal=primal → (P.data w).held=held a →
    RegisteredMaterialGroupConclusion (P.data w) P.tensor (P.β t z) (P.mask t z) J b e l := by
  intro w z hg hp ht
  apply hg
  · change (terminalCovectorBasis primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap =
      (terminalCovectorBasis (P.data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap
    rw [hp]
  · exact (hker a ha).1.trans (congrArg LinearMap.ker ht).symm
  · exact (hker a ha).2

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.RegisteredNativeMeasurementChart.energyChart
#print axioms CriticalEmbedding.SignedPencils.P03.RegisteredNativeMeasurementChart.energyChart_groups
