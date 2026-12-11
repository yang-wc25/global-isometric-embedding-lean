import CriticalEmbedding.SignedPencils.P03.CompactOriginalSprayElection
import CriticalEmbedding.Stress.ReferenceNormalSprayRankNeighborhood

/-! # The original fixed-energy seed on the measured held kernel

The four-harmonic compression is evaluated before changing either the
stress frame or the normal coordinates. Its epimorphism condition becomes
the center-pivot condition for the compact registered election.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Stress
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff MeasureTheory InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

section Seed

variable {Y Mark I Z V X : Type*} {n k : ℕ} [Fintype I]
  {Stress Normal : Y → Type*} [∀ y, AddCommGroup (Stress y)] [∀ y, Module ℝ (Stress y)]
  [∀ y, NormedAddCommGroup (Normal y)] [∀ y, NormedSpace ℝ (Normal y)]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transport the actual Phase 1 compression through a frame covering the
complete held kernel and a linear normal coordinate equivalence. Both
implications use the same rows and the same four-harmonic readings. -/
theorem phaseOne_compression_onto_iff_coordinates
    (slow : Mark → Y) (held : (z : Mark) → Stress (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Mark) → I → Stress (slow z) →ₗ[ℝ] ℝ)
    (A : (y : Y) → I → Eu 4 →ₗ[ℝ] Normal y) (angle : Mark → I → Real.Angle) (r : I → Real.Angle → Eu 4)
    (a : Mark) (L : Z →ₗ[ℝ] Stress (slow a)) (hL : L.range=(held a).ker)
    (coord : Normal (slow a) ≃ₗ[ℝ] V) (rows : I → Z →L[ℝ] ℝ)
    (hrow : ∀ i x, rows i x=row a i (L x)) :
    Function.Surjective (CriticalEmbedding.Stress.Phase1.compression slow held row A angle r a) ↔
      Function.Surjective (∑ i, (rows i).smulRight (coord (A (slow a) i (r i (angle a i))))) := by
  let H := (held a).ker
  let j : Z → H := fun x => ⟨L x,hL.le ⟨x,rfl⟩⟩
  have hj : Function.Surjective j := by
    intro w
    have hw : w.val∈L.range := hL.ge w.property
    obtain ⟨x,hx⟩ := hw
    exact ⟨x,Subtype.ext hx⟩
  let C := CriticalEmbedding.Stress.Phase1.compression slow held row A angle r a
  have he (x : Z) : (∑ i, ⇑((rows i).smulRight (coord (A (slow a) i (r i (angle a i)))))) x = coord (C (j x)) := by
    simp only [C,CriticalEmbedding.Stress.Phase1.compression_apply,Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply,map_sum,map_smul,hrow,j]
  constructor
  · intro h v
    obtain ⟨w,hw⟩ := h (coord.symm v)
    obtain ⟨x,rfl⟩ := hj w
    exact ⟨x,(he x).trans ((congrArg coord hw).trans (coord.apply_symm_apply v))⟩
  · intro h v
    obtain ⟨x,hx⟩ := h (coord v)
    exact ⟨j x,coord.injective ((he x).symm.trans hx)⟩

/-- Masked measuring squares before restriction to the true held kernel.
No basis choice or independent epimorphism is needed on the normal side. -/
theorem phaseOne_masked_square_seed_iff
    (slow : Mark → Y) (held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin k → ℝ))
    (b : Mark → Basis (Fin n) ℝ X) (β : Mark → I → X) (mask : Mark → I → ℝ)
    (A : (y : Y) → I → Eu 4 →ₗ[ℝ] Normal y) (angle : Mark → I → Real.Angle) (r : I → Real.Angle → Eu 4)
    (a : Mark) (J : Z →L[ℝ] PencilStressCoordinates n) (hJ : J.range=(held a).ker)
    (coord : Normal (slow a) ≃ₗ[ℝ] V) :
    Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
      (V := fun _ : Y => PencilStressCoordinates n) slow held
      (fun z i => (mask z i • measuredSquareRow (b z) (β z i)).toLinearMap) A angle r a) ↔
      Function.Surjective (∑ i, (originalMaskedSquareRow (b a) J (β a) (mask a) i).smulRight
        (coord (A (slow a) i (r i (angle a i))))) :=
  phaseOne_compression_onto_iff_coordinates (Stress := fun _ : Y => PencilStressCoordinates n) slow held _ A angle r a J.toLinearMap hJ coord
    (originalMaskedSquareRow (b a) J (β a) (mask a)) (fun _ _ => rfl)

end Seed

variable {«ι» E H M EY HY Y Mark : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]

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

/-- The fixed-energy epimorphism of the moving stress bundle supplies the
center pivot for every compact mark. After fixing the positive scale, one
original rotation gives all registered groups, still at the prescribed
energies and with every original coefficient matrix of rank at least three. -/
theorem original_energy_seed_registered_groups_ae {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x)) (hπ : ContMDiff IY IM ∞ π)
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hnA : ∀ y i u, A i y u∈normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (angle : Mark → «ι» → Real.Angle) (riesz : «ι» → Real.Angle → Eu 4)
    (hvalue : ∀ a∈K, ∀ i, r a i 0=riesz i (angle a i))
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
      (hnA (slow z) i)).toLinearMap.range))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (coord : ∀ z, normalSpace (I := IM) f (π (slow z)) ≃L[ℝ] V)
    (basis : Mark → Basis (Fin n) ℝ Cov)
    (held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Jref : Mark → Z →L[ℝ] PencilStressCoordinates n) (href : ∀ a∈K, (Jref a).range=(held a).ker)
    (hinjref : ∀ a∈K, Function.Injective (Jref a))
    (βref : Mark → «ι» → Cov) (maskref : Mark → «ι» → ℝ) (hb : 1≤b)
    (hfee : ∀ a∈K, e+b≤(Finset.univ.filter fun i => maskref a i≠0).card+1)
    (herase : ∀ a∈K, ∀ L : Finset «ι», L.card=e → (∀ i∈L, maskref a i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms (basis a) (held a)) (span ℝ (range (βref a)))
        (measuredTerminalLabel (βref a)) (maskref a) '' (L : Set «ι»))=⊤)
    (hZ : finrank ℝ Z=n+(n-1)) (hV : finrank ℝ V=n-1) (hdm : finrank ℝ Mark≤n+1+n/20) (hl : l≤n/20) :
    let seed := fun y i => ((A i y).codRestrict (normalSpace (I := IM) f (π y)) (hnA y i)).toLinearMap
    (∀ a∈K, Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
      (V := fun _ : Y => PencilStressCoordinates n) slow held
      (fun z i => (maskref z i • measuredSquareRow (basis z) (βref z i)).toLinearMap) seed angle riesz a)) →
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    ∃ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f (π y),
      let G := fun z : Raw × Mark => fun i k => (coord z.2)
        ⟨Ω (originalSprayRawDecode «ι» N z.1) (slow z.2) i (r z.2 i k),hΩ _ _ _ _⟩
      ∀ (O : Set (ℝ × (Raw × Mark))), IsOpen O →
        (∀ a∈K, ((0 : ℝ),(0 : Raw),a)∈O) →
      ∀ (data : ℝ × (Raw × Mark) → Data) (vel : ℝ × (Raw × Mark) → «ι» → V), ContDiffOn ℝ ∞ vel O →
      ∀ (frame : ℝ × (Mark × («ι» → V)) → Z →L[ℝ] PencilStressCoordinates n)
        (read : ℝ → Mark × («ι» → V) → Cov →L[ℝ] (Fin n → ℝ))
        (β : ℝ → Mark × («ι» → V) → «ι» → Cov) (mask : ℝ → Mark × («ι» → V) → «ι» → ℝ)
        (U : Set (Mark × («ι» → V))), IsOpen U → (∀ w∈O, (w.2.2,vel w)∈U) →
        ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U) → (∀ t, ContDiffOn ℝ ∞ (read t) U) →
        (∀ t i, ContDiffOn ℝ ∞ (fun z => β t z i) U) → (∀ t i, ContDiffOn ℝ ∞ (fun z => mask t z i) U) →
        (∀ h : Idx, ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O) →
        (∀ z : Raw × Mark, (0,z)∈O →
          vel (0,z)=(fun i => G z i 1) ∧
          frame (0,z.2,fun i => G z i 1)=Jref z.2 ∧
          β 0 (z.2,fun i => G z i 1)=βref z.2 ∧ mask 0 (z.2,fun i => G z i 1)=maskref z.2 ∧
          ∀ h, registeredPrimitiveResidual (data (0,z)) h = ∑ i,
            originalMaskedSquareEntry (basis z.2) (β 0 (z.2,fun i => G z i 1))
              (mask 0 (z.2,fun i => G z i 1)) i h • G z i 0) →
      ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
        let good := fun u : Raw => ∀ a∈K,
          let w := (t,u,a)
          let z := (a,vel w)
          read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
          (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
          RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
        ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) δ → good u ∧
            (∀ a∈K, ∀ i, 3≤finrank ℝ (((Ω (originalSprayRawDecode «ι» N u) (slow a) i).codRestrict
              (normalSpace (I := IM) f (π (slow a))) (hΩ _ _ i)).toLinearMap.range)) ∧
            ∀ y i, (∑ k : Fin 4, ‖Ω (originalSprayRawDecode «ι» N u) y i (EuclideanSpace.single k 1)‖^2)=R i y^2 := by
  classical
  intro seed hseed Ω
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨hΩ,hsmooth,hzero,henergyΩ,ε,hε,hadm⟩ :=
    referenceNormalSprayGlobalFamily_exists_admissible_ball (I := IM) (IY := IY)
      f π R χ A hf hinj hπ hR hRs hχ hA hnA henergy (fun a : K => slow a) (fun a : K => r a)
      hslow.restrict (fun i k => (hr i k).restrict) (fun a => hlin a a.property)
      (fun a => hplateau a a.property) (fun a => hrank a a.property)
  obtain ⟨_,helect⟩ := compact_original_spray_registered_groups_ae
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (F := F)
    (q := q) (m := m) (s := s) (v := v) (d := d) (p := p)
    c hc hn hJ K hK f π R χ A hf hinj hπ hR hRs hχ hA hnA henergy slow r hslow hr hlin hplateau hrank
    j coord basis held Jref href hinjref βref maskref hb hfee herase hZ hV hdm hl
  refine ⟨hΩ,?_⟩
  intro G O hO hbase data vel hvel frame read β mask U hU himage hF hread hβ hmask hcol htable
  have hC₀ (a : Mark) (ha : a∈K) : Function.Surjective (∑ i,
      (originalMaskedSquareRow (basis a) (Jref a) (βref a) (maskref a) i).smulRight (G (0,a) i 0)) := by
    have hread₀ (i : «ι») : G (0,a) i 0=coord a (seed (slow a) i (riesz i (angle a i))) := by
      apply congrArg (coord a)
      apply Subtype.ext
      change Ω (originalSprayRawDecode «ι» N (0 : Raw)) (slow a) i (r a i 0) = A i (slow a) (riesz i (angle a i))
      rw [map_zero]; dsimp only [Ω]; rw [hzero,hvalue a ha i]
    have heq : (∑ i, ⇑((originalMaskedSquareRow (basis a) (Jref a) (βref a) (maskref a) i).smulRight (G (0,a) i 0))) =
        ∑ i, ⇑((originalMaskedSquareRow (basis a) (Jref a) (βref a) (maskref a) i).smulRight
          (coord a (seed (slow a) i (riesz i (angle a i))))) :=
      Finset.sum_congr rfl fun i _ => congrArg
        (fun w : V => ⇑((originalMaskedSquareRow (basis a) (Jref a) (βref a) (maskref a) i).smulRight w))
        (hread₀ i)
    rw [heq]
    exact (phaseOne_masked_square_seed_iff slow held basis βref maskref seed angle riesz a
      (Jref a) (href a ha) (coord a).toLinearEquiv).mp (hseed a ha)
  obtain ⟨δ,hδ,hjoint⟩ := helect O hO hbase data vel hvel frame read β mask U hU himage
    hF hread hβ hmask hcol htable hC₀
  let decode := originalSprayRawDecode «ι» N
  have hnb : decode ⁻¹' Metric.ball (0 : «ι» → Col N) ε ∈ 𝓝 (0 : Raw) :=
    decode.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using Metric.ball_mem_nhds (0 : «ι» → Col N) hε)
  obtain ⟨γ,hγ,hball⟩ := Metric.mem_nhds_iff.mp hnb
  let η := min δ (γ/2)
  have hη : 0<η := lt_min hδ (half_pos hγ)
  refine ⟨η,hη,?_⟩
  intro t ht htη good
  filter_upwards [hjoint t ht (htη.trans_le (min_le_left _ _))] with u hgood
  intro hu
  have huδ : u∈Metric.closedBall (0 : Raw) δ :=
    Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu).trans (min_le_left _ _))
  have huγ : u∈Metric.ball (0 : Raw) γ :=
    Metric.mem_ball.mpr (((Metric.mem_closedBall.mp hu).trans (min_le_right _ _)).trans_lt (half_lt_self hγ))
  refine ⟨hgood huδ,?_,henergyΩ (decode u)⟩
  intro a ha i
  exact (hadm (decode u) (hball huγ)).1 (slow a) ⟨(⟨a,ha⟩ : K),rfl⟩ i

/-- The fixed-energy epimorphism of the moving stress bundle supplies the
center pivot for every compact mark. After fixing the positive scale, one
original rotation gives all registered groups, still at the prescribed
energies and with every original coefficient matrix of rank at least three. -/
theorem original_energy_seed_elects_registered_groups {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x)) (hπ : ContMDiff IY IM ∞ π)
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hnA : ∀ y i u, A i y u∈normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (angle : Mark → «ι» → Real.Angle) (riesz : «ι» → Real.Angle → Eu 4)
    (hvalue : ∀ a∈K, ∀ i, r a i 0=riesz i (angle a i))
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
      (hnA (slow z) i)).toLinearMap.range))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (coord : ∀ z, normalSpace (I := IM) f (π (slow z)) ≃L[ℝ] V)
    (basis : Mark → Basis (Fin n) ℝ Cov)
    (held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Jref : Mark → Z →L[ℝ] PencilStressCoordinates n) (href : ∀ a∈K, (Jref a).range=(held a).ker)
    (hinjref : ∀ a∈K, Function.Injective (Jref a))
    (βref : Mark → «ι» → Cov) (maskref : Mark → «ι» → ℝ) (hb : 1≤b)
    (hfee : ∀ a∈K, e+b≤(Finset.univ.filter fun i => maskref a i≠0).card+1)
    (herase : ∀ a∈K, ∀ L : Finset «ι», L.card=e → (∀ i∈L, maskref a i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms (basis a) (held a)) (span ℝ (range (βref a)))
        (measuredTerminalLabel (βref a)) (maskref a) '' (L : Set «ι»))=⊤)
    (hZ : finrank ℝ Z=n+(n-1)) (hV : finrank ℝ V=n-1) (hdm : finrank ℝ Mark≤n+1+n/20) (hl : l≤n/20) :
    let seed := fun y i => ((A i y).codRestrict (normalSpace (I := IM) f (π y)) (hnA y i)).toLinearMap
    (∀ a∈K, Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
      (V := fun _ : Y => PencilStressCoordinates n) slow held
      (fun z i => (maskref z i • measuredSquareRow (basis z) (βref z i)).toLinearMap) seed angle riesz a)) →
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    ∃ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f (π y),
      let G := fun z : Raw × Mark => fun i k => (coord z.2)
        ⟨Ω (originalSprayRawDecode «ι» N z.1) (slow z.2) i (r z.2 i k),hΩ _ _ _ _⟩
      ∀ (O : Set (ℝ × (Raw × Mark))), IsOpen O →
        (∀ a∈K, ((0 : ℝ),(0 : Raw),a)∈O) →
      ∀ (data : ℝ × (Raw × Mark) → Data) (vel : ℝ × (Raw × Mark) → «ι» → V), ContDiffOn ℝ ∞ vel O →
      ∀ (frame : ℝ × (Mark × («ι» → V)) → Z →L[ℝ] PencilStressCoordinates n)
        (read : ℝ → Mark × («ι» → V) → Cov →L[ℝ] (Fin n → ℝ))
        (β : ℝ → Mark × («ι» → V) → «ι» → Cov) (mask : ℝ → Mark × («ι» → V) → «ι» → ℝ)
        (U : Set (Mark × («ι» → V))), IsOpen U → (∀ w∈O, (w.2.2,vel w)∈U) →
        ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U) → (∀ t, ContDiffOn ℝ ∞ (read t) U) →
        (∀ t i, ContDiffOn ℝ ∞ (fun z => β t z i) U) → (∀ t i, ContDiffOn ℝ ∞ (fun z => mask t z i) U) →
        (∀ h : Idx, ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O) →
        (∀ z : Raw × Mark, (0,z)∈O →
          vel (0,z)=(fun i => G z i 1) ∧
          frame (0,z.2,fun i => G z i 1)=Jref z.2 ∧
          β 0 (z.2,fun i => G z i 1)=βref z.2 ∧ mask 0 (z.2,fun i => G z i 1)=maskref z.2 ∧
          ∀ h, registeredPrimitiveResidual (data (0,z)) h = ∑ i,
            originalMaskedSquareEntry (basis z.2) (β 0 (z.2,fun i => G z i 1))
              (mask 0 (z.2,fun i => G z i 1)) i h • G z i 0) →
      ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
        let good := fun u : Raw => ∀ a∈K,
          let w := (t,u,a)
          let z := (a,vel w)
          read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
          (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
          RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
        ∀ r'>0, ∀ prior : («ι» → Col N) → Prop, (∀ᵐ u : Raw, prior (originalSprayRawDecode «ι» N u)) →
          ∃ u ∈ Metric.ball (0 : Raw) (min r' δ), prior (originalSprayRawDecode «ι» N u) ∧ good u ∧
            (∀ a∈K, ∀ i, 3≤finrank ℝ (((Ω (originalSprayRawDecode «ι» N u) (slow a) i).codRestrict
              (normalSpace (I := IM) f (π (slow a))) (hΩ _ _ i)).toLinearMap.range)) ∧
            ∀ y i, (∑ k : Fin 4, ‖Ω (originalSprayRawDecode «ι» N u) y i (EuclideanSpace.single k 1)‖^2)=R i y^2 := by
  intro seed hseed Ω
  obtain ⟨hΩ,he⟩ := original_energy_seed_registered_groups_ae
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (F := F)
    (q := q) (m := m) (s := s) (v := v) (d := d) (p := p)
    c hc hn hJ K hK f π R χ A hf hinj hπ hR hRs hχ hA hnA henergy slow r angle riesz hvalue
    hslow hr hlin hplateau hrank j coord basis held Jref href hinjref βref maskref hb hfee herase
    hZ hV hdm hl hseed
  refine ⟨hΩ,?_⟩
  intro G O hO hbase data vel hvel frame read β mask U hU himage hF hread hβ hmask hcol htable
  obtain ⟨δ,hδ,hh⟩ := he O hO hbase data vel hvel frame read β mask U hU himage hF hread hβ hmask hcol htable
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ good r' hr' prior hprior
  exact choose_registered_raw_from_full_measure (originalSprayRawDecode «ι» N) _ hδ (hh t ht htδ) r' hr' prior hprior

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.phaseOne_masked_square_seed_iff
#print axioms CriticalEmbedding.SignedPencils.P03.original_energy_seed_registered_groups_ae
#print axioms CriticalEmbedding.SignedPencils.P03.original_energy_seed_elects_registered_groups
