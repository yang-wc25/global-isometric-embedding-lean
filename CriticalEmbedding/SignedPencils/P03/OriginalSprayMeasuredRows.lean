import CriticalEmbedding.SignedPencils.P03.OriginalSprayRegisteredScale
import CriticalEmbedding.SignedPencils.P03.PhysicalRegisterSpan

/-! # The original normal-spray rows on the complete measured frame

The square of a labelled covector acts on its actual held coefficient
frame. Full span of the measured square readings forces this family to
detect that frame. Its primitive coefficients are the original unordered
stress entries, also for the integer characters of the terminal register.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory Manifold SignedPencilScratch GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff MeasureTheory InnerProductSpace
open scoped BigOperators Classical

section Rows

variable {n : ℕ} {X Z I : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The row occupying the first slot of each original double reading. -/
def originalMaskedSquareRow (b : Basis (Fin n) ℝ X) (J : Z →L[ℝ] PencilStressCoordinates n)
    (β : I → X) (mask : I → ℝ) (i : I) : Z →L[ℝ] ℝ :=
  mask i • ((measuredSquareRow b (β i)).comp J)

/-- Reading the same square on an unordered material coordinate. -/
def originalMaskedSquareEntry (b : Basis (Fin n) ℝ X) (β : I → X) (mask : I → ℝ)
    (i : I) (h : Fin ((n+1).choose 2)) : ℝ :=
  mask i * measuredSquareRow b (β i) (Pi.single h 1)

theorem originalMaskedSquareRow_eq_sum (b : Basis (Fin n) ℝ X) (J : Z →L[ℝ] PencilStressCoordinates n)
    (β : I → X) (mask : I → ℝ) (i : I) (x : Z) :
    originalMaskedSquareRow b J β mask i x = ∑ h, J x h * originalMaskedSquareEntry b β mask i h := by
  let L := mask i • measuredSquareRow b (β i)
  have he : ∑ h : Fin ((n+1).choose 2), (J x h) • Pi.single h (1 : ℝ)=J x := by
    funext h
    simp [Finset.sum_apply,Pi.single_apply]
  change L (J x)=_
  calc
    L (J x) = L (∑ h, (J x h) • Pi.single h (1 : ℝ)) := congrArg L he.symm
    _ = ∑ h, J x h * originalMaskedSquareEntry b β mask i h := by
      simp only [map_sum,map_smul,smul_eq_mul,originalMaskedSquareEntry,L,ContinuousLinearMap.smul_apply]

/-- The first-column reading on each actual character is its prescribed
masked integer-character row on that primitive coordinate. -/
theorem originalMaskedSquareEntry_integer_character {K : Type*} [Fintype K] {p : ℕ}
    (b : Basis (Fin n) ℝ X) (A : Matrix I (Fin p) ℤ) (reg : Fin p → K)
    (jets : K → ℝ × (Fin n → ℝ)) (mask : I → ℝ) (i : I) (h : Fin ((n+1).choose 2)) :
    originalMaskedSquareEntry b (fun j => (characterMaterialVector (characterMaterialMap b reg jets) A j : X))
      mask i h = mask i * optionalCharacterRows A reg jets i h := by
  rw [originalMaskedSquareEntry,measuredSquareRow_integer_character]
  simp [dotProduct,Pi.single_apply]

/-- Detection is a consequence of the same held dual span used for cubic
erasure, including when some masks vanish. -/
theorem originalMaskedSquareRow_detects (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (J : Z →L[ℝ] PencilStressCoordinates n) (hi : Function.Injective J) (hJ : J.range≤B.ker)
    (β : I → X) (mask : I → ℝ) (L : Finset I)
    (hspan : span ℝ (heldCubicSquare (measuredHeldForms b B) (span ℝ (range β)) (measuredTerminalLabel β)
      mask '' (L : Set I))=⊤) :
    ∀ x : Z, (∀ i, originalMaskedSquareRow b J β mask i x=0) → x=0 := by
  let W := measuredHeldForms b B
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  intro x hx
  let q : B.ker := ⟨J x,hJ ⟨x,rfl⟩⟩
  let w : W := measuredHeldEquiv b B q
  let rows := heldCubicSquare W (span ℝ (range β)) (measuredTerminalLabel β) mask '' (L : Set I)
  have hmem : w∈(span ℝ rows).dualCoannihilator := by
    change w∈((span ℝ rows).dualCoannihilator : Set W)
    rw [Submodule.coe_dualCoannihilator_span]
    rintro _ ⟨i,hi,rfl⟩
    exact hx i
  have htop : span ℝ rows=⊤ := hspan
  rw [htop,Submodule.dualCoannihilator_top] at hmem
  have hw : w=0 := hmem
  have hq : q=0 := (measuredHeldEquiv b B).injective (hw.trans (map_zero (measuredHeldEquiv b B)).symm)
  exact hi ((congrArg Subtype.val hq).trans J.map_zero.symm)

/-- The original label count supplies an eligible surviving subfamily.
The physical square coefficients therefore simultaneously satisfy both
the detection and the frame-row identities of the normal-spray election. -/
theorem original_spray_row_data_of_measured_erasure {b₀ e : ℕ} (hb : 1≤b₀)
    (b : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (J : Z →L[ℝ] PencilStressCoordinates n) (hi : Function.Injective J) (hJ : J.range=B.ker)
    (β : I → X) (mask : I → ℝ)
    (hbudget : e+b₀≤(Finset.univ.filter fun i => mask i≠0).card+1)
    (herase : ∀ L : Finset I, L.card=e → (∀ i∈L, mask i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms b B) (span ℝ (range β))
        (measuredTerminalLabel β) mask '' (L : Set I))=⊤) :
    (∀ x : Z, (∀ i, originalMaskedSquareRow b J β mask i x=0) → x=0) ∧
    ∀ i x, originalMaskedSquareRow b J β mask i x=∑ h, J x h*originalMaskedSquareEntry b β mask i h := by
  have he : e≤(Finset.univ.filter fun i => mask i≠0).card := by omega
  obtain ⟨L,hL,hcard⟩ := Finset.exists_subset_card_eq he
  have hm : ∀ i∈L, mask i≠0 := fun i hi => (Finset.mem_filter.mp (hL hi)).2
  exact ⟨originalMaskedSquareRow_detects b B J hi hJ.le β mask L (herase L hcard hm),
    originalMaskedSquareRow_eq_sum b J β mask⟩

end Rows

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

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

/-- At zero scale the primitive rows, including their masks, use the same
terminal covectors in both slots of the quadratic evaluation. The held
erasure consequently supplies detection on the complete reference frame.
The actual frame and labels may move at positive scales. -/
theorem original_measured_spray_elects_registered_groups {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x)) (hπ : ContMDiff IY IM ∞ π)
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hnA : ∀ y i u, A i y u∈normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
      (hnA (slow z) i)).toLinearMap.range))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (B : Z →L[ℝ] V) (hB : Function.Surjective B)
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
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    ∃ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f (π y), ∃ ρ>0,
      let G := fun z : Raw × Mark => fun i k => (coord z.2)
        ⟨Ω (originalSprayRawDecode «ι» N z.1) (slow z.2) i (r z.2 i k),hΩ _ _ _ _⟩
      ∀ r₀ : ℝ, 0<r₀ → r₀≤ρ →
      ∀ (O : Set (ℝ × (Raw × Mark))), IsOpen O →
        (∀ u∈Metric.closedBall (0 : Raw) r₀, ∀ a∈K, ((0 : ℝ),(u,a))∈O) →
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
        (∀ u∈Metric.closedBall (0 : Raw) r₀, ∀ a∈K, (supportedKernelRightBlock
          (supportedRankKernelChartOperator B hB (∑ i, (originalMaskedSquareRow (basis a) (Jref a) (βref a) (maskref a) i).smulRight (G (u,a) i 0)))).IsInvertible) →
      ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
        let good := fun u : Raw => ∀ a∈K,
          let w := (t,u,a)
          let z := (a,vel w)
          read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
          (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
          RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
        (∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) r₀ → good u) ∧
        ∀ r'>0, ∀ prior : («ι» → Col N) → Prop, (∀ᵐ u : Raw, prior (originalSprayRawDecode «ι» N u)) →
          ∃ u ∈ Metric.ball (0 : Raw) (min r' r₀), prior (originalSprayRawDecode «ι» N u) ∧ good u := by
  classical
  let row := fun a : Mark => originalMaskedSquareRow (basis a) (Jref a) (βref a) (maskref a)
  let entry := fun a : Mark => originalMaskedSquareEntry (basis a) (βref a) (maskref a)
  have hd (a : Mark) (ha : a∈K) : ∀ x, (∀ i, row a i x=0) → x=0 :=
    (original_spray_row_data_of_measured_erasure hb (basis a) (held a) (Jref a) (hinjref a ha)
      (href a ha) (βref a) (maskref a) (hfee a ha) (herase a ha)).1
  intro Ω
  obtain ⟨hΩ,ρ,hρ,hall⟩ := original_spray_elects_registered_groups (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (F := F) (q := q) (m := m) (s := s) (v := v) (d := d) (p := p) (b := b) (e := e) (I := «ι») c hc hn hJ K hK f π R χ A
    hf hinj hπ hR hRs hχ hA hnA henergy slow r hslow hr hlin hplateau hrank j B hB coord row hd hZ hV hdm hl
  refine ⟨hΩ,ρ,hρ,?_⟩
  intro G r₀ hr₀ hs O hO hcore data vel hvel frame read β mask U hU himage hframe hread hβ hmask hcol hzero hpiv
  apply hall r₀ hr₀ hs O hO hcore data vel hvel frame read β mask U hU himage hframe hread hβ hmask hcol
    (fun z => entry z.2) _ hpiv
  intro z hz
  obtain ⟨hv,hj,hβ₀,hmask₀,hc₀⟩ := hzero z hz
  refine ⟨hv,?_,?_⟩
  · simpa only [hβ₀,hmask₀,entry] using hc₀
  · intro i x
    rw [hj]
    exact originalMaskedSquareRow_eq_sum (basis z.2) (Jref z.2) (βref z.2) (maskref z.2) i x

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.original_spray_row_data_of_measured_erasure
#print axioms CriticalEmbedding.SignedPencils.P03.originalMaskedSquareEntry_integer_character

#print axioms CriticalEmbedding.SignedPencils.P03.original_measured_spray_elects_registered_groups
