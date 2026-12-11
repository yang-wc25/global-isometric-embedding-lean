import CriticalEmbedding.SignedPencils.P03.CompactReferencePivots
import CriticalEmbedding.SignedPencils.P03.CommonRegisteredRotation

/-! # One registered rotation across all original compact pivot charts

Each anchor is a real compression at the original base rotation. The
group election on its own compact chart yields a full-measure property
on a raw neighborhood. Finite intersection gives a single scale range
and one original rotation working throughout the entire compact mark set.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Stress CriticalEmbedding.NewBatch01 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff MeasureTheory InnerProductSpace BigOperators Classical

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

theorem measured_reference_columns (b : Basis (Fin n) ℝ Cov)
    (J₀ : Z →L[ℝ] PencilStressCoordinates n) (β₀ : «ι» → Cov) (mask₀ : «ι» → ℝ) (g : «ι» → V) :
    registeredColumnCompression J₀ (fun h => ∑ i, originalMaskedSquareEntry b β₀ mask₀ i h • g i)
      = ∑ i, (originalMaskedSquareRow b J₀ β₀ mask₀ i).smulRight (g i) := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  simp only [registeredColumnCompression,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Finset.smul_sum,smul_smul,
    originalMaskedSquareRow_eq_sum,Finset.sum_smul]
  exact Finset.sum_comm

private theorem compact_zero_raw_radius {Q A : Type*} [PseudoMetricSpace Q] [Zero Q] [TopologicalSpace A]
    (K : Set A) (hK : IsCompact K) (O : Set (Q × A)) (hO : IsOpen O) (hbase : ∀ a∈K, ((0 : Q),a)∈O) :
    ∃ r>0, ∀ u∈Metric.closedBall (0 : Q) r, ∀ a∈K, (u,a)∈O := by
  have hsub : ({0} : Set Q) ×ˢ K ⊆ O := by
    rintro ⟨u,a⟩ ⟨hu,ha⟩
    change u=0 at hu
    subst u
    exact hbase a ha
  obtain ⟨V,W,hV,_,h₀,hKW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₀ (mem_singleton (0 : Q))))
  refine ⟨ε/2,half_pos hε,?_⟩
  intro u hu a ha
  exact hVW ⟨hB (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (half_lt_self hε))),hKW ha⟩

/-- Finite compact pivot election on the entire original mark set. The
reference compression only has to be onto at the original base rotation.
Its continuity follows from the joint primitive measurements and their
true zero-scale identities. No single anchor is required to work over K. -/
theorem compact_original_spray_registered_groups_ae {J b e l : ℕ}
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
        (∀ a∈K, Function.Surjective (∑ i, (originalMaskedSquareRow (basis a) (Jref a)
          (βref a) (maskref a) i).smulRight (G (0,a) i 0))) →
      ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
        let good := fun u : Raw => ∀ a∈K,
          let w := (t,u,a)
          let z := (a,vel w)
          read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
          (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
          RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
        ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) δ → good u := by
  classical
  intro Ω
  obtain ⟨hΩ,_,_,_⟩ := original_spray_graph_closed_ball.{_, _, _, _, _, _, _, _, _, 0} (V := V) K hK f π R χ A
    hf hinj hπ hR hRs hχ hA hnA henergy slow r hslow hr hlin hplateau hrank
  refine ⟨hΩ,?_⟩
  intro G O hO hbase data vel hvel frame read β mask U hU himage hF hread hβ hmask hcol hzero honto
  let C₀ := fun z : Raw × Mark => ∑ i, (originalMaskedSquareRow (basis z.2) (Jref z.2)
    (βref z.2) (maskref z.2) i).smulRight (G z i 0)
  let Jw := fun w : ℝ × (Raw × Mark) => frame (w.1,w.2.2,vel w)
  let Cw := fun w : ℝ × (Raw × Mark) => registeredColumnCompression (Jw w) (registeredPrimitiveResidual (data w))
  have hJw : ContDiffOn ℝ ∞ Jw O := hF.comp
    (contDiff_fst.contDiffOn.prodMk ((contDiff_snd.comp contDiff_snd).contDiffOn.prodMk hvel))
    (fun w hw => ⟨mem_univ _,himage w hw⟩)
  have hCw : ContDiffOn ℝ ∞ Cw O := by
    apply ContDiffOn.sum
    intro i _
    have hrow : ContDiffOn ℝ ∞ (fun w => (ContinuousLinearMap.proj i :
        PencilStressCoordinates n →L[ℝ] ℝ).comp (Jw w)) O := contDiffOn_const.clm_comp hJw
    exact ((ContinuousLinearMap.smulRightL ℝ Z V).contDiff.comp_contDiffOn hrow).clm_apply (hcol i)
  let O₀ : Set (Raw × Mark) := (fun z => ((0 : ℝ),z)) ⁻¹' O
  have hO₀ : IsOpen O₀ := hO.preimage (continuous_const.prodMk continuous_id)
  have he (z : Raw × Mark) (hz : z∈O₀) : Cw (0,z)=C₀ z := by
    obtain ⟨hv,hj,hβ₀,hm₀,he₀⟩ := hzero z hz
    change registeredColumnCompression (frame (0,z.2,vel (0,z))) (registeredPrimitiveResidual (data (0,z))) = _
    rw [hv,hj,funext he₀,hβ₀,hm₀]
    exact measured_reference_columns (basis z.2) (Jref z.2) (βref z.2) (maskref z.2) _
  have hc₀ : ContinuousOn C₀ O₀ :=
    (hCw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => hz)).congr
      (fun z hz => (he z hz).symm)
  obtain ⟨γ,hγ,hdom⟩ := compact_zero_raw_radius K hK O₀ hO₀ hbase
  have honto' : ∀ a∈K, Function.Surjective (C₀ (0,a)) := by
    intro a ha
    have hfun : (C₀ (0,a) : Z → V) = ∑ i, ⇑((originalMaskedSquareRow (basis a) (Jref a)
        (βref a) (maskref a) i).smulRight (G (0,a) i 0)) := by
      funext x
      simp [C₀]
    rw [hfun]
    exact honto a ha
  obtain ⟨anchors,rad,ρ,hρ,hcover,hcompact,hpivot⟩ := compact_reference_pivot_cover C₀ (0 : Raw) K hK
    (fun a ha => (hc₀ (0,a) (hbase a ha)).continuousAt (hO₀.mem_nhds (hbase a ha))) honto'
  let part (i : ↥anchors) : Set Mark := K∩Metric.closedBall (i.val : Mark) (rad i.val)
  let good := fun i : ↥anchors => fun t : ℝ => fun u : Raw => ∀ a∈part i,
    let w := (t,u,a)
    let z := (a,vel w)
    read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
    (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
    RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
  have localElection (i : ↥anchors) : ∃ r₀>0, ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
      ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) r₀ → good i t u := by
    have hk : part i⊆K := inter_subset_left
    let B := C₀ (0,(i.val : Mark))
    have hB : Function.Surjective B := honto' i.val i.val.property
    obtain ⟨_,r₁,hr₁,hspray⟩ := original_measured_spray_elects_registered_groups
      (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (F := F)
      (q := q) (m := m) (s := s) (v := v) (d := d) (p := p)
      c hc hn hJ (part i) (hcompact i.val i.property) f π R χ A hf hinj hπ hR hRs hχ hA hnA henergy
      slow r (hslow.mono hk) (fun j k => (hr j k).mono hk) (fun a ha => hlin a (hk ha))
      (fun a ha => hplateau a (hk ha)) (fun a ha => hrank a (hk ha)) j B hB coord basis held Jref
      (fun a ha => href a (hk ha)) (fun a ha => hinjref a (hk ha)) βref maskref hb
      (fun a ha => hfee a (hk ha)) (fun a ha => herase a (hk ha)) hZ hV hdm hl
    let r₀ := min r₁ (min γ ρ)
    have hpos : 0<r₀ := lt_min hr₁ (lt_min hγ hρ)
    have hγ₀ : r₀≤γ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ₀ : r₀≤ρ := (min_le_right _ _).trans (min_le_right _ _)
    have hcore (u : Raw) (hu : u∈Metric.closedBall (0 : Raw) r₀) (a : Mark) (ha : a∈part i) : (0,u,a)∈O :=
      hdom u (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu).trans hγ₀)) a (hk ha)
    obtain ⟨δ,hδ,hlocal⟩ := hspray r₀ hpos (min_le_left _ _) O hO hcore data vel hvel frame read β mask U hU
      himage hF hread hβ hmask hcol hzero (fun u hu a ha =>
        hpivot i.val i.property u (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu).trans hρ₀)) a ha)
    exact ⟨r₀,hpos,δ,hδ,fun t ht htδ => (hlocal t ht htδ).1⟩
  obtain ⟨δ,hδ,hcommon⟩ := finite_registered_raw_full_measure good localElection
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ goodGlobal
  filter_upwards [hcommon t ht htδ] with u hgu
  intro hu a ha
  obtain ⟨i,hi,hai⟩ := hcover a ha
  exact hgu hu ⟨i,hi⟩ a hai

/-- Finite compact pivot election on the entire original mark set. The
reference compression only has to be onto at the original base rotation.
Its continuity follows from the joint primitive measurements and their
true zero-scale identities. No single anchor is required to work over K. -/
theorem compact_original_spray_elects_registered_groups {J b e l : ℕ}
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
        (∀ a∈K, Function.Surjective (∑ i, (originalMaskedSquareRow (basis a) (Jref a)
          (βref a) (maskref a) i).smulRight (G (0,a) i 0))) →
      ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
        let good := fun u : Raw => ∀ a∈K,
          let w := (t,u,a)
          let z := (a,vel w)
          read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
          (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
          RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
        ∀ r'>0, ∀ prior : («ι» → Col N) → Prop, (∀ᵐ u : Raw, prior (originalSprayRawDecode «ι» N u)) →
          ∃ u ∈ Metric.ball (0 : Raw) (min r' δ), prior (originalSprayRawDecode «ι» N u) ∧ good u := by
  intro Ω
  obtain ⟨hΩ,he⟩ := compact_original_spray_registered_groups_ae
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (F := F)
    (q := q) (m := m) (s := s) (v := v) (d := d) (p := p)
    c hc hn hJ K hK f π R χ A hf hinj hπ hR hRs hχ hA hnA henergy slow r hslow hr hlin hplateau hrank
    j coord basis held Jref href hinjref βref maskref hb hfee herase hZ hV hdm hl
  refine ⟨hΩ,?_⟩
  intro G O hO hbase data vel hvel frame read β mask U hU himage hF hread hβ hmask hcol hzero honto
  obtain ⟨δ,hδ,hh⟩ := he O hO hbase data vel hvel frame read β mask U hU himage hF hread hβ hmask hcol hzero honto
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ good
  exact choose_registered_raw_from_full_measure (originalSprayRawDecode «ι» N) good hδ (hh t ht htδ)

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.compact_original_spray_registered_groups_ae
#print axioms CriticalEmbedding.SignedPencils.P03.compact_original_spray_elects_registered_groups
