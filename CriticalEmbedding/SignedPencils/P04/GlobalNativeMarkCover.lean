import CriticalEmbedding.SignedPencils.P04.ElectedNativeCubicBasis

/-! # The common four-slot material coefficient on the finite native cover

The same elected raw coefficient defines both nominal operators at every
mark. The joint smooth germs on the compact central slice produce the
uniform raw neighborhood used to elect the coefficient.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.Stress SignedPencilScratch
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {V S F Z M₀ ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace M₀] [ChartedSpace V M₀] [IsManifold 𝓘(ℝ,V) ∞ M₀] [Fintype ι] [DecidableEq ι]

local notation "Shape" => S →L[ℝ] F
local notation "Jet" => V →L[ℝ] S →L[ℝ] F
local notation "Cov" => StrongDual ℝ V

/-- One finite collection of native charts for a given nominal material
field, with its actual stress, sign, source measure, and support. -/
def ElectedNativeMarkCover (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (K : Set Z) (C₀ : Z → Shape) (D₀ : Z → Jet)
    (τ : ∀ z : Z, (C₀ z).ker) (sign : Z → ℝ)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (L : K → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
  ∃ l : K → StrongDual ℝ Cov,
  ∃ s : ∀ x : K, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (s x).stress = τ x ∧ (s x).sign = sign x ∧
      (s x).slice = ContinuousLinearMap.id ℝ (l x).ker ∧ l x ((s x).chart (1,0)) = 1) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker V S F ι,
    ∃ U : centers → Set K, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      ∀ z ∈ U i, ∀ p : Z, dist p (z:Z) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : Jet, ‖D-D₀ z‖ ≤ ρ →
        (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D))

theorem elected_native_cover_of_cubic_marks
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ V)
    (K : Set Z) (hK : IsCompact K) (C₀ : Z → Shape) (D₀ : Z → Jet) (hc : ContinuousOn C₀ K) (hd : ContinuousOn D₀ K)
    (τ : ∀ z : Z, (C₀ z).ker) (sign : Z → ℝ)
    (he : ∀ z ∈ K, InstalledCubicSuccess j metric e (C₀ z) (D₀ z) (τ z) (sign z))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M₀ → Type _))
    (base : Z → M₀) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ElectedNativeMarkCover j metric e K C₀ D₀ τ sign μ L := by
  classical
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  choose l s hσ hs hslice hlu using fun x : K =>
    InstalledCubicSuccess.exists_native_cubic_center j metric e (C₀ x) (D₀ x) hdim (τ x) (sign x) (he x x.property)
  exact ⟨l,s,(fun x => ⟨hσ x,hs x,hslice x,hlu x⟩),compact_native_full_jet_gaussian_sampling (by decide)
    j metric hm e hdim K hK C₀ D₀ hc hd s g base hbase μ hmμ L hL⟩

theorem uniform_state_on_compact_marks {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    (p₀ : P) (K : Set Y) (hK : IsCompact K) (good : Set (P × Y))
    (hg : ∀ x : K, good ∈ 𝓝 (p₀,(x:Y))) :
    ∀ᶠ p in 𝓝 p₀, ∀ x : K, (p,(x:Y)) ∈ good := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let lift := fun z : P × K => (z.1,(z.2:Y))
  have hc : Continuous lift := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let bad := (lift ⁻¹' interior good)ᶜ
  have hclosed : IsClosed ((Prod.fst : P × K → P) '' bad) :=
    isClosedMap_fst_of_compactSpace _ (isOpen_interior.preimage hc).isClosed_compl
  have h₀ : p₀ ∉ (Prod.fst : P × K → P) '' bad := by
    rintro ⟨⟨p,x⟩,hx,hp⟩
    change p = p₀ at hp
    subst p
    exact hx (mem_interior_iff_mem_nhds.mpr (hg x))
  filter_upwards [hclosed.isOpen_compl.mem_nhds h₀] with p hp
  intro x
  apply interior_subset
  by_contra h
  exact hp ⟨(p,x),h,rfl⟩

variable {E H M T I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n N : ℕ} [Fintype I]

local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Cols" => EuclideanSpace ℝ (Fin 4) →L[ℝ] Amb
local notation "Raw" => I → Cols

private theorem elect_compact_smooth_cubic_marks
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) (D : Raw × Z → Jet)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref «π» rad χ cols j C D x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (hmark : ∀ x : K, ContinuousAt (fun z => ((τ z : (C z).ker) : S)) (0,(x:Z)) ∧ ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      ContinuousOn (fun z : Z => C (q,z)) K ∧ ContinuousOn (fun z : Z => D (q,z)) K ∧
      ∀ z ∈ K, InstalledCubicSuccess j metric e (C (q,z)) (D (q,z)) (τ (q,z)) (sign z) := by
  let good := {z : Raw × Z | ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z}
  have hu := uniform_state_on_compact_marks (0:Raw) K hK good hs
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨q,hq,hp,he⟩ := elect_compact_reference_cubic_mark_rows K hK metric hm e center hs
    (fun z => (τ z : S)) sign hmark hcount coord prior hprior (min η ε) (lt_min hη hε)
  have hq' := Metric.mem_ball.mp hq
  have hgood := hball (Metric.mem_ball.mpr (hq'.trans_le (min_le_left _ _)))
  have hmap : Continuous (fun z : Z => (q,z)) := continuous_const.prodMk continuous_id
  have hc : ContinuousOn (fun z : Z => C (q,z)) K := fun z hz =>
    (((hgood ⟨z,hz⟩).1.continuousAt).comp hmap.continuousAt).continuousWithinAt
  have hd : ContinuousOn (fun z : Z => D (q,z)) K := fun z hz =>
    (((hgood ⟨z,hz⟩).2.continuousAt).comp hmap.continuousAt).continuousWithinAt
  exact ⟨q,Metric.mem_ball.mpr (hq'.trans_le (min_le_right _ _)),hp,hc,hd,he⟩

/-- One arbitrarily small raw coefficient avoids the prior null set and
produces real finite Gaussian/Haar charts on all original compact material
marks. The source retains both actual operator tolerances after this raw
coefficient has been chosen. -/
theorem elect_compact_reference_native_sampling
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ V)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) (D : Raw × Z → Jet)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref «π» rad χ cols j C D x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (hmark : ∀ x : K, ContinuousAt (fun z => ((τ z : (C z).ker) : S)) (0,(x:Z)) ∧ ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M₀ → Type _))
    (base : Z → M₀) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      ElectedNativeMarkCover j metric e K (fun x => C (q,x)) (fun x => D (q,x)) (fun x => τ (q,x)) sign μ L := by
  obtain ⟨q,hq,hp,hc,hd,he⟩ := elect_compact_smooth_cubic_marks
    j metric hm e K hK C D center hs τ sign hmark hcount coord prior hprior ε hε
  exact ⟨q,hq,hp,elected_native_cover_of_cubic_marks j metric hm e hdim K hK _ _ hc hd
    (fun x => τ (q,x)) sign he g base hbase μ hmμ L hL⟩

section RadialCover

variable {W M₁ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M₁] [ChartedSpace W M₁] [IsManifold 𝓘(ℝ,W) ∞ M₁]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "JetW" => W →L[ℝ] S →L[ℝ] F
local notation "CovW" => StrongDual ℝ W

/-- A finite cover of the elected marks with one bound for the canonical section
at every allowed raw input, sampling scale, source point and radial frequency. -/
def ElectedNativeMarkCoverWithRadialSectionBound
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ W) (K : Set Z) (C₀ : Z → Shape) (D₀ : Z → JetW)
    (τ : ∀ z : Z, (C₀ z).ker) (sign : Z → ℝ)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (L : K → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
  ∃ l : K → StrongDual ℝ CovW,
  ∃ s : ∀ x : K, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (s x).stress = τ x ∧ (s x).sign = sign x ∧
      (s x).slice = ContinuousLinearMap.id ℝ (l x).ker ∧ l x ((s x).chart (1,0)) = 1) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker W S F ι,
    ∃ U : centers → Set K, ∃ ρ price : ℝ, 0 < ρ ∧ 0 < price ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : Z, dist p (z:Z) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ →
        ∀ D : JetW, ‖D-D₀ z‖ ≤ ρ →
        let v := (p,(C,D))
        (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) v ∧ Function.Surjective C ∧
          ∀ scale ∈ Icc (0 : ℝ) (c i).scale, ∀ t ∈ L i.val (c i).d, ∀ a : ℝ, 1 ≤ a →
            ContinuousLinearMap.opNorm (E := StrongDual ℝ C.ker) (F := CovW) (σ₁₂ := RingHom.id ℝ)
              (mixedStressRangeSection j C (a • (s i.val).chart (1,(c i).angle (v,(c i).sectionPoint v + scale • t)))) ≤
                a⁻¹ * price

/-- The same stresses, signs and charts furnish the radial section estimate on the finite cover. -/
theorem elected_native_cover_with_radial_section_bound_of_cubic_marks
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ W) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ W)
    (K : Set Z) (hK : IsCompact K) (C₀ : Z → Shape) (D₀ : Z → JetW) (hc : ContinuousOn C₀ K) (hd : ContinuousOn D₀ K)
    (τ : ∀ z : Z, (C₀ z).ker) (sign : Z → ℝ)
    (he : ∀ z ∈ K, InstalledCubicSuccess j metric e (C₀ z) (D₀ z) (τ z) (sign z))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : M₁ → Type _))
    (base : Z → M₁) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,W) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ElectedNativeMarkCoverWithRadialSectionBound j metric e K C₀ D₀ τ sign μ L := by
  classical
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  choose l s hσ hs hslice hlu using fun x : K =>
    InstalledCubicSuccess.exists_native_cubic_center j metric e (C₀ x) (D₀ x) hdim (τ x) (sign x) (he x x.property)
  exact ⟨l,s,(fun x => ⟨hσ x,hs x,hslice x,hlu x⟩),compact_smooth_native_full_jet_gaussian_sampling_with_radial_section_bound
    (by decide) j metric hm e hdim K hK C₀ D₀ hc hd s g base hbase μ hmμ L hL⟩

/-- Elect one raw coefficient outside the prior null set and price the canonical sections
on the resulting native cover of its actual material marks. -/
theorem elect_compact_reference_native_sampling_with_radial_section_bound
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ W) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ W)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) (D : Raw × Z → JetW)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref «π» rad χ cols j C D x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (hmark : ∀ x : K, ContinuousAt (fun z => ((τ z : (C z).ker) : S)) (0,(x:Z)) ∧ ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : M₁ → Type _))
    (base : Z → M₁) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,W) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      ElectedNativeMarkCoverWithRadialSectionBound j metric e K (fun x => C (q,x)) (fun x => D (q,x)) (fun x => τ (q,x)) sign μ L := by
  obtain ⟨q,hq,hp,hc,hd,he⟩ := elect_compact_smooth_cubic_marks
    j metric hm e K hK C D center hs τ sign hmark hcount coord prior hprior ε hε
  exact ⟨q,hq,hp,elected_native_cover_with_radial_section_bound_of_cubic_marks j metric hm e hdim K hK _ _ hc hd
    (fun x => τ (q,x)) sign he g base hbase μ hmμ L hL⟩

end RadialCover

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.elected_native_cover_of_cubic_marks
#print axioms CriticalEmbedding.SignedPencils.P04.elect_compact_reference_native_sampling
#print axioms CriticalEmbedding.SignedPencils.P04.elected_native_cover_with_radial_section_bound_of_cubic_marks
#print axioms CriticalEmbedding.SignedPencils.P04.elect_compact_reference_native_sampling_with_radial_section_bound
