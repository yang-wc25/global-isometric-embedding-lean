import CriticalEmbedding.SignedPencils.P04.NativeSampledStressWindow
import CriticalEmbedding.SignedPencils.P04.CoordinatedReferenceCubicMarks

/-! # One reference parameter for the complete signed Haar sampling family

Apply the four-slot common election only after recording a common raw
neighborhood for the physical fields. Compactness then gives one radius
for both jet errors, the marked stress, the sign and the sample scale.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.Stress SignedPencilScratch
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {V S F Z M₀ «ι» : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace M₀] [ChartedSpace V M₀] [IsManifold 𝓘(ℝ,V) ∞ M₀] [Fintype «ι»] [DecidableEq «ι»]

local notation "Shape" => S →L[ℝ] F
local notation "Jet" => V →L[ℝ] S →L[ℝ] F
local notation "Cov" => StrongDual ℝ V

variable {E H M T I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n N : ℕ} [Fintype I]

local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Cols" => EuclideanSpace ℝ (Fin 4) →L[ℝ] Amb
local notation "Raw" => I → Cols

/-- Restrict the election to the neighborhood where both raw fields and the stress
are continuous. All three restrictions and the cubic success use one coefficient. -/
private theorem elect_signed_native_slices
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) («D» : Raw × Z → Jet)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (ht : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (ε : ℝ) (hε : 0 < ε)
    (elect : ∀ δ : ℝ, 0 < δ → ∃ q ∈ Metric.ball (0 : Raw) δ, coord.symm q ∉ prior ∧
      ∀ z ∈ K, InstalledCubicSuccess j metric e (C (q,z)) («D» (q,z)) (τ (q,z)) (sign z)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧ ContinuousOn (fun z : Z => C (q,z)) K ∧
      ContinuousOn (fun z : Z => «D» (q,z)) K ∧ ContinuousOn (fun z : Z => (τ (q,z) : S)) K ∧
      ∀ z ∈ K, InstalledCubicSuccess j metric e (C (q,z)) («D» (q,z)) (τ (q,z)) (sign z) := by
  let good := {z : Raw × Z | (ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z) ∧ ContinuousAt (fun z => (τ z : S)) z}
  have hu := uniform_state_on_compact_marks (0:Raw) K hK good (fun x => (hs x).and (ht x))
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨q,hq,hp,he⟩ := elect (min η ε) (lt_min hη hε)
  have hq' := Metric.mem_ball.mp hq
  have hgood := hball (Metric.mem_ball.mpr (hq'.trans_le (min_le_left _ _)))
  have hmap : Continuous (fun z : Z => (q,z)) := continuous_const.prodMk continuous_id
  have hc : ContinuousOn (fun z : Z => C (q,z)) K := fun z hz =>
    (((hgood ⟨z,hz⟩).1.1.continuousAt).comp hmap.continuousAt).continuousWithinAt
  have hd : ContinuousOn (fun z : Z => «D» (q,z)) K := fun z hz =>
    (((hgood ⟨z,hz⟩).1.2.continuousAt).comp hmap.continuousAt).continuousWithinAt
  have ht' : ContinuousOn (fun z : Z => (τ (q,z) : S)) K := fun z hz =>
    ((hgood ⟨z,hz⟩).2.comp hmap.continuousAt).continuousWithinAt
  exact ⟨q,Metric.mem_ball.mpr (hq'.trans_le (min_le_right _ _)),hp,hc,hd,ht',he⟩

/-- One arbitrarily small raw coefficient avoids the prior null set and
produces real finite Gaussian/Haar charts on all original compact material
marks. The source retains both actual operator tolerances after this raw
coefficient has been chosen. -/
theorem elect_shared_smooth_signed_native_haar_cover
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ V)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) («D» : Raw × Z → Jet)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref «π» rad χ cols j C «D» x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (ht : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z)
    (hmark : ∀ x : K, ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M₀ → Type _))
    (base : Z → M₀) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      SmoothNativeSignedSamplingCover j metric e K (fun x => C (q,x)) (fun x => «D» (q,x)) (fun x => τ (q,x)) sign μ L := by
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  obtain ⟨q,hq,hp,hc,hd,ht',he⟩ := elect_signed_native_slices
    j metric e K hK C «D» hs τ sign ht coord prior ε hε
    (elect_compact_reference_cubic_mark_rows K hK metric hm e center hs (fun z => (τ z : S)) sign
      (fun x => ⟨(ht x).self_of_nhds,hmark x⟩) hcount coord prior hprior)
  have hsign : ContinuousOn sign K := fun z hz => (hmark ⟨z,hz⟩).1.continuousWithinAt
  exact ⟨q,hq,hp,compact_smooth_native_sampled_stress_cover
    j metric hm e hdim K hK _ _ hc hd (fun x => τ (q,x)) sign ht' hsign he g base hbase μ hmμ L hL⟩

/-- The selected raw coefficient and its finite signed source are
unchanged when the extra smoothness fields are forgotten. -/
theorem elect_shared_signed_native_haar_cover
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ V)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) («D» : Raw × Z → Jet)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref «π» rad χ cols j C «D» x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (ht : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z)
    (hmark : ∀ x : K, ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M₀ → Type _))
    (base : Z → M₀) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      NativeSignedSamplingCover j metric e K (fun x => C (q,x)) (fun x => «D» (q,x)) (fun x => τ (q,x)) sign μ L := by
  obtain ⟨q,hq,hprior',hcover⟩ := elect_shared_smooth_signed_native_haar_cover
    j metric hm e hdim K hK C «D» center hs τ sign ht hmark hcount coord prior hprior
    ε hε g base hbase μ hmμ L hL
  exact ⟨q,hq,hprior',hcover.toNativeSignedSamplingCover⟩

/-- The same compact signed source is available in the original registered
residual coordinates. The model jet need not be the full material derivative;
the subsequent column estimates pay the difference at the same raw coefficient. -/
theorem elect_coordinated_smooth_signed_native_haar_cover
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ V)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) («D» : Raw × Z → Jet)
    (center : ∀ x : K, CoordinatedReferenceCubicMarkRows (Y := Y) (IM := IM) n ref «π» rad χ cols j C «D» x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (ht : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z)
    (hmark : ∀ x : K, ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M₀ → Type _))
    (base : Z → M₀) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      SmoothNativeSignedSamplingCover j metric e K (fun x => C (q,x)) (fun x => «D» (q,x)) (fun x => τ (q,x)) sign μ L := by
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  obtain ⟨q,hq,hp,hc,hd,ht',he⟩ := elect_signed_native_slices
    j metric e K hK C «D» hs τ sign ht coord prior ε hε
    (elect_compact_coordinated_reference_cubic_marks K hK metric hm e center hs (fun z => (τ z : S)) sign
      (fun x => ⟨(ht x).self_of_nhds,hmark x⟩) hcount coord prior hprior)
  have hsign : ContinuousOn sign K := fun z hz => (hmark ⟨z,hz⟩).1.continuousWithinAt
  exact ⟨q,hq,hp,compact_smooth_native_sampled_stress_cover
    j metric hm e hdim K hK _ _ hc hd (fun x => τ (q,x)) sign ht' hsign he g base hbase μ hmμ L hL⟩

section RadialSignedCover

variable {W M₁ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M₁] [ChartedSpace W M₁] [IsManifold 𝓘(ℝ,W) ∞ M₁]

local notation "JetW" => W →L[ℝ] S →L[ℝ] F

/-- The elected raw coefficient supplies the signed Haar charts and a common bound
for their canonical sections at every allowed scale and radial frequency. -/
theorem elect_shared_smooth_signed_native_haar_cover_with_radial_section_bound
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ W) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ W)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) («D» : Raw × Z → JetW)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref «π» rad χ cols j C «D» x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (ht : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z)
    (hmark : ∀ x : K, ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : M₁ → Type _))
    (base : Z → M₁) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,W) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      PricedSmoothNativeSignedSamplingCover j metric e K (fun x => C (q,x)) (fun x => «D» (q,x)) (fun x => τ (q,x)) sign μ L := by
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  obtain ⟨q,hq,hp,hc,hd,ht',he⟩ := elect_signed_native_slices
    j metric e K hK C «D» hs τ sign ht coord prior ε hε
    (elect_compact_reference_cubic_mark_rows K hK metric hm e center hs (fun z => (τ z : S)) sign
      (fun x => ⟨(ht x).self_of_nhds,hmark x⟩) hcount coord prior hprior)
  have hsign : ContinuousOn sign K := fun z hz => (hmark ⟨z,hz⟩).1.continuousWithinAt
  exact ⟨q,hq,hp,compact_priced_smooth_native_sampled_stress_cover
    j metric hm e hdim K hK _ _ hc hd (fun x => τ (q,x)) sign ht' hsign he g base hbase μ hmμ L hL⟩

/-- In registered residual coordinates, the same elected coefficient supplies the
signed samples and the radial section estimate for its original material fields. -/
theorem elect_coordinated_smooth_signed_native_haar_cover_with_radial_section_bound
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ W) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ W)
    (K : Set Z) (hK : IsCompact K) (C : Raw × Z → Shape) («D» : Raw × Z → JetW)
    (center : ∀ x : K, CoordinatedReferenceCubicMarkRows (Y := Y) (IM := IM) n ref «π» rad χ cols j C «D» x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (τ : ∀ z, (C z).ker) (sign : Z → ℝ)
    (ht : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z)
    (hmark : ∀ x : K, ContinuousAt sign (x:Z) ∧
      ((τ (0,(x:Z)) : (C (0,(x:Z))).ker) : S) = ((center x).stress : S) ∧ sign x = (center x).sign)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : M₁ → Type _))
    (base : Z → M₁) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,W) ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (hmμ : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : K → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
      PricedSmoothNativeSignedSamplingCover j metric e K (fun x => C (q,x)) (fun x => «D» (q,x)) (fun x => τ (q,x)) sign μ L := by
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  obtain ⟨q,hq,hp,hc,hd,ht',he⟩ := elect_signed_native_slices
    j metric e K hK C «D» hs τ sign ht coord prior ε hε
    (elect_compact_coordinated_reference_cubic_marks K hK metric hm e center hs (fun z => (τ z : S)) sign
      (fun x => ⟨(ht x).self_of_nhds,hmark x⟩) hcount coord prior hprior)
  have hsign : ContinuousOn sign K := fun z hz => (hmark ⟨z,hz⟩).1.continuousWithinAt
  exact ⟨q,hq,hp,compact_priced_smooth_native_sampled_stress_cover
    j metric hm e hdim K hK _ _ hc hd (fun x => τ (q,x)) sign ht' hsign he g base hbase μ hmμ L hL⟩

end RadialSignedCover

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.elect_shared_signed_native_haar_cover

#print axioms CriticalEmbedding.SignedPencils.P04.elect_shared_smooth_signed_native_haar_cover

#print axioms CriticalEmbedding.SignedPencils.P04.elect_coordinated_smooth_signed_native_haar_cover

#print axioms CriticalEmbedding.SignedPencils.P04.elect_shared_smooth_signed_native_haar_cover_with_radial_section_bound
#print axioms CriticalEmbedding.SignedPencils.P04.elect_coordinated_smooth_signed_native_haar_cover_with_radial_section_bound
