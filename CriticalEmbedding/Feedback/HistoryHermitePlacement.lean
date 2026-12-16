import CriticalEmbedding.Feedback.InstalledColumn

/-! # Physical placement of the registered history columns

The estimates in divided coordinates are transferred to the original
reference map without changing the stress, normal frame or centre metric.
For each finite return the two registered chart germs then give a pair
of smooth global fields supported on the prescribed compact body. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary CriticalEmbedding.Feedback

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k order ℓ : ℕ} {ι₀ κ I : Type*} [Fintype I]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

@[reducible] private local instance historyChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance historyChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))


/-- Convert the paid geometry back to the same original reference. The
Gram and derivative costs acquire the square and the first power of the
installation scale, respectively. The normal reader bill stays fixed. -/
theorem reference_hermite_geometry (site : MixedPhysicalSite κ ι₀ n M) (i : ι₀)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (Z O : Set X) (op : IsOpen O)
    (sub : O ⊆ Z) (inside : Z ⊆ N.domain) {t B K : ℝ}
    (purchased : PurchasedNormalRowBounds N met order Z t B K)
    (d : Pos) (fit : (d:ℝ) ≤ 2*t) {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.slope G N.frame str O O d 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    PhysicalSourceRowGeometry N.stress site.σ F N.frame str O O d 1 order
      ((site.scale:ℝ)^2*cG) ((site.scale:ℝ)*G₀) (fee*B) (1+K) 2 1 := by
  intro G F str fee geo
  let s := (site.scale:ℝ)
  have sp : 0 < s := site.scale.property
  have same : F = s • G := by
    funext x
    exact (smul_inv_smul₀ sp.ne' (F x)).symm
  have deriv (x : X) : fderiv ℝ F x = s • fderiv ℝ G x := by
    rw [same,fderiv_const_smul_field]
    all_goals rfl
  have regular : ContDiffOn ℝ ∞ F O := by
    rw [same]
    exact geo.smooth.const_smul s
  have immersion (x : X) (hx : x ∈ O) : Injective (fderiv ℝ F x) := by
    intro u v e
    rw [deriv,smul_apply,smul_apply] at e
    apply geo.immersion x hx
    simpa only [inv_smul_smul₀ sp.ne'] using congrArg (fun y : Y => s⁻¹ • y) e
  have gram (x : X) (hx : x ∈ O) (u : X) :
      s^2*cG*‖u‖^2 ≤ ‖fderiv ℝ F x u‖^2 := by
    rw [deriv,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg sp.le,
      mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (geo.gram x hx u) (sq_nonneg _)
  have position (j : ℕ) (hj : j ≤ order) (x : X) (hx : x ∈ O) :
      (d:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F x‖ ≤ s*G₀ := by
    have smooth := geo.smooth.contDiffAt (op.mem_nhds hx)
    rw [same,iteratedFDeriv_const_smul_apply (smooth.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg sp.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (geo.position j hj x hx) sp.le
  obtain ⟨rows,der,frame⟩ := purchased.2 d fit O sub
  have sections (x : X) (hx : x ∈ O) : ∃ R : CriticalEmbedding.E k →L[ℝ] S,
      Function.RightInverse R (N.row x) ∧ ‖R‖ ≤ K := by
    have price := purchased.1 x (sub hx)
    exact ⟨_,price.2.1,price.2.2.1⟩
  have paid := geometry_of_measured_sections N O O op (sub.trans inside) Subset.rfl order d d 1
    (s^2*cG) (s*G₀) B B 2 K d.property.le le_rfl ((div_le_one d.property).mpr le_rfl)
    (measured_first_row rows der) rows frame sections regular immersion gram position
  exact paid.2.2

#print axioms reference_hermite_geometry

/-- The registered clock is smooth at the physical width. -/
theorem history_carrier_smooth (w : Pos) (z : X) (ξ : StrongDual ℝ X) :
    ContDiff ℝ ∞ (doubleVisitPhase (registeredPrimaryWidth w) z ξ) := by
  rw [funext (double_visit_phase_eq w z ξ)]
  have affine : ContDiff ℝ ∞ (GaussianPrimary.phase ξ z) :=
    ξ.contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((Complex.ofRealCLM.contDiff.comp (affine.div_const ((w:ℝ)^2))).mul
    (contDiff_const (c:=Complex.I))).cexp

#print axioms history_carrier_smooth

/-- Restrict the assembly to the actual finite visits. No bound or
regularity assumption is made on the unused tail of the visit arrays. -/
theorem history_visit_sum (U : I → ℕ → M → Y) (gain : ℝ) (D₀ : Set M)
    (closed : IsClosed D₀)
    (paid : ∀ i, ∀ p : Fin (ℓ+1), ContMDiff IM IY ∞ (U i p.val) ∧
      tsupport (U i p.val) ⊆ D₀) :
    let T := ∑ a ∈ Finset.range (ℓ+1), gain • ∑ i, U i a
    ContMDiff IM IY ∞ T ∧ tsupport T ⊆ D₀ := by
  intro T
  constructor
  · refine contMDiff_finsetSum' (t:=Finset.range (ℓ+1))
      (f:=fun p => gain • ∑ i, U i p) (fun p hp => ?_)
    exact contMDiff_const_rescale _ (contMDiff_finsetSum' (t:=Finset.univ)
      (f:=fun i => U i p) (fun i _ => (paid i ⟨p,Finset.mem_range.mp hp⟩).1)) gain
  · apply closure_minimal _ closed
    intro x hx
    by_contra out
    apply hx
    change T x = 0
    simp only [T,Finset.sum_apply,Pi.smul_apply]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have vanish : ∑ i, U i p x = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      exact image_eq_zero_of_notMem_tsupport
        (fun h => out ((paid i ⟨p,Finset.mem_range.mp hp⟩).2 h))
    rw [vanish,smul_zero]

#print axioms history_visit_sum

/-- Construct both global quadratures at every registered visit. The
position and strain estimates can use the same representatives because
the chart germs and support determine the global fields uniquely. -/
theorem history_registered_placement_at_geometry_with_strain (site : MixedPhysicalSite κ ι₀ n M) (i : ι₀)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z : X) (hz : z ∈ N.domain) (O K : Set X) (op : IsOpen O)
    (dom : O ⊆ N.domain) (compact : IsCompact K) (buffer : K ⊆ O)
    (w : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (χ : I → ℕ → X → ℝ) (gain : ℝ) (A D₁ : I → ℕ → SchwartzMap X ℂ)
    (a b : I → ℕ → SchwartzMap X (StrongDual ℝ X))
    (masks : ∀ i, ∀ p : Fin (ℓ+1),
      ContDiffOn ℝ ∞ (χ i p.val) O ∧ tsupport (χ i p.val) ⊆ K)
    {Z:Set X} {scale drift cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let ob := site.chart i
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d := registeredPrimaryWidth w
    let carrier := doubleVisitPhase d z ξ
    let body := ob.symm '' K
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O Z scale drift order
      cG G₀ R₀ R_B F₀ E₀ →
    ∃ U V : I → ℕ → M → Y,
      let T := ∑ p ∈ Finset.range (ℓ+1), gain • ∑ j, U j p
      let H := ∑ p ∈ Finset.range (ℓ+1), gain • ∑ j, V j p
      ContMDiff IM IY ∞ T ∧ ContMDiff IM IY ∞ H ∧
      tsupport T ⊆ body ∧ tsupport H ⊆ body ∧
      ∀ j, ∀ p : Fin (ℓ+1),
        ContMDiff IM IY ∞ (U j p.val) ∧ ContMDiff IM IY ∞ (V j p.val) ∧
        tsupport (U j p.val) ⊆ body ∧ tsupport (V j p.val) ⊆ body ∧
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ j p.val)
          (ordinaryReturnCovectors z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val))
          carrier 0 0 (U j p.val) (V j p.val) ∧
        ∀ x∈O,∀u v:X,
          let L := physicalMaterialShapeRow N.stress site.σ G N.frame str x
          let test := N.stress.symm (symmetricSquareProduct X u v)
          let carried := metricKernelProjection (N.metric z) L test
          let cov := ordinaryReturnCovectors z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val)
          let read := fun f:M→Y↦quarticPacketComponent ob u v (linearStrain (I:=IM) site.σ site.reference f) x
          (read (U j p.val):ℂ)+Complex.I*(read (V j p.val):ℂ)=
            2*((homogeneousStress N.stress G (fun y↦χ j p.val y • (cov y).1) x carried:ℂ)+
              Complex.I*(homogeneousStress N.stress G (fun y↦χ j p.val y • (cov y).2) x carried:ℂ)) := by
  intro ob G str d carrier body geo
  have good : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have nonzero : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have inside : O ⊆ ob.target := dom.trans N.inside
  have closed : IsClosed body :=
    (compact.image_of_continuousOn (ob.continuousOn_symm.mono (buffer.trans inside))).isClosed
  have phase : ContDiffOn ℝ ∞ carrier O := (history_carrier_smooth w z ξ).contDiffOn
  have placed (j : I) (p : Fin (ℓ+1)) :
      ∃ U V : M → Y, ContMDiff IM IY ∞ U ∧ ContMDiff IM IY ∞ V ∧
        tsupport U ⊆ body ∧ tsupport V ⊆ body ∧
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ j p.val)
          (ordinaryReturnCovectors z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val))
          carrier 0 0 U V ∧
        ∀ x∈O,∀u v:X,
          let L := physicalMaterialShapeRow N.stress site.σ G N.frame str x
          let test := N.stress.symm (symmetricSquareProduct X u v)
          let carried := metricKernelProjection (N.metric z) L test
          let cov := ordinaryReturnCovectors z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val)
          let read := fun f:M→Y↦quarticPacketComponent ob u v (linearStrain (I:=IM) site.σ site.reference f) x
          (read U:ℂ)+Complex.I*(read V:ℂ)=
            2*((homogeneousStress N.stress G (fun y↦χ j p.val y • (cov y).1) x carried:ℂ)+
              Complex.I*(homogeneousStress N.stress G (fun y↦χ j p.val y • (cov y).2) x carried:ℂ)) := by
    obtain ⟨U,V,su,sv,ku,kv,germs,strain⟩ :=
      registeredSlotCovectors_placed site.reference site.smooth ob good N.stress (N.metric z)
        (N.positive z hz) nonzero z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val)
        (χ j p.val) 0 0 N.frame str op inside compact buffer (masks j p).2
        (fun _ _ _ => ⟨rfl,rfl⟩) phase (masks j p).1 contDiffOn_const contDiffOn_const geo
    refine ⟨U,V,su,sv,ku,kv,germs,?_⟩
    intro x hx u v
    simpa only [Pi.zero_apply,sub_zero,Complex.ofReal_zero,mul_zero,add_zero,zero_add] using strain x hx u v
  choose R H price using placed
  let index := fun p : ℕ => (⟨p % (ℓ+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ+1))
  let U := fun j p => R j (index p)
  let V := fun j p => H j (index p)
  have index_eq (p : Fin (ℓ+1)) : index p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  have eqU (j : I) (p : Fin (ℓ+1)) : U j p.val = R j p := congrArg (R j) (index_eq p)
  have eqV (j : I) (p : Fin (ℓ+1)) : V j p.val = H j p := congrArg (H j) (index_eq p)
  obtain ⟨su,ku⟩ := history_visit_sum (ℓ:=ℓ) U gain body closed (fun j p => by
    rw [eqU]
    exact ⟨(price j p).1,(price j p).2.2.1⟩)
  obtain ⟨sv,kv⟩ := history_visit_sum (ℓ:=ℓ) V gain body closed (fun j p => by
    rw [eqV]
    exact ⟨(price j p).2.1,(price j p).2.2.2.1⟩)
  refine ⟨U,V,su,sv,ku,kv,?_⟩
  intro j p
  rw [eqU,eqV]
  exact price j p


/-- The original placement projection, retaining its established interface. -/
theorem history_registered_placement_at_geometry (site : MixedPhysicalSite κ ι₀ n M) (i : ι₀)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z : X) (hz : z ∈ N.domain) (O K : Set X) (op : IsOpen O)
    (dom : O ⊆ N.domain) (compact : IsCompact K) (buffer : K ⊆ O)
    (w : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (χ : I → ℕ → X → ℝ) (gain : ℝ) (A D₁ : I → ℕ → SchwartzMap X ℂ)
    (a b : I → ℕ → SchwartzMap X (StrongDual ℝ X))
    (masks : ∀ i, ∀ p : Fin (ℓ+1),
      ContDiffOn ℝ ∞ (χ i p.val) O ∧ tsupport (χ i p.val) ⊆ K)
    {Z:Set X} {scale drift cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let ob := site.chart i
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d := registeredPrimaryWidth w
    let carrier := doubleVisitPhase d z ξ
    let body := ob.symm '' K
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O Z scale drift order
      cG G₀ R₀ R_B F₀ E₀ →
    ∃ U V : I → ℕ → M → Y,
      let T := ∑ p ∈ Finset.range (ℓ+1), gain • ∑ j, U j p
      let H := ∑ p ∈ Finset.range (ℓ+1), gain • ∑ j, V j p
      ContMDiff IM IY ∞ T ∧ ContMDiff IM IY ∞ H ∧
      tsupport T ⊆ body ∧ tsupport H ⊆ body ∧
      ∀ j, ∀ p : Fin (ℓ+1),
        ContMDiff IM IY ∞ (U j p.val) ∧ ContMDiff IM IY ∞ (V j p.val) ∧
        tsupport (U j p.val) ⊆ body ∧ tsupport (V j p.val) ⊆ body ∧
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ j p.val)
          (ordinaryReturnCovectors z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val))
          carrier 0 0 (U j p.val) (V j p.val) := by
  intro ob G str d carrier body geo
  obtain ⟨U,V,su,sv,ku,kv,reads⟩ := history_registered_placement_at_geometry_with_strain site i N z hz O K op dom
    compact buffer w ξ β χ gain A D₁ a b masks geo
  exact ⟨U,V,su,sv,ku,kv,fun j p ↦ ⟨(reads j p).1,(reads j p).2.1,(reads j p).2.2.1,
    (reads j p).2.2.2.1,(reads j p).2.2.2.2.1⟩⟩

#print axioms history_registered_placement_at_geometry_with_strain

theorem history_registered_placement (site : MixedPhysicalSite κ ι₀ n M) (i : ι₀)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z : X) (hz : z ∈ N.domain) (O K : Set X) (op : IsOpen O)
    (dom : O ⊆ N.domain) (compact : IsCompact K) (buffer : K ⊆ O)
    (w : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (χ : I → ℕ → X → ℝ) (gain : ℝ) (A D₁ : I → ℕ → SchwartzMap X ℂ)
    (a b : I → ℕ → SchwartzMap X (StrongDual ℝ X))
    (masks : ∀ i, ∀ p : Fin (ℓ+1),
      ContDiffOn ℝ ∞ (χ i p.val) O ∧ tsupport (χ i p.val) ⊆ K)
    {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let ob := site.chart i
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d := registeredPrimaryWidth w
    let carrier := doubleVisitPhase d z ξ
    let body := ob.symm '' K
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    ∃ U V : I → ℕ → M → Y,
      let T := ∑ p ∈ Finset.range (ℓ+1), gain • ∑ j, U j p
      let H := ∑ p ∈ Finset.range (ℓ+1), gain • ∑ j, V j p
      ContMDiff IM IY ∞ T ∧ ContMDiff IM IY ∞ H ∧
      tsupport T ⊆ body ∧ tsupport H ⊆ body ∧
      ∀ j, ∀ p : Fin (ℓ+1),
        ContMDiff IM IY ∞ (U j p.val) ∧ ContMDiff IM IY ∞ (V j p.val) ∧
        tsupport (U j p.val) ⊆ body ∧ tsupport (V j p.val) ⊆ body ∧
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ j p.val)
          (ordinaryReturnCovectors z d β carrier (A j p.val) (D₁ j p.val) (a j p.val) (b j p.val))
          carrier 0 0 (U j p.val) (V j p.val) := by
  intro ob G str d carrier body geo
  exact history_registered_placement_at_geometry site i N z hz O K op dom compact buffer
    w ξ β χ gain A D₁ a b masks geo

#print axioms history_registered_placement_at_geometry

#print axioms history_registered_placement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
