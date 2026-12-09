import CriticalEmbedding.SignedPencils.P04.ContinuedInstalledVelocity

/-! # Cubic submersion at a continuous material mark of the original spray

The two physical input identities identify the zeroth order shape and the
held plus residual leading jet on a single material slice. The high
angle, both right rows and all 96 left rows are constructed from the
actual moving shape before taking the joint marking derivative.
-/

noncomputable section
open MeasureTheory Manifold Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {E H M T I X S F Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n N : ℕ} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype ι] [DecidableEq ι]

local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" => D₄ →L[ℝ] Amb
local notation "Raw" => I → Cols
local notation "Grp" => Fin (installedGroupCount n)

/-- The chart data at one center concern only the two original spray
readings, the installed signed patch, and the primitive shape and jet.
Their cubic readout, its rank, and a continuation of its frames are
constructed from these data. -/
structure ReferenceCubicMarkRows (n : ℕ) (ref : M → Amb) (π : T → M)
    (rad χ : I → T → ℝ) (cols : I → T → Cols) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : Raw × Z → S →L[ℝ] F) (dC : Raw × Z → X →L[ℝ] S →L[ℝ] F) (x : Z) where
  y : T
  normal : ∀ i u, cols i y u ∈ normalSpace (I := IM) ref (π y)
  energy : ∀ i, 0 < rad i y
  plateau : ∀ i, χ i y = 1
  basisChange : I → D₄ ≃ₗ[ℝ] D₄
  θ : I → Real.Angle
  rank : ∀ i, 3 ≤ finrank ℝ ((cols i y).codRestrict (normalSpace (I := IM) ref (π y)) (normal i)).range
  b : Basis (Fin n) ℝ (StrongDual ℝ X)
  heldRows : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)
  residualRows : PencilStressCoordinates n →ₗ[ℝ] normalSpace (I := IM) ref (π y)
  installed : InstalledPencilRows j (C (0,x)) b heldRows residualRows
  tensorEntries : installed.heldTensorEntries
  onto : Function.Surjective (C (0,x))
  stress : (C (0,x)).ker
  sign : ℝ
  sheet : Set (StrongDual ℝ X)
  β : I → StrongDual ℝ X
  mask : I → ℝ
  groups : InstalledGroupFrames installed onto stress sign sheet β mask
  plane : Submodule ℝ (StrongDual ℝ X)
  ell : StrongDual ℝ (StrongDual ℝ X)
  pole : StrongDual ℝ X
  patch : InstalledGroupChart j (C (0,x)) stress sign plane ell pole
  onPatch : sheet ⊆ patch.carrier
  valueShape : (I → normalSpace (I := IM) ref (π y)) → S →L[ℝ] F
  heldJet : (I → normalSpace (I := IM) ref (π y)) → X →L[ℝ] S →L[ℝ] F
  slice :
    let axis := fun i => ![basisChange i (fourHarmonicColumn (θ i)),basisChange i (fourHarmonicVelocity (θ i))]
    let sample := globalSprayMarkedPair (IM := IM) ref π rad χ cols y normal axis
    let val := fun q i => sample q i 0
    let vel := fun q i => sample q i 1
    ContDiffAt ℝ ∞ valueShape (val 0) ∧ ContDiffAt ℝ ∞ heldJet (val 0) ∧
      ∀ᶠ q in 𝓝 0, C (q,x) = valueShape (val q) ∧
        dC (q,x) = heldJet (val q) + residualShapeDerivative j β mask (installedResidualInclusion installed) (vel q)

variable {ref : M → EuclideanSpace ℝ (Fin N)} {π : T → M} {rad χ : I → T → ℝ}
    {cols : I → T → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {C : (I → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) × Z → S →L[ℝ] F}
    {dC : (I → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) × Z → X →L[ℝ] S →L[ℝ] F} {x : Z}

/-- The same full shape and its stated leading derivative are used in
every matrix and every pencil equation, for all nearby raw parameters and
markings. Submersivity at the central mark uses ambient four-column
variations at fixed harmonic values. -/
theorem ReferenceCubicMarkRows.exists_submersive_patch
    (a : ReferenceCubicMarkRows (IM := IM) n ref π rad χ cols j C dC x)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ X)
    (hs : ∀ᶠ z in 𝓝 (0,x), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ dC z)
    (stress : Raw × Z → S) (sign : Z → ℝ) (ht : ContinuousAt stress (0,x)) (hsg : ContinuousAt sign x)
    (ht₀ : stress (0,x) = (a.stress : S)) (hs₀ : sign x = a.sign) :
    ∃ ξ : (S →L[ℝ] F) → Grp → StrongDual ℝ X, ∃ r : (S →L[ℝ] F) → Grp → Fin 2 → StrongDual ℝ X,
    ∃ Q : (S →L[ℝ] F) → Grp → Fin 96 → S, ∃ O : Set (Raw × Z),
      let matrices := fun z => markedShapeJetColumns j metric e ξ r Q (C z,dC z)
      let read := fun z g => physicalCubicTarget (matrices z g).1 (matrices z g).2
      IsOpen O ∧ (0,x) ∈ O ∧ ContDiffOn ℝ ∞ read O ∧ Function.Surjective (fderiv ℝ read (0,x)) ∧
      ∀ z ∈ O, ∀ g, Function.Surjective (C z) ∧ finrank ℝ (mixedStressPencil j (C z) (ξ (C z) g)).ker = 96 ∧
        0 < sign z.2 * mixedStressCovector j (ξ (C z) g) (ξ (C z) g) (stress z) ∧
        (∀ ν, mixedStressPencil j (C z) (ξ (C z) g) (r (C z) g ν) = 0) ∧
        (∀ k, Q (C z) g k ∈ (C z).ker ∧ ∀ v, mixedStressCovector j (ξ (C z) g) v (Q (C z) g k) = 0) ∧
        LinearIndependent ℝ (r (C z) g) ∧ LinearIndependent ℝ (Q (C z) g) ∧
        let T := mixedStressRieszPencil j (C z) (ξ (C z) g)
        Function.Surjective ((rankQNormalBlock T).comp ((mixedStressRieszPencil j (C z)).comp (materialChartTangent a.plane a.ell).subtypeL)) ∧
        Function.Surjective ((rankQNormalBlock T).comp (mixedStressRieszPencil j (C z))) := by
  classical
  let axis := fun i => ![a.basisChange i (fourHarmonicColumn (a.θ i)),a.basisChange i (fourHarmonicVelocity (a.θ i))]
  let sample := globalSprayMarkedPair (IM := IM) ref π rad χ cols a.y a.normal axis
  let v := fun i => sample 0 i 0
  let w := fun i => sample 0 i 1
  obtain ⟨hc,hh,he⟩ := a.slice
  have hbase : a.valueShape v = C (0,x) := he.self_of_nhds.1.symm
  obtain ⟨ξ,r,Q,hsm,hfix,hgeo⟩ := exists_continued_installed_velocity_columns a.installed a.groups a.patch a.onPatch
    metric hm e a.valueShape a.heldJet v w hbase hc hh
  let cols₀ := continuedVelocityColumns j metric e a.valueShape a.heldJet a.β a.mask
    (installedResidualInclusion a.installed) ξ r Q
  let moving := fun t g => physicalCubicTarget (cols₀ t g).1 (cols₀ t g).2
  have hon := globalSpray_installed_material_cubic_submersive (IM := IM) ref π rad χ cols a.y a.normal
    a.energy a.plateau a.basisChange a.θ a.rank a.installed a.groups metric hm e a.tensorEntries
    (a.heldJet v) moving (hsm.differentiableAt (by simp)) hfix
  let matrices := fun z => markedShapeJetColumns j metric e ξ r Q (C z,dC z)
  let read := fun z g => physicalCubicTarget (matrices z g).1 (matrices z g).2
  have hmatch : (fun q => read (q,x)) =ᶠ[𝓝 0] (fun q => moving (splitGlobalReadings (sample q))) := by
    filter_upwards [he] with q hq
    funext g
    dsimp only [read,matrices,moving,cols₀,continuedVelocityColumns]
    rw [hq.1,hq.2] <;> rfl
  have hgeom := hs.self_of_nhds.1.continuousAt.tendsto.eventually hgeo
  have hsgood (g : Grp) : ∀ᶠ z in 𝓝 (0,x),
      0 < sign z.2 * mixedStressCovector j (ξ (C z) g) (ξ (C z) g) (stress z) := by
    have H := hgeo.self_of_nhds g
    have hξ := H.2.1.continuousAt.comp hs.self_of_nhds.1.continuousAt
    have hc : ContinuousAt (fun z : Raw × Z =>
        sign z.2 * mixedStressCovector j (ξ (C z) g) (ξ (C z) g) (stress z)) (0,x) :=
      (hsg.comp continuous_snd.continuousAt).mul
        ((((ambientMixedAngularPencil j).continuous.continuousAt.comp hξ).clm_apply hξ).clm_apply ht)
    apply hc.eventually (isOpen_Ioi.mem_nhds _)
    simpa only [Set.mem_Ioi,ht₀,hs₀,openedKernelGraph_self] using H.2.2.2.2.2.1
  obtain ⟨O,hO,hopen,hx⟩ := mem_nhds_iff.mp ((hs.and hgeom).and (eventually_all.2 hsgood))
  have hdiff (z) (hz : z ∈ O) : ContDiffAt ℝ ∞ read z := by
    apply contDiffAt_pi.mpr
    intro g
    obtain ⟨hC,hξ,hr,hQ,_⟩ := (hO hz).1.2 g
    exact markedShapeJetColumns_smooth j metric hm e ξ r Q C dC z g (hO hz).1.1.1 (hO hz).1.1.2 hC hξ hr hQ
  have hchain : fderiv ℝ (fun q : Raw => read (q,x)) 0 =
      (fderiv ℝ read (0,x)).comp (ContinuousLinearMap.inl ℝ Raw Z) := by
    have hslice : HasFDerivAt (fun q : Raw => (q,x)) (ContinuousLinearMap.inl ℝ Raw Z) (0 : Raw) := by
      with_unfolding_all exact hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Raw) x
    have hread : HasFDerivAt read (fderiv ℝ read (0,x)) ((0 : Raw),x) :=
      ((hdiff (0,x) hx).differentiableAt (by simp)).hasFDerivAt
    have H := HasFDerivAt.comp (𝕜 := ℝ) (f := fun q : Raw => (q,x)) (g := read)
      (f' := ContinuousLinearMap.inl ℝ Raw Z) (g' := fderiv ℝ read (0,x)) (0 : Raw) hread hslice
    with_unfolding_all exact H.fderiv
  have hsub : Function.Surjective (fderiv ℝ read (0,x)) := by
    intro t
    obtain ⟨q,hq⟩ := hon t
    change fderiv ℝ (fun q => moving (splitGlobalReadings (sample q))) 0 q = t at hq
    rw [← hmatch.fderiv_eq,hchain] at hq
    exact ⟨(q,0),hq⟩
  refine ⟨ξ,r,Q,O,hopen,hx,fun z hz => (hdiff z hz).contDiffWithinAt,hsub,?_⟩
  intro z hz g
  obtain ⟨hC,_,_,_,hd,_,hr,hQ,hind⟩ := (hO hz).1.2 g
  exact ⟨hC,hd,(hO hz).2 g,hr,hQ,hind⟩

/-- A successful group over the marked set uses the original shape jet at
the elected raw coefficient. Its two right rows and all 96 stresses are
those used in the Gram and the three reading forms. -/
def InstalledCubicSuccess (j : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ X) (shape : S →L[ℝ] F) (jet : X →L[ℝ] S →L[ℝ] F)
    (stress : S) (sign : ℝ) : Prop :=
  ∃ u : StrongDual ℝ X, ∃ b : Fin 2 → StrongDual ℝ X, ∃ Q : Fin 96 → S,
    let tab := fun i => fullShapeJetTableFor j metric e (shape,jet) u (b i) Q
    let U := columnsOfRealImag (tab 0).1 (tab 1).1
    let D := columnsOfRealImag (tab 0).2 (tab 1).2
    Function.Surjective shape ∧ finrank ℝ (mixedStressPencil j shape u).ker = 96 ∧
      0 < sign * mixedStressCovector j u u stress ∧ (∀ i, mixedStressPencil j shape u (b i) = 0) ∧
      (∀ k, Q k ∈ shape.ker ∧ ∀ v, mixedStressCovector j u v (Q k) = 0) ∧
      LinearIndependent ℝ b ∧ LinearIndependent ℝ Q ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j shape u)).comp (mixedStressRieszPencil j shape)) ∧
      9 ≤ ((phaseRowGram U D).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun k => physicalReadingForms U D k a)

/-- The original raw perturbation can be arbitrarily small. Compactness
reduces the possibly uncountable collection of nominated centers to
finitely many good open neighborhoods. Avoidance elects one coefficient
for every continuous mark and preserves the preceding null exclusion. -/
theorem elect_compact_reference_cubic_mark_rows
    (K : Set Z) (hK : IsCompact K) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ X)
    (center : ∀ x : K, ReferenceCubicMarkRows (IM := IM) n ref π rad χ cols j C dC x)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ dC z)
    (stress : Raw × Z → S) (sign : Z → ℝ)
    (hmark : ∀ x : K, ContinuousAt stress (0,(x:Z)) ∧ ContinuousAt sign (x:Z) ∧
      stress (0,(x:Z)) = ((center x).stress : S) ∧ sign (x:Z) = (center x).sign)
    (hdim : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧ ∀ z ∈ K,
      InstalledCubicSuccess j metric e (C (q,z)) (dC (q,z)) (stress (q,z)) (sign z) := by
  classical
  choose ξ r Q O ho hx hsm hsub hgeom using fun x : K =>
    (center x).exists_submersive_patch metric hm e (hs x) stress sign
      (hmark x).1 (hmark x).2.1 (hmark x).2.2.1 (hmark x).2.2.2
  let matrices := fun (x : K) (z : Raw × Z) => markedShapeJetColumns j metric e (ξ x) (r x) (Q x) (C z,dC z)
  let read := fun (x : K) (z : Raw × Z) g => physicalCubicTarget (matrices x z g).1 (matrices x z g).2
  let lift := coord.prodCongr (ContinuousLinearEquiv.refl ℝ Z)
  let W (x : K) : Set ((Fin m → ℝ) × Z) := (fun z : (Fin m → ℝ) × Z => lift z) ⁻¹' O x
  let f := fun x : K => read x ∘ (fun z : (Fin m → ℝ) × Z => lift z)
  have hW (x : K) : IsOpen (W x) := (ho x).preimage lift.continuous
  have hf (x : K) : ContDiffOn ℝ ∞ (f x) (W x) := (hsm x).comp lift.contDiff.contDiffOn (fun _ hz => hz)
  have hzero (x : Z) : lift (0,x) = (0,x) := Prod.ext (map_zero coord) rfl
  have hc (x : K) : (0,(x:Z)) ∈ W x := by change lift (0,(x:Z)) ∈ O x; rw [hzero]; exact hx x
  have hsub' (x : K) : Function.Surjective (fderiv ℝ (f x) (0,(x:Z))) := by
    have hL : lift (0,(x:Z)) ∈ O x := hc x
    have hA := ((hsm x).contDiffAt ((ho x).mem_nhds hL)).differentiableAt (by simp)
    have hD := (hA.hasFDerivAt.comp (0,(x:Z)) lift.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (f x) (0,(x:Z)) = _ at hD
    rw [hD,hzero]
    exact (hsub x).comp lift.surjective
  let good := fun x : K => interior {z ∈ W x | Function.Surjective (fderiv ℝ (f x) z)}
  have hgood (x : K) : (0,(x:Z)) ∈ good x := by
    have near : ∀ᶠ z in 𝓝 ((0 : Fin m → ℝ),(x:Z)), z ∈ W x := (hW x).mem_nhds (hc x)
    have onto : ∀ᶠ z in 𝓝 ((0 : Fin m → ℝ),(x:Z)), Function.Surjective (fderiv ℝ (f x) z) :=
      (((hf x).contDiffAt ((hW x).mem_nhds (hc x))).continuousAt_fderiv (by simp)).eventually
        (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds (hsub' x))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near,onto] with z hz hsurj
    exact ⟨hz,hsurj⟩
  let U := fun x : K => (fun y : Z => ((0 : Fin m → ℝ),y)) ⁻¹' good x
  have hU (x : K) : IsOpen (U x) := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have hcov : K ⊆ ⋃ x : K, U x := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hgood ⟨y,hy⟩⟩
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover U hU hcov
  have hcent (z : Z) (hz : z ∈ K) : ∃ i : s, ((0 : Fin m → ℝ),z) ∈ W i.val ∧
      Function.Surjective (fderiv ℝ (f i.val) ((0 : Fin m → ℝ),z)) := by
    obtain ⟨x,hx'⟩ := mem_iUnion.mp (hs' hz)
    obtain ⟨hxs,hy⟩ := mem_iUnion.mp hx'
    let point : (Fin m → ℝ) × Z := (0,z)
    let admissible : Set ((Fin m → ℝ) × Z) := {w ∈ W x | Function.Surjective (fderiv ℝ (f x) w)}
    have inside : point ∈ interior admissible := hy
    have included : interior admissible ⊆ admissible := interior_subset
    exact ⟨⟨x,hxs⟩,included inside⟩
  have hn : coord ⁻¹' Metric.ball (0:Raw) ε ∈ 𝓝 0 :=
    coord.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds 0 hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨p,hp,hpr,hall⟩ := elect_common_compact_material_cubic K hK (fun i : s => W i.val)
    (fun i => hW i.val) (fun i z g => (matrices i.val (lift z) g).1) (fun i z g => (matrices i.val (lift z) g).2)
    (fun i => hf i.val) hcent (by simpa only [Fintype.card_fin] using hdim) prior hprior δ hδ
  refine ⟨coord p,hball hp,by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hpr,?_⟩
  intro z hz
  obtain ⟨i,hi,g,hg,hR⟩ := hall z hz
  obtain ⟨hc',hd,hsg,hr,hQ,hiR,hiQ,_,ht⟩ := hgeom i.val (lift (p,z)) hi g
  exact ⟨ξ i.val (C (coord p,z)) g,r i.val (C (coord p,z)) g,Q i.val (C (coord p,z)) g,
    hc',hd,hsg,hr,hQ,hiR,hiQ,ht,hg,hR⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.ReferenceCubicMarkRows.exists_submersive_patch

#print axioms CriticalEmbedding.SignedPencils.P04.elect_compact_reference_cubic_mark_rows
