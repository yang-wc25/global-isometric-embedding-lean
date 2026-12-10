import CriticalEmbedding.Coefficients.NativeFundedAxisPrices
import Mathlib.Analysis.InnerProductSpace.Adjoint
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Coefficients.NativeCriticalCompleteShapeFrame

/-! Select the full normal seeds of one actual horizontal graph on
the finite, previously fixed polar covering. The same columns serve
as initial data for the normalized pulses in the critical target. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.DonorGramJets Installation.ElectedHarmonics Endpoint Stress NativeStress
  Incidence Incidence.FundedInventory Incidence.ActualCopies DenseFundedCharacters
  Convergence Convergence.Smoothing Reference GlobalEmbedding.NormalPolar DenseRewrittenFunding Incidence.FundedGraph
  Incidence.MasterGroup Incidence.OldRows Incidence.SharpBaseline Incidence.OldClassification
  Incidence.FundedBaseline Incidence.PhysicalRegister Incidence.DetectorElection Continuation
  CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Amb" => ReferenceAmbient n
local notation "Tgt" => CriticalEmbedding.E (criticalDim n)
local notation "H" => (n-2)*(n-1)/2
local notation "Rest" => Fin ((2*n-1)-n)

/-- The patch is determined by the original reference alone. -/
def referencePolarPatch (f : M→Amb) (a : M) : Set M :=
  {x | ‖(normalSpace (I:=IM) f x).starProjection-(normalSpace (I:=IM) f a).starProjection‖<1}

theorem exists_reference_polar_chart_cover {f : M→Amb}
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) {m : ℕ} (U : PrefixChartCollars atlas m) :
    Nonempty (FundedPolarChartCover atlas U (referencePolarPatch f)) := by
  apply exists_funded_polar_chart_cover
  · intro a
    exact isOpen_lt (((smooth_immersion_normal_projection (I:=IM) f hf hi).continuous.sub continuous_const).norm)
      continuous_const
  · intro x
    exact ⟨x,by simp [referencePolarPatch]⟩

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n→M→ℝ)
  (θ : Fin 2→M→ℝ) (ds σ : RetainedSite n («D».beforePulse+1)→M→ℝ) (ε strength : ℝ)
  (weight : Fin 4→M→ℝ) {f : M→(ReferenceAmbient n)} (weak : Fin 4→M→(ReferenceAmbient n))
  (fields : ReferencePulseFields (f:=f) weight weak)
  (u : M→(ReferenceAmbient n)) (height : M→CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (h₇ : 7≤n)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) ∞ u) (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (hi : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) u x)) (door : ProjectionDoor (n:=n) f u)

private theorem polar_height_smooth (A : M → CriticalEmbedding.E H)
    (hA : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E H) ∞ A) :
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞
      (HistoryCoordinates.inventoryHeight «D» A) :=
  (HistoryCoordinates.blockIndexIsometry
    (HistoryCoordinates.inventory_height_count «D»).symm).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hA

private def polar_horizontal_value
    (_hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u)
    (_hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E H) ∞ height)
    (x : M) (v : normalSpace (I:=IM) f x) :=
  graphSplitReader (actualGraphSlope u (HistoryCoordinates.inventoryHeight «D» height) s hi x)
    (horizontalPolarReader f u door x)
    (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),v))

local notation "data₁" => strengthRecipe
  (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
  (fun i => donorFraction σ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc i))
  strength
local notation "hh₁" => polar_height_smooth «D» height hh
local notation "hgt" => HistoryCoordinates.inventoryHeight «D» height
local notation "old" => referenceGraph u hgt s
local notation "physical" => criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
local notation "weakMem" => fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x
local notation "oldCols" => actualGraphColumns data₁ f u hgt s hi door weak weakMem
local notation "crit" => criticalHistoryColumns «D» h₇ oldCols
local notation "refRead" => polar_horizontal_value «D» u height s hi door hu hh
local notation "Nrm" => normalSpace (I:=IM) f

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  {q : ℕ} (names : Fin q≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))

/-- Retain both realizations of the same normal basis. The comparison
with the original reference basis is later used to identify payer rows. -/
structure OriginalPolarSeeds where
  basis : ∀ a x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x
  original : ∀ a x : M,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) old x
  critical : ∀ a x : M,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) physical x
  original_columns : ∀ a,recipeInitialColumns names old (original a) (oldCols).weak=oldCols
  horizontal_read : ∀ a x (i : Rest),
    (original a x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr i))))).val =
      refRead x (basis a x ((EuclideanSpace.basisFun Rest ℝ) i))
  critical_columns : ∀ a,recipeInitialColumns names physical (critical a) (crit).weak=crit
  critical_read : ∀ a x y,(critical a x y).val=HistoryCoordinates.inventoryGraphCoordinates «D» h₇ (original a x y).val
  regular : ∀ a i,ContMDiffOn IM 𝓘(ℝ,Tgt) ∞
    (fun x => (critical a x ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val)
    (referencePolarPatch f (rooms.frame a))

theorem exists_original_polar_seeds (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    Nonempty (OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
      u height s h₇ hu hh hi door rooms names) := by
  classical
  have oldAt (a : M) := (elected_smooth_graph_seed («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (θ:=θ) (ds:=ds) (σ:=σ) (ε:=ε) (strength:=strength) (weight:=weight) (weak:=weak)
    (u:=u) (height:=hgt) (h₀:=s) (hu:=hu) (hh:=hh₁) (hi:=hi) (door:=door)
    (hw:=weakMem) (hw₁:=fun i x => (fields.2.1 i x).2) (hunit:=fields.2.2.2.2.1)
    names hf hiRef (rooms.frame a)).2.2
  choose B S bank horizontal smooth using oldAt
  have transport (a : M) := critical_complete_seed «D» h₇ names u height s oldCols
    (referencePolarPatch f (rooms.frame a)) (S a) (bank a) (smooth a)
  choose T finalBank value regular using transport
  exact ⟨⟨B,S,T,bank,horizontal,finalBank,value,regular⟩⟩

private theorem recover_packet_horizontal
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (N : Submodule ℝ V) (J : N →ₗᵢ[ℝ] W) (A : V →L[ℝ] W)
    (hA : ∀ u, A u = J (N.orthogonalProjectionOnto u)) (v : N) :
    ContinuousLinearMap.adjoint A (J v) = (v : V) := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,hA,J.inner_map_map]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := N) v u

private def packetAdjoint
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => ContinuousLinearMap.adjoint A
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := by
      intro c A
      change ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A
      rw [map_smulₛₗ] <;> simp }

/-- Recover the embedded reference basis from the elected critical columns
through the adjoint of the polar transport restricted to the original normal
space. This applies to every existing realization of the original seed. -/
theorem OriginalPolarSeeds.basis_regular
    (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
      u height s h₇ hu hh hi door rooms names)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (a : M) :
    ContMDiffOn IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] Amb) ∞
      (fun x => (Nrm x).subtypeL.comp (seeds.basis a x).toContinuousLinearEquiv.toContinuousLinearMap)
      (referencePolarPatch f (rooms.frame a)) := by
  classical
  let patch := referencePolarPatch f (rooms.frame a)
  let newN (x : M) := normalSpace (I:=IM) u x
  let oldNormal := fun x => normalSpace (I:=IM) f x
  let left := (HistoryCoordinates.inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (graphLeft (2*n-1) («D».beforePulse+1))
  let polar (x : M) := actualPolarOperator (newN x).starProjection (oldNormal x).starProjection
  let A (x : M) : ReferenceAmbient n →L[ℝ] Tgt := left.toContinuousLinearMap.comp (polar x)
  have hpol : ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n →L[ℝ] ReferenceAmbient n) ∞ polar patch :=
    contMDiffOn_actualPolarOperator IM _ _ patch
      (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) f href hiRef).contMDiffOn (fun x _ => door x)
  have hA : ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n →L[ℝ] Tgt) ∞ A patch :=
    contMDiffOn_const.clm_comp hpol
  have col (j : Rest) :
      ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n) ∞
        (fun x => (seeds.basis a x (EuclideanSpace.basisFun Rest ℝ j)).val) patch := by
    let Aj := packetAdjoint (V := ReferenceAmbient n) (W := Tgt)
    have h := (Aj.contMDiff.comp_contMDiffOn hA).clm_apply (seeds.regular a (names.symm (.inr (.inr j))))
    apply h.congr
    intro x hx'
    let J : oldNormal x →ₗᵢ[ℝ] Tgt := left.comp ((newN x).subtypeₗᵢ.comp
      (actualNormalPolarEquiv (newN x) (oldNormal x) (door x)).toLinearIsometry)
    have form (v : ReferenceAmbient n) : A x v = J ((oldNormal x).orthogonalProjectionOnto v) := by
      change left (actualPolarOperator (newN x).starProjection (oldNormal x).starProjection v) = _
      rw [← actualNormalPolarEquiv_operator (newN x) (oldNormal x) (door x)] <;> rfl
    rw [seeds.critical_read,seeds.horizontal_read,polar_horizontal_value,graphSplitReader_parts,map_zero,zero_add]
    exact (recover_packet_horizontal (oldNormal x) J (A x) form (seeds.basis a x (EuclideanSpace.basisFun Rest ℝ j))).symm
  let B (x : M) : CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n :=
    (oldNormal x).subtypeL.comp (seeds.basis a x).toContinuousLinearEquiv.toContinuousLinearMap
  let c : (CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n) ≃L[ℝ]
      (Rest → ReferenceAmbient n) :=
    ((EuclideanSpace.equiv Rest ℝ).arrowCongr
      (ContinuousLinearEquiv.refl ℝ (ReferenceAmbient n))).trans
        (ContinuousLinearEquiv.piRing Rest)
  have hc : ContMDiffOn IM 𝓘(ℝ,Rest → ReferenceAmbient n) ∞ (fun x => c (B x)) patch := by
    apply contMDiffOn_pi_module_iff.mpr
    intro j
    change ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n) ∞
      (fun x => (seeds.basis a x (EuclideanSpace.single j (1:ℝ))).val) patch
    simpa only [EuclideanSpace.basisFun_apply] using col j
  have hB := c.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hc
  change ContMDiffOn IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n) ∞
    (fun x => c.symm (c (B x))) patch at hB
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hB

/-- Smooth material coordinates of the very basis used by the elected
polar seed on the original undilated chart. -/
theorem OriginalPolarSeeds.basis_chart_smoothAt
    (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
      u height s h₇ hu hh hi door rooms names)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (a c : M) (v : X) (hv : v∈(extChartAt IM c).target)
    (hp : (extChartAt IM c).symm v∈referencePolarPatch f (rooms.frame a)) :
    ContDiffAt ℝ ∞ (fun z : X =>
      let x := (extChartAt IM c).symm z
      (Nrm x).subtypeL.comp (seeds.basis a x).toContinuousLinearEquiv.toContinuousLinearMap) v := by
  have opened : IsOpen (referencePolarPatch f (rooms.frame a)) :=
    isOpen_lt (((smooth_immersion_normal_projection (I:=IM) f href hiRef).continuous.sub
      continuous_const).norm) continuous_const
  have hB := (OriginalPolarSeeds.basis_regular «D» raw z m ρ θ ds σ ε strength weight weak fields
    u height s h₇ hu hh hi door rooms names seeds href hiRef a).contMDiffAt (opened.mem_nhds hp)
  have hc := (contMDiffOn_extChartAt_symm (I:=IM) (n:=∞) c).contMDiffAt
    ((isOpen_extChartAt_target (I:=IM) c).mem_nhds hv)
  exact (hB.comp v hc).contDiffAt

/-- The embedded basis of the elected material seed is differentiable in the
actual translated and rescaled chart throughout its polar room. -/
theorem OriginalPolarSeeds.scaled_basis_differentiableAt
    (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
      u height s h₇ hu hh hi door rooms names)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (a c : M) (center : X) (scale : ℝ) (y : X)
    (hy : center+scale • y ∈ (extChartAt IM c).target)
    (hp : (extChartAt IM c).symm (center+scale • y) ∈ referencePolarPatch f (rooms.frame a)) :
    DifferentiableAt ℝ (fun v : X =>
      let x := (extChartAt IM c).symm (center+scale • v)
      (Nrm x).subtypeL.comp (seeds.basis a x).toContinuousLinearEquiv.toContinuousLinearMap) y := by
  have hB := OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields
    u height s h₇ hu hh hi door rooms names seeds href hiRef a c (center+scale • y) hy hp
  have affine : DifferentiableAt ℝ (fun v : X => center+scale • v) y := by fun_prop
  exact (hB.differentiableAt (by simp)).comp y affine

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
