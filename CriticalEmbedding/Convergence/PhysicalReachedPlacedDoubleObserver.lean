import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalReachedLiveDouble

/-! The observed symbol for the original signed grid, including the quiet open
collar. No phase continuation outside its owner's body is ever differentiated. -/
noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
local notation "Pos" => {u:ℝ // 0<u}

variable {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F idx:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype idx] [DecidableEq idx]

theorem placed_double_quiet (P:QuarticModeField n M) (F:M→Y)
    (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ F) (σ δ lambda₀:ℝ) (nz:σ≠0) (clock:lambda₀≠0)
    (ob:OpenPartialHomeomorph M X) (z a b:X) (k:ℕ)
    (carrierObs principal:X→ℂ) (unit:∀y,carrierObs y≠0)
    (off:∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport P.realField ∧ principal y=0) :
    Nonempty (QuarticModeGerm P F ob a b z k σ δ lambda₀ 0 carrierObs principal) := by
  apply QuarticModeGerm.of_strain_defect P F smooth ob a b z k σ δ lambda₀ 0 carrierObs principal nz clock unit
  have eq:(fun y ↦ quarticPacketComponent ob a b (linearStrain (I:=IM) σ F P.realField) y -
      (carrierObs y*principal y).re) =ᶠ[𝓝 z] fun _ ↦ (0:ℝ):=by
    filter_upwards [off] with y h
    rw [h.2,mul_zero,Complex.zero_re,sub_zero]
    have curve:=quarticMetricPath_off_support F P.realField (ob.symm y) h.1
      (inverseChartTangent ob y a) (inverseChartTangent ob y b)
    rw [deriv_actual_metric_path F P.realField smooth P.realSmooth] at curve
    change σ⁻¹*metricCrossTerm (I:=IM) F P.realField (ob.symm y)
      (inverseChartTangent ob y a) (inverseChartTangent ob y b)=0
    rw [curve,mul_zero]
  refine ⟨univ,isOpen_univ,mem_univ _,?_,?_⟩
  · exact ((show ContDiffAt ℝ k (fun _ : X ↦ (0:ℝ)) z from contDiffAt_const).congr_of_eventuallyEq eq).contDiffWithinAt
  · rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z),(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

theorem placed_double_observer (tensor:S ≃ₗ[ℝ] SymmetricSquare X)
    (site:MixedPhysicalSite Key idx n M) (phase:Key→M→ℝ) (wave:Key→ℝ)
    (U:MixedPhysicalWeight Key n M) (named:∀i,U.label i=Finsupp.single (.inl i.val) 1)
    (a:Fin U.weight.count) («D»:MixedIntegerWord Key idx S F n q)
    (dbl:«D».label=Finsupp.single (.inl a.val) 2)
    (μ:X→ℝ) (Z:Set X) (out:QuarticModeField n M) (lambda₀:ℝ) (clock:lambda₀≠0)
    (g:ℕ) (cost:ℝ) :
    let L:=site.withMaterialPhases phase wave
    let e:=site.chart «D».source
    let s:=Finsupp.single (Sum.inl a.val:Key) (2:ℤ)
    let rows:=(«D».withFoldedSource tensor L U U U 0 μ).forcing
    let carrier:=materialIntegerPhase s (L.phase «D».source) (L.wavelength «D».source)
    ∀(cover:MixedPrimaryCover L U), «D».source=cover.source a →
    cover.body a ⊆ Z → Z⊆e.target → e.symm '' Z ⊆ site.window «D».source →
    tsupport out.realField ⊆ e.symm '' Z →
    let T:=site.transition g
    let δ:=site.δ
    let fee:=fun k:ℕ ↦ packetTransportPrice T k*((max 1 (δ/lambda₀))^k*cost)
    (∀(ob:OpenPartialHomeomorph M X) (z:X), ob∈maximalAtlas IM ∞ M →
      z∈ob.target → ob.symm z∈e.source → e (ob.symm z)∈Z →
      ∀k:ℕ,k≤g → ∀u v:X, ∀ carrierObs principal:X→ℂ, (∀y,carrierObs y≠0) →
        let back:=(e:M→X) ∘ (ob.symm:X→M)
        (∀l,1≤l→l≤k+1→‖iteratedFDeriv ℝ l back z‖≤T^l) →
        (∀ᶠ y in 𝓝 z, let p:=tensor.symm (symmetricSquareProduct X (fderiv ℝ back y u) (fderiv ℝ back y v))
          carrierObs y=carrier (back y) ∧ principal y=(rows.1 (back y) p:ℂ)+Complex.I*(rows.2 (back y) p:ℂ)) →
        Nonempty (QuarticModeGerm out site.reference ob u v z k site.σ δ lambda₀
          (fee k*(‖u‖*‖v‖)) carrierObs principal)) →
    ∀b z,z∈site.obs b → ∀k:ℕ,k≤g → ∀u v:X,
      let ob:=site.chart b
      let carrierObs:=materialIntegerPhase s (L.phase b) (L.wavelength b)
      let principal:=observedIntegerPrincipal e ob e.target (integerReturnPrincipal tensor rows) u v
      let active:=tsupport out.realField ∪ e.symm '' cover.body a
      Nonempty (QuarticModeGerm out site.reference ob u v z k site.σ δ lambda₀
        ((if ob.symm z ∈ active then fee k else 0)*(‖u‖*‖v‖)) carrierObs principal) := by
  classical
  intro L e s rows carrier cover owner body within₀ window supported T δ fee read b z hz k hk u v ob carrierObs principal active
  have target:z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have unit (y:X):carrierObs y≠0 := norm_ne_zero_iff.mp
    ((materialIntegerPhase_unit s (L.phase b) (L.wavelength b) y).trans_ne one_ne_zero)
  by_cases live:ob.symm z∈active
  · rw [if_pos live]
    have here:ob.symm z∈e.symm '' Z:=live.elim (fun h ↦ supported h) (fun h ↦ image_mono body h)
    have visible:=window here
    have hc:ob.symm z∈e.source:=site.inside «D».source visible
    have inside:e (ob.symm z)∈Z:=by
      obtain ⟨x,hx,back⟩:=here
      rw [←back,e.right_inv (within₀ hx)]
      exact hx
    have ho:ob∈maximalAtlas IM ∞ M:=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    refine read ob z ho target hc inside k hk u v carrierObs principal unit ?_ ?_
    · have tr:=site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g
      exact fun l hl lk ↦ tr.2 site.center site.scale site.smallScale «D».source b z hz visible l hl (by omega)
    · filter_upwards [(ob.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨target,hc⟩] with y hy
      have hit:ob.symm y∈e.source:=hy.2
      have hy':y∈integerModeSolveOverlap e ob e.target:=⟨hy,e.map_source hit⟩
      constructor
      · change (∏ l ∈ s.support, Complex.exp (Complex.I*
          ((phase l (ob.symm y)/wave l : ℝ):ℂ))^(s l)) =
          ∏ l ∈ s.support, Complex.exp (Complex.I*
            ((phase l (e.symm (e (ob.symm y)))/wave l : ℝ):ℂ))^(s l)
        rw [e.left_inv hit]
      · simp only [principal,observedIntegerPrincipal,if_pos hy'] <;> rfl
  · rw [if_neg live,zero_mul]
    refine placed_double_quiet out site.reference site.smooth site.σ δ lambda₀
      (mul_ne_zero site.scale.property.ne' site.slope_ne) clock ob z u v k carrierObs principal unit ?_
    have closed:IsClosed active:=by
      have coverClosed:IsClosed (e.symm '' cover.body a):=by
        change IsClosed ((site.chart «D».source).symm '' cover.body a)
        rw [owner]
        exact cover.closed a
      exact (isClosed_tsupport _).union coverClosed
    filter_upwards [(ob.isOpen_inter_preimage_symm closed.isOpen_compl).mem_nhds
      ⟨target,live⟩] with y hy
    have off:ob.symm y∉active:=hy.2
    refine ⟨fun h ↦ off (.inl h),?_⟩
    by_cases meet:y∈integerModeSolveOverlap e ob e.target
    · let x:=e (ob.symm y)
      have here:x∈e.target:=meet.2
      have back:e.symm x=ob.symm y:=e.left_inv meet.1.2
      have quiet:¬(rows.1 x≠0 ∨ rows.2 x≠0):=by
        intro positive
        let query:={«D» with domain:=e.target}
        let P:=query.withFoldedSource tensor L U U U 0 μ
        have member:x∈P.body:=by
          change x∈closure {t | t∈query.domain ∧ (P.forcing.1 t≠0 ∨ P.forcing.2 t≠0)}
          exact subset_closure ⟨here,positive⟩
        have letter:Sum.inl a.val∈query.label.support:=by simp [query,dbl]
        have visible:=Endpoint.folded_primary_body_in_registered_support
          tensor site query phase wave U μ named Subset.rfl cover x member here a letter
        change e.symm x∈(site.chart (cover.source a)).symm '' cover.body a at visible
        rw [←owner,back] at visible
        exact off (.inr visible)
      obtain ⟨re,im⟩:=not_or.mp quiet
      have r:rows.1 x=0:=not_not.mp re
      have i:rows.2 x=0:=not_not.mp im
      simp only [principal,observedIntegerPrincipal,if_pos meet]
      change integerReturnPrincipal tensor rows _ _ x=0
      simp [integerReturnPrincipal,r,i]
    · simp [principal,observedIntegerPrincipal,meet]

#print axioms placed_double_quiet
#print axioms placed_double_observer
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
