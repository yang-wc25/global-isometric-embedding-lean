import CriticalEmbedding.Convergence.PhysicalReachedPlacedDoubleObserver

/-! Install the actual assigned double in its grid, even for the negative
orientation; the signed physical read and the returned field are the same. -/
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

theorem placed_double_ready {Cut:Type*} [Fintype Cut] (tensor:S ≃ₗ[ℝ] SymmetricSquare X)
    (site:MixedPhysicalSite Key idx n M) (phase:Key→M→ℝ) (wave:Key→ℝ)
    (U:MixedPhysicalWeight Key n M) (named:∀i,U.label i=Finsupp.single (.inl i.val) 1)
    (a:Fin U.weight.count) («D»:MixedIntegerWord Key idx S F n q)
    (dbl:«D».label=Finsupp.single (.inl a.val) 2)
    (μ:X→ℝ) (Z:Set X) (out:QuarticModeField n M) (lambda₀:ℝ) (clock:lambda₀≠0)
    (m:ℕ) (cost value:ℝ) :
    let L:=site.withMaterialPhases phase wave
    let g:=m+2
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
    (∀ b z,z∈site.obs b →
      NativePacketBound (site.chart b) z g δ out.realField
        (if (site.chart b).symm z∈tsupport out.realField then value else 0)) →
    ∀ (G:RegisteredGridSpectrum L U U U 0 Cut) (t:Fin G.count),
      (mixedGridLabel G.labels t=s ∨ mixedGridLabel G.labels t= -s) →
      (∀ y∈cover.body a, μ y=G.partition (mixedGridCell G.labels t) (e.symm y)) →
    ∀ old:QuarticComponentData n idx G.count,
      let active:=tsupport out.realField ∪ e.symm '' cover.body a
      ∃ data:QuarticComponentData n idx G.count,
        G.reads data t ∧ data.ModeReady site.chart site.obs site.reference site.σ δ m t out ∧
        data.meanValue=old.meanValue ∧ data.meanError=old.meanError ∧ data.wavelength t=lambda₀ ∧
        (∀ b,data.carrier b t=materialIntegerPhase s (L.phase b) (L.wavelength b) ∧
          data.principal b t=observedIntegerPrincipal e (site.chart b) e.target (integerReturnPrincipal tensor rows)) ∧
        (∀ b z,data.packetValue b z t=if (site.chart b).symm z∈tsupport out.realField then value else 0) ∧
        (∀ b z k,data.packetError b z k t=if (site.chart b).symm z∈active then fee k else 0) ∧
        (∀ l,l≠t → data.wavelength l=old.wavelength l ∧
          (∀b,data.carrier b l=old.carrier b l ∧ data.principal b l=old.principal b l ∧
            ∀ z,data.packetValue b z l=old.packetValue b z l ∧
            ∀ k,data.packetError b z k l=old.packetError b z k l) ∧
          (G.reads data l ↔ G.reads old l) ∧
          ∀ P:QuarticModeField n M,
            data.ModeReady site.chart site.obs site.reference site.σ δ m l P ↔
            old.ModeReady site.chart site.obs site.reference site.σ δ m l P) := by
  classical
  intro L g e s rows carrier cover owner body within₀ window supported T δ fee read move G t orient paid old active
  let principal:=fun b ↦ observedIntegerPrincipal e (site.chart b) e.target
    (integerReturnPrincipal tensor rows)
  let carrierObs:=fun b ↦ materialIntegerPhase s (L.phase b) (L.wavelength b)
  let data:QuarticComponentData n idx G.count :=
    {old with
      wavelength:=fun l ↦ if l=t then lambda₀ else old.wavelength l
      carrier:=fun b l ↦ if l=t then carrierObs b else old.carrier b l
      principal:=fun b l ↦ if l=t then principal b else old.principal b l
      packetValue:=fun b z l ↦ if l=t then
        (if (site.chart b).symm z∈tsupport out.realField then value else 0) else old.packetValue b z l
      packetError:=fun b z k l ↦ if l=t then
        (if (site.chart b).symm z∈active then fee k else 0) else old.packetError b z k l}
  refine ⟨data,?_,?_,rfl,rfl,if_pos rfl,fun _ ↦ ⟨if_pos rfl,if_pos rfl⟩,fun _ _ ↦ if_pos rfl,fun _ _ _ ↦ if_pos rfl,?_⟩
  · intro b z hz u v
    have raw: (observedIntegerCarrier e (site.chart b) e.target carrier z * principal b u v z).re =
        (G.entry t b z u v + G.entry t b z v u)/2 := by
      have realBody:cover.body a ⊆ (site.chart (cover.source a)).target ∩ e.target:=by
        rw [←owner]
        exact fun _ h ↦ ⟨within₀ (body h),within₀ (body h)⟩
      have exactMask:∀ y∈cover.body a, μ y=G.partition (mixedGridCell G.labels t) ((site.chart (cover.source a)).symm y):=by
        rw [←owner]; exact paid
      have actual:=RegisteredGridSpectrum.quadratic_double_principal site phase wave G cover named t a
        tensor e.target μ orient realBody exactMask b z hz u v
      let own:=site.chart (cover.source a)
      have sameE:e=own:=congrArg site.chart owner
      have sameRow:rows=quarticFoldedSourceRows tensor
          (U.carriers (L.phase (cover.source a)) (L.wavelength (cover.source a)))
          (U.carriers (L.phase (cover.source a)) (L.wavelength (cover.source a)))
          (U.carriers (L.phase (cover.source a)) (L.wavelength (cover.source a)))
          own own s 0 μ := by
        unfold own
        rw [← owner]
        simp only [rows,MixedIntegerWord.withFoldedSource,dbl]
        <;> rfl
      have sameCarrier:carrier=materialIntegerPhase s (L.phase (cover.source a)) (L.wavelength (cover.source a)):=by
        unfold carrier
        rw [owner]
      unfold principal
      rw [sameRow,sameCarrier,sameE]
      rw [sameE] at actual
      exact actual
    simp only [data,if_pos rfl,if_true]
    refine Eq.trans ?_ raw
    let ob:=site.chart b
    by_cases meet:z∈integerModeSolveOverlap e ob e.target
    · have hit:ob.symm z∈e.source:=meet.1.2
      have align:carrierObs b z=carrier (e (ob.symm z)):=by
        change (∏ l ∈ s.support, Complex.exp (Complex.I*
          ((phase l (ob.symm z)/wave l : ℝ):ℂ))^(s l)) =
          ∏ l ∈ s.support, Complex.exp (Complex.I*
            ((phase l (e.symm (e (ob.symm z)))/wave l : ℝ):ℂ))^(s l)
        rw [e.left_inv hit]
      change _=(observedIntegerCarrier e ob e.target carrier z*principal b u v z).re
      simp only [observedIntegerCarrier,if_pos meet,align] <;> rfl
    · have quiet:principal b u v z=0:=by
        change observedIntegerPrincipal e ob e.target _ _ _ z=0
        simp [observedIntegerPrincipal,meet]
      rw [quiet,mul_zero,mul_zero]
  · intro b z hz
    refine ⟨?_,?_⟩
    · simp only [data,if_pos rfl,if_true]
      exact move b z hz
    · intro k hk u v
      simp only [data,if_pos rfl,if_true]
      exact placed_double_observer tensor site phase wave U named a «D» dbl μ Z out lambda₀ clock g cost
        cover owner body within₀ window supported read b z hz k (hk.trans (Nat.le_add_right _ _)) u v
  · intro l ne
    simp [data,ne,QuarticComponentData.ModeReady,RegisteredGridSpectrum.reads]

#print axioms placed_double_ready
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
