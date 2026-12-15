import CriticalEmbedding.Convergence.PhysicalReachedPlacedDoubleObserver
import CriticalEmbedding.Convergence.PhysicalAppendedPrincipal

/-! Place the *secondary* doubled carrier in the actual fourth grid.
Only the local observer is viewed through the swapped alphabet.
The forcing is still taken from the joint U, V⊕W, Z⊕C table, and neither
a global fourth-mode census nor a fake uses-source tag for W is needed. -/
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
local notation "Pos" => {u:ℝ // 0<u}
open CriticalEmbedding.Convergence.FreshRegister

variable {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F idx:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype idx] [DecidableEq idx]


private theorem relayed_double_character (site : MixedPhysicalSite Key idx n M)
    (k : ℕ) (b : idx) :
    materialIntegerPhase (Finsupp.single (.inr k : Key) 2) (site.phase b) (site.wavelength b) =
    materialIntegerPhase (Finsupp.single (.inl k : Key) 2)
      ((relayed site).phase b) ((relayed site).wavelength b) := by
  let swap : Key ↪ Key := (Equiv.sumComm ℕ ℕ).toEmbedding
  have mapLabel : (Finsupp.single (.inr k : Key) (2:ℤ)) =
      (Finsupp.single (.inl k : Key) 2).embDomain swap := by simp [swap]
  funext x
  rw [mapLabel]
  unfold materialIntegerPhase
  rw [Finsupp.prod_embDomain] <;> rfl

local notation "Weight" => MixedPhysicalWeight Key n M

theorem appended_selected_ready {Cut:Type*} [Fintype Cut] (tensor:S ≃ₗ[ℝ] SymmetricSquare X)
    (site:MixedPhysicalSite Key idx n M) (phase:Key→M→ℝ) (wave:Key→ℝ)
    {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (pack : ∀ i, Fin (points i) → angle i → FixedGaussianMaterial site)
    (jac α : ∀ i, Fin (points i) → ℝ) (power : ℝ)
    (bill : ∀ i, Fin (points i) → angle i → ℝ) (width : ℝ)
    (U V Z₀ C : Weight)
    (first : ∀ i b, U.label i (.inr b) = 0)
    (second : ∀ i b, V.label i (.inr b) = 0)
    (third : ∀ i b, Z₀.label i (.inr b) = 0)
    («D»:MixedIntegerWord Key idx S F n q)
    (μ:X→ℝ) (Z:Set X) (out:QuarticModeField n M) (wave₀:ℝ) (clock:wave₀≠0)
    (m:ℕ) (cost value:ℝ) :
    let L:=site.withMaterialPhases phase wave
    let charge:=fun i t θ => power*bill i t θ
    let A:=selectedSiteRegister atoms pack jac α charge width
    let W:=secondary A
    L.uses C (L.forcing U W U 1) →
    ∀ a:Fin A.weight.count,
    let B:=selectedSiteMaterial atoms pack α a
    let g:=m+2
    let e:=site.chart «D».source
    let s:=Finsupp.single (Sum.inr a.val:Key) (2:ℤ)
    let rows:=(«D».withFoldedSource tensor L U (V.appendModes W) (Z₀.appendModes C) 2 μ).forcing
    let carrier:=materialIntegerPhase s (L.phase «D».source) (L.wavelength «D».source)
    «D».label=s → «D».source=B.source →
    B.body ⊆ Z → Z⊆e.target → e.symm '' Z ⊆ site.window «D».source →
    tsupport out.realField ⊆ e.symm '' Z →
    let T:=site.transition g
    let δ:=site.δ
    let fee:=fun k:ℕ ↦ packetTransportPrice T k*((max 1 (δ/wave₀))^k*cost)
    (∀(ob:OpenPartialHomeomorph M X) (z:X), ob∈maximalAtlas IM ∞ M →
      z∈ob.target → ob.symm z∈e.source → e (ob.symm z)∈Z →
      ∀k:ℕ,k≤g → ∀u v:X, ∀ carrierObs principal:X→ℂ, (∀y,carrierObs y≠0) →
        let back:=(e:M→X) ∘ (ob.symm:X→M)
        (∀l,1≤l→l≤k+1→‖iteratedFDeriv ℝ l back z‖≤T^l) →
        (∀ᶠ y in 𝓝 z, let p:=tensor.symm (symmetricSquareProduct X (fderiv ℝ back y u) (fderiv ℝ back y v))
          carrierObs y=carrier (back y) ∧ principal y=(rows.1 (back y) p:ℂ)+Complex.I*(rows.2 (back y) p:ℂ)) →
        Nonempty (QuarticModeGerm out site.reference ob u v z k site.σ δ wave₀
          (fee k*(‖u‖*‖v‖)) carrierObs principal)) →
    (∀ b z,z∈site.obs b →
      NativePacketBound (site.chart b) z g δ out.realField
        (if (site.chart b).symm z∈tsupport out.realField then value else 0)) →
    ∀ (G:RegisteredGridSpectrum L U (V.appendModes W) (Z₀.appendModes C) 2 Cut) (t:Fin G.count),
      (mixedGridLabel G.labels t=s ∨ mixedGridLabel G.labels t= -s) →
      (∀ y∈B.body, μ y=G.partition (mixedGridCell G.labels t) (e.symm y)) →
    ∀ old:QuarticComponentData n idx G.count,
      let active:=tsupport out.realField ∪ e.symm '' B.body
      ∃ data:QuarticComponentData n idx G.count,
        G.reads data t ∧ data.ModeReady site.chart site.obs site.reference site.σ δ m t out ∧
        data.meanValue=old.meanValue ∧ data.meanError=old.meanError ∧ data.wavelength t=wave₀ ∧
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
  intro L charge A W uses a B g e s rows carrier dbl owner body within₀ window supported T δ fee read move G t orient paid old active
  let principal:=fun b ↦ observedIntegerPrincipal e (site.chart b) e.target
    (integerReturnPrincipal tensor rows)
  let carrierObs:=fun b ↦ materialIntegerPhase s (L.phase b) (L.wavelength b)
  let data:QuarticComponentData n idx G.count :=
    {old with
      wavelength:=fun l ↦ if l=t then wave₀ else old.wavelength l
      carrier:=fun b l ↦ if l=t then carrierObs b else old.carrier b l
      principal:=fun b l ↦ if l=t then principal b else old.principal b l
      packetValue:=fun b z l ↦ if l=t then
        (if (site.chart b).symm z∈tsupport out.realField then value else 0) else old.packetValue b z l
      packetError:=fun b z k l ↦ if l=t then
        (if (site.chart b).symm z∈active then fee k else 0) else old.packetError b z k l}
  refine ⟨data,?_,?_,rfl,rfl,if_pos rfl,fun _ ↦ ⟨if_pos rfl,if_pos rfl⟩,fun _ _ ↦ if_pos rfl,fun _ _ _ ↦ if_pos rfl,?_⟩
  · exact appended_selected_read site phase wave atoms pack jac α power bill width tensor «D»
      U V Z₀ C first second third uses G t a μ data owner dbl orient paid
      (fun _ => if_pos rfl) (fun _ => if_pos rfl)
  · intro b z hz
    refine ⟨?_,?_⟩
    · simp only [data,if_pos rfl,if_true]
      exact move b z hz
    · intro k hk u v
      simp only [data,if_pos rfl,if_true]
      let cover := selected_observer_cover atoms pack jac α charge width phase wave
      let R := relayedWord «D» a.val 2
      let σ := Finsupp.single (Sum.inl a.val : Key) (2:ℤ)
      let relay := relayed L
      have named : ∀ j, A.label j = Finsupp.single (.inl j.val) 1 := fun _ => rfl
      have pushed : rows = (R.withFoldedSource tensor relay A A A 0 μ).forcing :=
        (appended_word (F:=F) (q:=q) L U V Z₀ A C first second third named
          uses a tensor «D» μ (p:=2) (.inl rfl) dbl).1
      have sig (i : idx) : carrierObs i = materialIntegerPhase σ (relay.phase i) (relay.wavelength i) :=
        relayed_double_character L a.val i
      have localClock : carrier =
          materialIntegerPhase σ (relay.phase «D».source) (relay.wavelength «D».source) := sig _
      simp only [localClock,pushed] at read
      unfold principal
      rw [sig b,pushed]
      exact placed_double_observer tensor site (phase ∘ Sum.swap) (wave ∘ Sum.swap)
        A named a R rfl μ Z out wave₀ clock g cost cover owner body within₀ window supported
        read b z hz k (hk.trans (Nat.le_add_right _ _)) u v
  · intro l ne
    simp [data,ne,QuarticComponentData.ModeReady,RegisteredGridSpectrum.reads]

#print axioms appended_selected_ready

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
