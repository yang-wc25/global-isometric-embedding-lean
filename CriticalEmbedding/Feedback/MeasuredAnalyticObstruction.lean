import CriticalEmbedding.Feedback.MeasuredTransportObstruction
import CriticalEmbedding.Feedback.MeasuredCorrectionPurchase
import CriticalEmbedding.Feedback.MeasuredReferenceHessian

/-!
# All correction orders at the measured transport obstruction

Two purchases are shared by the full trace. The comparison arrays read
the actual positive rows of the selected graph. The transport estimate
uses the very same physical predecessor that reached this trace. The
first edge and its four weights precede every later price, and the
chosen grid preserves the first two amplitudes. The derivative tables
apply to every eligible earlier packet as well as the failed packet.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance measuredAnalyticFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance measuredAnalyticFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

private abbrev measuredAnalyticMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev measuredAnalyticMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev measuredAnalyticMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] measuredAnalyticMapNorm measuredAnalyticMapSeminorm measuredAnalyticMapSpace

private abbrev measuredAnalyticMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev measuredAnalyticMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := measuredAnalyticMapNorm A B
  infer_instance

attribute [local instance 2300] measuredAnalyticMapOpNorm measuredAnalyticMapTopology

private abbrev measuredAnalyticLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2450] measuredAnalyticLinearSeminorm

private abbrev measuredAnalyticSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] measuredAnalyticSecondSeminorm


/-- A single final grid for all derivative and transport observations,
including the response at earlier eligible states. -/
def MeasuredAnalyticExecution (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (L α guard : ℝ) (hg : 0 < guard) (blocks : PhysicalTransferBlocks ag)
    (orders : ℕ → ℕ) (firstCost : ℝ≥0) (firstError : Pos) (order : ℕ → ℕ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (request common β : ℕ → ℝ)
    (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) : Prop :=
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    ∀ c : idx → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
    NativeReferenceSecondThird ag c s (1/2) Fstar ∧
    let σ := (s:ℝ)*μ
    ∀ (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)),
    let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      ∀ (later : ℕ → ℝ≥0) (tolerance : ℕ → Pos),
      let cost := fun r : ℕ ↦ if r ≤ 1 then firstCost else later r
      let target := fun r : ℕ ↦ if r ≤ 1 then firstError else tolerance r
      ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
      ∃ grid : ℕ → ℝ,
      (∀ r, 0 < grid r ∧ grid r ≤ tail r ∧ grid r ≤ request r ∧
        grid r ≤ common r ∧ grid r ≤ h) ∧
      (∀ r, 0 < r → grid r ≤ measuredTransportPurchase r (cost r) (target r)) ∧
      grid 0 = h ∧ grid 1 = h ∧ installedQuarticAmplitude ag blocks grid guard hg = h ∧
      let cap := finiteExitCap ag blocks grid guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
      cap 0 = h ∧ cap 1 = h ∧
      (∀ r (p : PhysicalIterationState (n:=n) (M:=M)), p.amplitude ≤ cap r →
        let buffer := p.width*p.amplitude^(blocks.block r).ε
        0 < buffer ∧ buffer ≤ 1 ∧ 2*buffer ≤ ag.radius ∧
        ∀ i : idx, ∀ k ≤ orders r, ∀ z ∈ ag.observationSet c s i,
          buffer^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
            (nativePosition (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s)) z‖ ≤ 1) ∧
      (∀ r (p : PhysicalIterationState (n:=n) (M:=M)), sys.standard r p →
        p.amplitude ≤ cap r → ‖p.low ag c s‖ ≤ guard →
        ∀ J : ℕ, (blocks.block (r+1)).grade ≤ J → J ≤ orders r →
          PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r J p) ∧
      sys.raw 0 start first ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
      sys.Reached weights start 1 first ∧
      ((¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      let trace := prescribedFirstEdge packet start first
      let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦ sys.Reached trace start r p ∧ sys.standard r p ∧
        p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low ag c s‖ < guard
      ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
        (finiteExitSystem ag c s hs blocks.block g Fstar σ β
          (finiteExitCap ag blocks tail guard hg) guard).Reached packet start r p ∧
        p.amplitude ≤ grid r ∧
        ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x) ∧
        let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
        let b := p.width*p.amplitude^(blocks.block r).ε

        let offer := fun early late : ℝ ↦
          Real.sqrt (p.amplitude^(blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
          let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth
            μ hμ hμ₁ r (β r) (nonneg r) (fine r) p windows.phase windows.wavelength
          ∀ i : idx, ∀ ell : Pos, (ell:ℝ) ≤ b →
            let current := (site.scale:ℝ)⁻¹ •
              (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
            let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
            ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian
              (early+2+1+max 0 late) ∧
            ∀ j, j+1 ≤ order r →
              ForcingJet j ell (site.chart i).target (site.obs i)
                (fderiv ℝ Hessian) (early+2+1) ∧
              ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                (radius : ℝ), (ell:ℝ) ≤ radius →
                (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                (∀ y ∈ body, ‖y-center‖ ≤ radius) →
                ForcingJet (j+1) ell (site.chart i).target body
                  (Hessian - fun _ ↦ Hessian center) ((early+2+1)*radius)
        (∀ w : Pos, (w:ℝ) ≤ d → ∀ m : ℝ, |m| ≤ p.amplitude^(-(blockExponent r/1280)) →
          ((w:ℝ)/b)*(1+|m|)*(cost r:ℝ) ≤ (target r:ℝ)) ∧
        (∀ y : ℝ, blockExponent r ≤ y → ∀ w : Pos, (w:ℝ) ≤ Real.sqrt (p.amplitude^y) →
         ∀ (power : ℕ), 0 < power → ∀ amount : ℝ≥0, (2:ℝ)^power*(amount:ℝ) ≤ (cost r:ℝ) →
         ∀ m : ℝ, |m| ≤ p.amplitude^(-(blockExponent r/32000/(power:ℝ))) →
          ((w:ℝ)/b)*(1+|m|)^power*(amount:ℝ) ≤
            p.amplitude^(physicalFeedbackMargin r)*min (target r:ℝ) 1) ∧
        offer (μ⁻¹/2) 1 ∧
        ∀ early late : ℝ, 0 ≤ early →
        (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ max 1 (order 1),
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition
            (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤
              early+1+(if k = 0 then late else 1)) →
        offer early late)


/-- The only early correction rows are those of the installed graph.
At later levels compactness prices that same map before the failure
search. At no level is a derivative estimate on a future state assumed. -/
theorem exists_measured_analytic_obstruction (ag : BufferedScalarAtlas idx n M)
    (unitCutoff : ∀ i w, |ag.cutoff i w| ≤ 1) (g : Reference.Draft.Metric n M) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ radius →
    ∀ (blocks : PhysicalTransferBlocks ag) (orders : ℕ → ℕ),
      (∀ r, (blocks.block r).grade ≤ (blocks.block (r+1)).grade) →
      (∀ r, (blocks.block (r+1)).grade ≤ orders r) →
      (∀ r, CorrectionSourceObservation ag (blocks.block r) (orders r)) →
      (∀ r, (blocks.block r).ε = blockExponent r/2048) →
    ∃ early : ℕ → ℝ, (∀ r, 0 < early r) ∧
    ∀ (firstCost : ℝ≥0) (firstError : Pos) (order : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0)
      (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
      (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096),
    (∀ r, r ≤ 1 → common r ≤ early r) →
    common 1 ≤ measuredTransportPurchase 1 firstCost firstError →
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
      (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
    CurrentPhysicalEllipticity g Fstar →
    ∀ G : ℕ, max 2 (max (orders 0) (orders 1) + 1) ≤ G →
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i,
      ∀ j, 1 ≤ j → j ≤ G →
        ‖iteratedFDeriv ℝ (j+1) (nativePosition
          (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1/2) →
    MeasuredRadialExecution ag guard hg order K fee blocks request common β req pos nonneg fine
      g Fstar smooth s μ hμ hμ₁ →
    MeasuredAnalyticExecution ag g L α guard hg blocks orders firstCost firstError order
      K fee request common β req pos nonneg fine Fstar smooth s μ hμ hμ₁ := by
  obtain ⟨L,α,radius,hL,hα,hr,unit,quote⟩ :=
    exists_measured_correction_purchase ag unitCutoff g
  refine ⟨L,α,radius,hL,hα,hr,unit,?_⟩
  intro guard hg within blocks orders increasing enough observe exponent
  obtain ⟨early,live,purchaseOrders⟩ :=
    quote guard hg within blocks orders increasing enough observe
  refine ⟨early,live,?_⟩
  intro firstCost firstError order K fee request common β req pos nonneg fine
    firstSlots prepaid Fstar smooth s μ hμ hμ₁ reference G high rows execution
  unfold MeasuredAnalyticExecution
  intro paid h spec start c
  obtain ⟨hs,run⟩ := MeasuredRadialExecution.first_transport_obstruction
    firstCost firstError ag guard hg order K fee blocks request common β req pos nonneg fine
    g Fstar smooth s μ hμ hμ₁ exponent prepaid execution c
  have enoughRows : max 2 (max (orders 0) (orders 1)) ≤ G :=
    (max_le_max le_rfl (Nat.le_succ _)).trans high
  obtain ⟨bound,positive,retained,read⟩ :=
    purchaseOrders c s hs Fstar smooth reference G enoughRows (rows c)
  obtain ⟨lowRows,ceiling,purchased,fixed,hessian⟩ :=
    exists_measured_reference_hessian ag c s blocks.block orders Fstar smooth G high (rows c)
      bound positive
  refine ⟨hs,lowRows,?_⟩
  intro σ windows packet weights
  obtain ⟨first,W,separate,joined,move,complete⟩ := run windows
  refine ⟨first,W,separate,joined,move,?_⟩
  intro later tolerance cost target tail limits zero one
  let joint := fun r ↦ min (tail r) (ceiling r)
  have under (r : ℕ) : joint r ≤ tail r := min_le_left _ _
  have bounded (r : ℕ) : 0 < joint r ∧ joint r ≤ paid r :=
    ⟨lt_min (limits r).1 (purchased r).1,(under r).trans (limits r).2⟩
  have keep (r : ℕ) (hr : r ≤ 1) : joint r = tail r := by
    have smaller : tail r ≤ common r := (limits r).2.trans
      (nativeFirstGridBudget_bounds ag blocks request common req pos guard hg r).2.2
    exact min_eq_left (smaller.trans ((firstSlots r hr).trans_eq
      ((fixed r hr).trans (retained r hr)).symm))
  obtain ⟨grid,terms,paidAt,gridZero,gridOne,same,capZero,capOne,raw,tests,registered,obstruction⟩ :=
    complete later tolerance joint bounded (zero.trans_eq (keep 0 (Nat.zero_le 1)).symm)
      (one.trans_eq (keep 1 le_rfl).symm)
  have valid (r : ℕ) : grid r ≤ tail r := (terms r).2.1.trans (under r)
  refine ⟨grid,fun r ↦ ⟨(terms r).1,valid r,(terms r).2.2⟩,paidAt,gridZero,gridOne,same,?_⟩
  intro cap sys
  have narrow (r : ℕ) : cap r ≤ ceiling r :=
    (finiteExitCap_le_uniform ag blocks grid guard hg r).trans
      ((min_le_left _ _).trans ((terms r).2.1.trans (min_le_right _ _)))
  refine ⟨capZero,capOne,?_,?_,raw,tests,registered,?_⟩
  · intro r p entry buffer
    have width := physicalUniformThreshold_buffer ag blocks.block grid guard hg r p.positive
      (entry.trans (finiteExitCap_le_uniform ag blocks grid guard hg r)) p.width_pos p.width_le_one
    exact ⟨width.1,width.2.1,width.2.2,hessian r p (entry.trans (narrow r))⟩
  · intro r p st entry low
    exact read grid μ hμ hμ₁ r p st entry
      (entry.trans ((narrow r).trans (purchased r).2)) low
  intro hard trace eligible
  obtain ⟨r,p,stage,real,reached,_,amount,blocked,before,material⟩ := obstruction hard
  have transfer := LocalCorrectionSystem.Reached.lift_physical_cap
    (A:=ag) (c:=c) (s:=s) (hs:=hs) (b:=blocks.block) (g:=g) (Fstar:=Fstar) (σ:=σ)
    (ρ:=guard) (β:=β) (cap:=cap) (upper:=finiteExitCap ag blocks tail guard hg)
    (record:=packet) (start:=start) (p:=p) (r:=r) reached
    (finiteExitCap_mono ag blocks grid tail guard hg valid)
  exact ⟨r,p,stage,real,reached,transfer,amount,blocked,before,material⟩

#print axioms exists_measured_analytic_obstruction
end CriticalEmbedding.Endpoint
end
