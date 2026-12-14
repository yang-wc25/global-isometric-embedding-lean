import CriticalEmbedding.Feedback.MeasuredRadialFailure
import CriticalEmbedding.Feedback.MeasuredTransportDecay
import CriticalEmbedding.Feedback.MeasuredBandDecay

/-!
# Transport on the first unsolved positive stage

After the first executed packet the later prices and tolerances may be
specified arbitrarily. We intersect those prices with the radial purchase
and the requested cap. The earlier two entries remain unchanged. On this
one grid the unsolved state has a paid transport bound for every carrier
in the specified frequency range. Its actual incoming edge may be a
repeat. The same state retains all the purchased curvature bounds.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance measuredObstructionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance measuredObstructionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

private abbrev measuredObstructionMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev measuredObstructionMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev measuredObstructionMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] measuredObstructionMapNorm measuredObstructionMapSeminorm measuredObstructionMapSpace

private abbrev measuredObstructionMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev measuredObstructionMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := measuredObstructionMapNorm A B
  infer_instance

attribute [local instance 2300] measuredObstructionMapOpNorm measuredObstructionMapTopology

private abbrev measuredObstructionLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2450] measuredObstructionLinearSeminorm

private abbrev measuredObstructionSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] measuredObstructionSecondSeminorm


/-- A higher carrier power can be used only with its corresponding
slower growth and a coefficient covering the factor two at every power. -/
theorem transport_carrier_degree {a w b e cap bound : ℝ} (pos : 0 < a) (small : a ≤ 1)
    (hw : 0 < w) (hb : 0 < b) (he : 0 < e)
    (linear : ∀ m : ℝ, |m| ≤ a^(-(e/32000)) → (w/b)*(1+|m|)*cap ≤ bound)
    (power : ℕ) (high : 0 < power) (K : ℝ≥0) (pays : (2:ℝ)^power*(K:ℝ) ≤ cap)
    (m : ℝ) (speed : |m| ≤ a^(-(e/32000/(power:ℝ)))) :
    (w/b)*(1+|m|)^power*(K:ℝ) ≤ bound := by
  have degree : 0 < (power:ℝ) := by exact_mod_cast high
  have base : 1 ≤ a^(-(e/32000/(power:ℝ))) := by
    have nn : 0 ≤ e/32000/(power:ℝ) := by positivity
    exact (Real.rpow_zero _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge pos small (neg_nonpos.mpr nn))
  have scale : (1+|m|)/2 ≤ a^(-(e/32000/(power:ℝ))) := by
    linarith only [base,speed]
  let effective := ((1+|m|)/2)^power
  have live : 0 ≤ effective := pow_nonneg (by positivity) _
  have allowed : |effective| ≤ a^(-(e/32000)) := by
    rw [abs_of_nonneg live]
    refine (pow_le_pow_left₀ (by positivity) scale power).trans_eq ?_
    rw [← Real.rpow_mul_natCast pos.le,neg_mul,div_mul_cancel₀ _ degree.ne']
  have exactPower : effective*(2:ℝ)^power = (1+|m|)^power := by
    dsimp only [effective]
    rw [div_pow,div_mul_cancel₀ _ (by positivity)]
  have gain : effective ≤ 1+|effective| := by
    rw [abs_of_nonneg live]
    exact le_add_of_nonneg_left zero_le_one
  calc
    _ = (w/b)*(effective*((2:ℝ)^power*(K:ℝ))) := by
      rw [← mul_assoc effective,exactPower,mul_assoc]
    _ ≤ (w/b)*((1+|effective|)*cap) :=
      mul_le_mul_of_nonneg_left (mul_le_mul gain pays
        (mul_nonneg (by positivity) K.property) (by positivity)) (div_nonneg hw.le hb.le)
    _ ≤ _ := by rw [← mul_assoc]; exact linear effective allowed

/-- The wide flight has the prescribed tolerance. On the two true bands
there is an additional full native feedback margin. -/
def measuredTransportPurchase (r : ℕ) (cost : ℝ≥0) (target : Pos) : ℝ :=
  min (measuredTransportCap r cost target) (measuredBandCap r cost target)

theorem measuredTransportPurchase_pos (r : ℕ) (cost : ℝ≥0) (target : Pos) :
    0 < measuredTransportPurchase r cost target :=
  lt_min (measuredTransportCap_pos r cost target) (measuredBandCap_pos r cost target)

/-- The transport bound comes from a genuine physical predecessor. -/
private theorem transport_on_recorded_edge
    {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
    {s : Pos} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
    {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    {σ ρ : ℝ} {β cap : ℕ → ℝ} {r : ℕ}
    {start p : PhysicalIterationState (n:=n) (M:=M)}
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β cap ρ).Reached record start r p)
    (positive : 0 < r) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (cost : ℝ≥0) (target : Pos)
    (admitted : p.amplitude ≤ measuredTransportPurchase r cost target) :
    let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
    let b := p.width*p.amplitude^(blocks.block r).ε
    (∀ w : Pos, (w:ℝ) ≤ d → ∀ m : ℝ, |m| ≤ p.amplitude^(-(blockExponent r/1280)) →
      ((w:ℝ)/b)*(1+|m|)*(cost:ℝ) ≤ (target:ℝ)) ∧
    ∀ y : ℝ, blockExponent r ≤ y → ∀ w : Pos, (w:ℝ) ≤ Real.sqrt (p.amplitude^y) →
    ∀ (power : ℕ), 0 < power → ∀ K : ℝ≥0, (2:ℝ)^power*(K:ℝ) ≤ (cost:ℝ) →
    ∀ m : ℝ, |m| ≤ p.amplitude^(-(blockExponent r/32000/(power:ℝ))) →
      ((w:ℝ)/b)*(1+|m|)^power*(K:ℝ) ≤
        p.amplitude^(physicalFeedbackMargin r)*min (target:ℝ) 1 := by
  have parent : ∃ t q, PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β cap ρ t q p ∧
      (r = t ∨ r = t+1) := by
    cases trace with
    | initial => exact (Nat.lt_irrefl _ positive).elim
    | @step _ q _ _ edge _ => exact ⟨_,q,edge,Or.inl rfl⟩
    | @exit t q _ _ edge _ _ _ => exact ⟨t,q,edge,Or.inr rfl⟩
  obtain ⟨t,q,edge,index⟩ := parent
  intro d b
  refine ⟨edge.measured_transport_decay index (fine t) exp cost target
    (admitted.trans (min_le_left _ _)),?_⟩
  intro y label w fits
  have paid := edge.measured_band_decay index (fine t) exp cost target
    (admitted.trans (min_le_right _ _)) y label w fits
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  exact transport_carrier_degree p.positive p.small.le w.property hb (blockExponent_pos r) paid

/-- The first cost and tolerance are paid by the common entry before
the graph is realized. Later transport and auxiliary restrictions may
depend on that graph and the actual first packet. Even then the carrier
bound holds on the exact trace witnessing failure. -/
theorem MeasuredRadialExecution.first_transport_obstruction
    (firstCost : ℝ≥0) (firstError : Pos)
    (ag : BufferedScalarAtlas idx n M)
    (guard : ℝ) (hg : 0 < guard) (order : ℕ → ℕ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag)
    (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096)
    (g : Reference.Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (exponent : ∀ r, (blocks.block r).ε = blockExponent r/2048)
    (prepaid : common 1 ≤ measuredTransportPurchase 1 firstCost firstError)
    (execution : MeasuredRadialExecution ag guard hg order K fee blocks request common β
      req pos nonneg fine g Fstar smooth s μ hμ hμ₁) :
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    ∀ c : idx → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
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
        offer early late) := by
  intro paid h spec start c
  obtain ⟨hs,realize⟩ := execution c
  refine ⟨hs,?_⟩
  intro σ windows packet weights
  obtain ⟨first,W,separate,joined,move,_,purchase⟩ := realize windows
  refine ⟨first,W,separate,joined,move,?_⟩
  intro later tolerance cost target tail bounds firstSlot secondSlot
  let charge := fun r ↦ measuredTransportPurchase r (cost r) (target r)
  let restricted := fun r : ℕ ↦ if r ≤ 1 then tail r else min (tail r) (charge r)
  have limited (r : ℕ) : 0 < restricted r ∧ restricted r ≤ tail r := by
    by_cases early : r ≤ 1
    · rw [show restricted r = tail r from if_pos early]
      exact ⟨(bounds r).1,le_rfl⟩
    · rw [show restricted r = min (tail r) (charge r) from if_neg early]
      exact ⟨lt_min (bounds r).1 (measuredTransportPurchase_pos _ _ _),min_le_left _ _⟩
  have under (r : ℕ) : 0 < restricted r ∧ restricted r ≤ paid r :=
    ⟨(limited r).1,(limited r).2.trans (bounds r).2⟩
  have zero : h ≤ restricted 0 :=
    firstSlot.trans (show restricted 0 = tail 0 from if_pos (by omega)).ge
  have one : h ≤ restricted 1 :=
    secondSlot.trans (show restricted 1 = tail 1 from if_pos le_rfl).ge
  obtain ⟨adjusted,limits,kept,actual⟩ := purchase restricted under zero one
  have refined (r : ℕ) : 0 < adjusted r ∧ adjusted r ≤ paid r :=
    ⟨(limits r).1,(limits r).2.trans (under r).2⟩
  let grid := fun r ↦ min (min (adjusted r) (common r)) h
  obtain ⟨admissible,gridZero,gridOne,same,capZero,capOne,_⟩ :=
    nativeFirstGridBudget_clip ag blocks request common req pos guard hg adjusted refined
      (zero.trans (kept 0 (by omega)).ge) (one.trans (kept 1 le_rfl).ge)
  have tight (r : ℕ) : grid r ≤ restricted r :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (limits r).2
  have small (r : ℕ) : grid r ≤ tail r := (tight r).trans (limited r).2
  have paidAt (r : ℕ) (hr : 0 < r) : grid r ≤ charge r := by
    by_cases early : r ≤ 1
    · have idxOne : r = 1 := by omega
      subst r
      have firstPaid : grid 1 ≤ measuredTransportPurchase 1 firstCost firstError :=
        (admissible 1).2.2.1.trans prepaid
      exact firstPaid
    · have laterPaid := tight r
      rw [show restricted r = min (tail r) (charge r) from if_neg early] at laterPaid
      exact laterPaid.trans (min_le_right _ _)
  refine ⟨grid,fun r ↦ ⟨(admissible r).1,small r,(admissible r).2⟩,paidAt,
    gridZero,gridOne,same,?_⟩
  intro cap sys
  obtain ⟨raw,tests,registered,obstruction⟩ := actual
  refine ⟨capZero,capOne,raw,tests,registered,?_⟩
  intro hard trace eligible
  obtain ⟨r,p,stage,real,reached,_,_,_,_,blocked,before,material⟩ := obstruction hard
  have amount : p.amplitude ≤ grid r := real.2.2.2.1.trans
    ((finiteExitCap_le_uniform ag blocks grid guard hg r).trans (min_le_left _ _))
  have decay := transport_on_recorded_edge (blocks:=blocks) (cap:=cap) reached
    stage fine (exponent r) (cost r) (target r) (amount.trans (paidAt r stage))
  have transfer := LocalCorrectionSystem.Reached.lift_physical_cap
    (A:=ag) (c:=c) (s:=s) (hs:=hs) (b:=blocks.block) (g:=g) (Fstar:=Fstar) (σ:=σ)
    (ρ:=guard) (β:=β) (cap:=cap) (upper:=finiteExitCap ag blocks tail guard hg)
    (record:=packet) (start:=start) (p:=p) (r:=r) reached
    (finiteExitCap_mono ag blocks grid tail guard hg small)
  exact ⟨r,p,stage,real,reached,transfer,amount,blocked,before,decay.1,decay.2,material⟩

#print axioms transport_carrier_degree
#print axioms measuredTransportPurchase_pos
#print axioms MeasuredRadialExecution.first_transport_obstruction
end CriticalEmbedding.Endpoint
end
