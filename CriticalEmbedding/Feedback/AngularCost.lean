import CriticalEmbedding.Feedback.MixedCenterPlacement

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
section RegisteredMixedCenterPlacement
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)
section OriginalMixedMomentCost
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}

/-- Restrict the perturbation radius of the elected sheets. Their centers,
addresses, laws, angular coordinates and original room windows are shared. -/
def OriginalTerminalTemplates.halfRadius
    (book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r)
    (positive : 0 < r) :
    OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) (r/2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room ↦ (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room ↦ (book.template i side room).smaller (r/2) (half_pos positive) (half_le_self positive.le)

variable (rp : 0 < r) {δhalf : δ₁ ≤ r/2} (bank : (cbk.halfRadius rp).Anchors δ₁ δpos δhalf)

/-- Isometric coordinates of a live kernel determine the nominal rank as
soon as both kernels have the registered number of coordinates. -/
private theorem registered_nominal_onto_of_live_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {base B : S →L[ℝ] CriticalEmbedding.E h} {Idx : Type*} [Fintype Idx]
    (nominal : Basis Idx ℝ base.ker) (fixed : Basis Idx ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (onto : Function.Surjective B) : Function.Surjective base := by
  have nullity : Module.finrank ℝ base.ker = Module.finrank ℝ B.ker :=
    (Module.finrank_eq_card_basis nominal).trans
      ((Module.finrank_eq_card_basis fixed).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have nominalRank := base.toLinearMap.finrank_range_add_finrank_ker
  have liveRank := B.toLinearMap.finrank_range_add_finrank_ker
  have full : B.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top] at liveRank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=(r/2)*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Letter:Type*} [DecidableEq Letter] (word:Letter→₀ℤ) (fine:Letter→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk.halfRadius rp) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk.halfRadius rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det| ≤ gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    bank.registered_moment_word_cost
      (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le)) (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r/2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price (windows _ _ _) u.2.2.2
        full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz ↦ hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,paid⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    fast wave coeff raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  have original := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    arity₁ arity₂ shape₁ shape₂ word fine mass a ha b hb distinct shift
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair (cbk.halfRadius rp)).1‖ ≤ r/2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+coeff a • f₁ draw.1+coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^par.detLoss at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

#print axioms OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost

/-- Read a physical sheet from the full cubature node. The other coordinates
of the same Gaussian product remain part of its native moment law. -/
def OriginalRadialSheetReading.momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1)
    (node : radialMomentBody arity) : StrongDual ℝ X :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark,reading.frozen.action) z₀
  (1+radius*(u.2+1/2)) • reading.live.directionAt (book:=cbk) jet radius u.1

theorem OriginalRadialSheetReading.measurable_momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1) :
    Measurable (reading.momentFrequency z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

private theorem four_registered_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a∈word.support, |(word a:ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) ↦
    if letters i = a then (quarticOccurrenceSign (sign i):ℝ) else 0
  have evaluate (a : Letter) : (word a:ℝ) = ∑ i : Fin 4,term a i := by
    simp only [word,quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,Int.cast_sum,term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑a∈word.support,|term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i):ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) : |term a i| = if letters i=a then |(quarticOccurrenceSign (sign i):ℝ)| else 0 := by
      by_cases same : letters i=a <;> simp [term,same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a∈word.support,∑ i : Fin 4,|term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4,∑ a∈word.support,|term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4,(1:ℝ) := Finset.sum_le_sum (fun i _ ↦ each i)
    _ = 4 := by norm_num

/-- The receivers use an isometric trivialization of the actual kernel at
the donor's reference point, obtained from the dimension witnessed by the
original Gaussian menu. -/
noncomputable def MaterialHaarRoom.actualKernelCoordinates
    {F₁ : M → Y} {e : OpenPartialHomeomorph M X} {σ₁ : ℝ}
    {N₁ : NormalMeanChart S h F₁ e σ₁} {y : X}
    {K : Type*} {ν : K → ∀ k,Measure (NativeMarkSource 96 k)} {sets : K → ∀ k,Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom ν sets N₁ y) (z₀ : X) (hz : z₀ ∈ P.window) :
    (N₁.row z₀).ker ≃ₗᵢ[ℝ] X :=
  let dim : Module.finrank ℝ (N₁.row z₀).ker = n :=
    (P.menu z₀ hz).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  ((stdOrthonormalBasis ℝ (N₁.row z₀).ker).reindex (finCongr dim)).repr

#print axioms OriginalRadialSheetReading.measurable_momentFrequency
#print axioms MaterialHaarRoom.actualKernelCoordinates

/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) ((r/2)*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1) (fine : Letter → Bool)
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let fast := decide (∃ l∈word.support,fine l=true)
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        let coeff := fun l ↦ (word l:ℝ)*(wave fast/wave (fine l))
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    bank.registered_material_moment_word_cost rp dual basis windows smoothShape spatial
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine centers halo
    coord zone ref idv chartRead freq sg letters tested word fast wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (four_registered_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price

/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          ((r/2)*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    bank.charged_mixed_test_price rp dual basis windows smoothShape spatial
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(bank.ordinaryRatioBudget/(r/2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord fine idv chartRead rf wave
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => wave false
    | some sg => wave (decide (∃ k∈(quarticOccurrenceWord sg e.2).support,fine k=true))
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=bank) par site.positive site.small
      (half_pos rp) (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget/(r/2) :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) (half_pos rp).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave (fine k))
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) (fun a ↦ wave (fine a)) fastest
    (h₀^par.η) (gain*h₀^par.detLoss) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets

variable (fullBank : cbk.Anchors δ₁ δpos δsmall)

/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost_full
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) fullBank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) fullBank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=fullBank) j
      let B₂:=tr₂.registered_sheet (anchors:=fullBank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Letter:Type*} [DecidableEq Letter] (word:Letter→₀ℤ) (fine:Letter→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det| ≤ gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    fullBank.registered_moment_word_cost windows (δpos.trans_le δsmall) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price_full
        (windows _ _ _) (pivots _ _ _) u.2.2.2 full dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,paid⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    fast wave coeff raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  have original := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    arity₁ arity₂ shape₁ shape₂ word fine mass a ha b hb distinct shift
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair cbk).1‖ ≤ r := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+coeff a • f₁ draw.1+coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^par.detLoss at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

#print axioms OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost_full

/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price_full
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) (r*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1) (fine : Letter → Bool)
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=fullBank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let fast := decide (∃ l∈word.support,fine l=true)
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        let coeff := fun l ↦ (word l:ℝ)*(wave fast/wave (fine l))
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    fullBank.registered_material_moment_word_cost_full dual basis windows pivots spatial
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine centers halo
    coord zone ref idv chartRead freq sg letters tested word fast wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=fullBank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (four_registered_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price_full

/-- Both integer orders are fixed before the determinant margin and the chart bound. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_full_late_gain [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ (sheets arityCap : ℕ) (inverseBound gain : ℝ),
      1 ≤ inverseBound → 0 ≤ gain →
      ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=fullBank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    fullBank.charged_mixed_test_price_full dual basis windows pivots spatial
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,?_⟩
  intro sheets arityCap inverseBound gain boundOne gainNN
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(fullBank.ordinaryRatioBudget/r)).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord fine idv chartRead rf wave
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => wave false
    | some sg => wave (decide (∃ k∈(quarticOccurrenceWord sg e.2).support,fine k=true))
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=fullBank) par site.positive site.small
      (δpos.trans_le δsmall) (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ fullBank.ordinaryRatioBudget/r :=
      div_nonneg (zero_le_one.trans fullBank.ordinaryRatioBudget_spec.1) (δpos.trans_le δsmall).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave (fine k))
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) (fun a ↦ wave (fine a)) fastest
    (h₀^par.η) (gain*h₀^par.detLoss) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_full_late_gain

/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_full [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=fullBank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  obtain ⟨ε₀,hε,m,d,hm,hd,hp,buy⟩ :=
    fullBank.exists_charged_mixed_grid_packets_full_late_gain dual basis windows pivots spatial
  exact ⟨ε₀,hε,m,d,hm,hd,hp,buy sheets arityCap inverseBound gain boundOne gainNN⟩

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_full

end OriginalMixedMomentCost

end RegisteredMixedCenterPlacement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
