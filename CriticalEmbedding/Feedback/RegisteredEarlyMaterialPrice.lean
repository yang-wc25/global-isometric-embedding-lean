import CriticalEmbedding.Coefficients.NativeMeasuredTerminalColumns

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 9000
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

private theorem registered_price_norm_sum {E₀ A₀ B₀ : Type*} [TopologicalSpace E₀]
    [NormedAddCommGroup A₀] [NormedAddCommGroup B₀] {S : Set E₀}
    (v : E₀ → A₀) (j : E₀ → B₀) (hv : ContinuousOn v S) (hj : ContinuousOn j S) :
    ContinuousOn (fun p => ‖v p‖ + ‖j p‖) S := hv.norm.add hj.norm

/-- The simultaneous price of a material value and its angular first
row is paid before the future pulse and frame are known.  Periodicity
is used *on the full host*: differentiation of a discontinuous angle
choice at its cut would not give the required statement. -/
private theorem registered_periodic_pair_budget
    {X V Y F Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U K : Set X} (op : IsOpen U) (compact : IsCompact K) (sub : K ⊆ U)
    (P : X × V × ℝ → Y) (angle : X → V)
    (join : Y →L[ℝ] F →L[ℝ] Z)
    (period : ∀ x v, Function.Periodic (fun t => P (x,v,t)) (2*Real.pi))
    (smooth : ContDiffOn ℝ ∞ P (U ×ˢ univ))
    (slow : ContDiffOn ℝ ∞ angle U) :
    ∃ B : ℝ, 0 < B ∧ ∀ x∈K, ∀ v∈Metric.closedBall (0:V) Real.pi, ∀ t : ℝ,
      let inc := (ContinuousLinearMap.inr ℝ X (V×ℝ)).comp (ContinuousLinearMap.inl ℝ V ℝ)
      let mark := (x,v,t)
      ‖join (P mark)‖ ≤ B ∧
        ‖join.comp ((fderiv ℝ P mark).comp (inc.comp (fderiv ℝ angle x)))‖ ≤ B := by
  let box := K ×ˢ (Metric.closedBall (0:V) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  let Ω := U ×ˢ (Set.univ : Set (V×ℝ))
  let inc := (ContinuousLinearMap.inr ℝ X (V×ℝ)).comp (ContinuousLinearMap.inl ℝ V ℝ)
  let val := fun p : X×V×ℝ => join (P p)
  let jet := fun p : X×V×ℝ =>
    join.comp ((fderiv ℝ P p).comp (inc.comp (fderiv ℝ angle p.1)))
  have hc : IsCompact box := compact.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have cut : box ⊆ Ω := fun _ hx => ⟨sub hx.1,mem_univ _⟩
  have hv : ContDiffOn ℝ ∞ val Ω := join.contDiff.comp_contDiffOn smooth
  have hs : ContDiffOn ℝ ∞ (fderiv ℝ P) Ω :=
    smooth.fderiv_of_isOpen (op.prod isOpen_univ) (by simp)
  have ht : ContDiffOn ℝ ∞ (fun p : X×V×ℝ => fderiv ℝ angle p.1) Ω :=
    (slow.fderiv_of_isOpen op (by simp)).comp contDiff_fst.contDiffOn (fun _ hy => hy.1)
  have hj : ContDiffOn ℝ ∞ jet Ω :=
    contDiffOn_const.clm_comp (hs.clm_comp (contDiffOn_const.clm_comp ht))
  obtain ⟨B,bound⟩ := hc.bddAbove_image
    ((registered_price_norm_sum val jet hv.continuousOn hj.continuousOn).mono cut)
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx v hv₀ t inc₁ mark
  let s := (t:Real.Angle).toReal
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (show (t:Real.Angle)=(s:Real.Angle) from (Real.Angle.coe_toReal _).symm)
  let T : ℝ := (k:ℝ)*(2*Real.pi)
  have eq : t = s + T := by
    dsimp only [T]
    rw [mul_comm (k:ℝ)]
    linarith only [hk]
  let shift : X×V×ℝ := (0,0,T)
  have tr : (fun y : X×V×ℝ => P (y+shift))=P := by
    funext z
    rcases z with ⟨u,a,r⟩
    change P (u+0,a+0,r+T)=P (u,a,r)
    simpa only [add_zero] using (period u a).int_mul k r
  have move : (x,v,s)+shift=mark := by
    change (x+0,v+0,s+T)=(x,v,t)
    simp only [add_zero,eq.symm]
  have pv : P (x,v,s)=P mark := by
    rw [←move]
    exact (congrFun tr _).symm
  have pj : fderiv ℝ P (x,v,s)=fderiv ℝ P mark := by
    have got := fderiv_comp_add_right (𝕜:=ℝ) (f:=P) (x:=(x,v,s)) shift
    rwa [tr,move] at got
  have inside : (x,v,s)∈box :=
    ⟨hx,hv₀,(Real.Angle.neg_pi_lt_toReal (t:Real.Angle)).le,Real.Angle.toReal_le_pi (t:Real.Angle)⟩
  have pay : ‖val (x,v,s)‖ + ‖jet (x,v,s)‖ ≤ B := bound ⟨_,inside,rfl⟩
  have a := (le_add_of_nonneg_right (norm_nonneg (jet (x,v,s)))).trans pay
  have b := (le_add_of_nonneg_left (norm_nonneg (val (x,v,s)))).trans pay
  dsimp only [val] at a
  dsimp only [jet] at b
  rw [pv] at a
  rw [pj] at b
  exact ⟨a.trans (le_max_right _ _),b.trans (le_max_right _ _)⟩
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily
open scoped Manifold
open Installation.PolarGap GlobalEmbedding.NormalPolar SignedPencils.P04
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed weight weak fields B spray q}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
variable {rawSmooth}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
local notation "bCount" => «D».beforePulse
local notation "Nrm" => normalSpace (I := IM) f
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "qFrame" => (criticalDim n-n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "ObsSize" => CriticalEmbedding.E (bCount+1)
local notation "axisWidth" => ((2*n-1)-n)
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "slowΦ" => masterSlowMap (fundedTorusAxis n) raw
include rawSmooth in
/-- This single price is purchased before the angle width, the installation,
the material frame, the normal isometry and the spacetime point are chosen.
It controls the complete ambient packet at the original, unwrapped phase. -/
theorem registered_early_material_price (ag : BufferedScalarAtlas «ι» n M)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(ag.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∃ A>0,∀ i x,x∈originalCutoffBody ag chart i → ∀ (e₀:FiniteInstallationFamily.Scale) (pulse : ℝ)
      (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth))
      (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm x),
      let e := extChartAt IM (chart i)
      let u₀ := e x
      let mark := (u₀,centeredMaterialAngle slowΦ (e₀:ℝ) x,pulse)
      let packet := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
      let join := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
        (chartMaterialStressFrame tensor basis₀ (chart i)).symm.toContinuousLinearMap
      let carrier := completeObservationMap names (Nrm x) unit
      let includeAngle := (ContinuousLinearMap.inr ℝ Model ((Fin (n/20)→ℝ)×ℝ)).comp
        (ContinuousLinearMap.inl ℝ (Fin (n/20)→ℝ) ℝ)
      let speed := fderiv ℝ (slowΦ ∘ e.symm) u₀
      let row := carrier.comp (join (packet mark))
      let fast := (ContinuousLinearMap.compL ℝ Fibre (ObsSize×Amb) ObsOut carrier).comp
        (join.comp ((fderiv ℝ packet mark).comp (includeAngle.comp speed)))
      ‖row‖ ≤ A ∧ ‖fast‖ ≤ A := by
  let packet (i:«ι») := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
  let join (i:«ι») := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
        (chartMaterialStressFrame tensor basis₀ (chart i)).symm.toContinuousLinearMap
  let inc := (ContinuousLinearMap.inr ℝ Model ((Fin (n/20)→ℝ)×ℝ)).comp
        (ContinuousLinearMap.inl ℝ (Fin (n/20)→ℝ) ℝ)
  have valid (i:«ι») : tsupport (ag.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
    simpa only [←charts i] using ag.supportCutoff i
  have price (i:«ι») : ∃ B₀>0, ∀ x∈originalCutoffBody ag chart i,∀ (e₀:FiniteInstallationFamily.Scale) (pulse:ℝ),
      let e := extChartAt IM (chart i)
      let mark := (e x,centeredMaterialAngle slowΦ (e₀:ℝ) x,pulse)
      let speed := fderiv ℝ (slowΦ ∘ e.symm) (e x)
      ‖join i (packet i mark)‖ ≤ B₀ ∧
        ‖(join i).comp ((fderiv ℝ (packet i) mark).comp (inc.comp speed))‖ ≤ B₀ := by
    let e := extChartAt IM (chart i)
    have compact := originalCutoffBody_compact ag chart i (valid i)
    have inside := originalCutoffBody_source ag chart i (valid i)
    have core := compact.image_of_continuousOn
      ((continuousOn_extChartAt (I:=IM) (chart i)).mono inside)
    have sub : e '' originalCutoffBody ag chart i ⊆ e.target := by
      rintro _ ⟨x,hx,rfl⟩
      exact e.map_source (inside hx)
    have sm : ContDiffOn ℝ ∞ (slowΦ ∘ e.symm) e.target :=
      ((masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (chart i))).contDiffOn
    have smooth := freeMaterialPacket_smooth basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
      smoothWeight rawSmooth hd hsf hds solved.2.1
    have per := freeMaterialPacket_periodic basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
    obtain ⟨price,hprice,pay⟩ := registered_periodic_pair_budget
      (isOpen_extChartAt_target (I:=IM) (chart i)) core sub
      (packet i) (slowΦ ∘ e.symm) (join i) per smooth sm
    refine ⟨price,hprice,?_⟩
    intro x hx e₀ pulse
    have angles : centeredMaterialAngle slowΦ (e₀:ℝ) x∈Metric.closedBall (0 : Fin (n/20) → ℝ) Real.pi := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound slowΦ (e₀:ℝ) x
    exact pay (e x) ⟨x,hx,rfl⟩ _ angles pulse
  choose priceAt hprice pay using price
  let cap := completePacketOutputBound bCount axisWidth
  have pos : 0 < cap := completePacketOutputBound_pos _ _
  let bank := 1+∑ i,priceAt i
  have sumOK : 0 ≤ ∑ i,priceAt i := Finset.sum_nonneg fun i _ => (hprice i).le
  have hbank : 0 < bank := add_pos_of_pos_of_nonneg zero_lt_one sumOK
  refine ⟨cap*bank,mul_pos pos hbank,?_⟩
  intro i x hx e₀ pulse names unit e u₀ mark packet₀ join₀ carrier inc₀ speed row fast
  have funded := pay i x hx e₀ pulse
  have paid : priceAt i ≤ bank :=
    (Finset.single_le_sum (f:=priceAt) (fun j _ => (hprice j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have cb : ‖carrier‖≤cap := (completeObservationMap_norm_le names (Nrm x) unit).trans_eq
    (completeObservationBound_eq_output names)
  let post := (ContinuousLinearMap.compL ℝ Fibre (ObsSize×Amb) ObsOut) carrier
  have pc : ‖post‖≤‖carrier‖ := post.opNorm_le_bound (norm_nonneg _) (fun T => carrier.opNorm_comp_le T)
  exact ⟨(carrier.opNorm_comp_le _).trans (mul_le_mul cb (funded.1.trans paid) (norm_nonneg _) pos.le),
    (post.opNorm_comp_le _).trans (mul_le_mul (pc.trans cb) (funded.2.trans paid) (norm_nonneg _) pos.le)⟩

#print axioms registered_early_material_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
