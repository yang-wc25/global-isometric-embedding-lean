import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Endpoint.FundedPairInvoices
import CriticalEmbedding.Coefficients.NativeMovingKernelAtlas
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Coefficients.NativeNormalizedMaterialPhase
import CriticalEmbedding.Coefficients.NativePhysicalGradeBall
import CriticalEmbedding.NewBatch06.SmoothBracketTime

/-! Continue the quadratic target on the original normalized spectrum. The
time bracket and the grade-neighborhood price are paid on the full joint
parameter domain before the oscillator grade is chosen. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function CriticalEmbedding.NewBatch06
open scoped ComplexOrder Classical Topology ContDiff BigOperators Matrix.Norms.Elementwise

variable {X «ι» : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Fintype «ι»] [DecidableEq «ι»]
local notation "D" => X×ℝ
local notation "Cols" => Matrix «ι» (Fin 2) ℂ

/-- The root time is selected once over an open parameter set. The closed
bracket witnesses the inverse estimate; the price applies on balls in all
the parameter and time coordinates simultaneously. -/
def OriginalMaterialTimeWindow (pos neg : D → ℝ) (whereGood : D → Prop)
    (c : X) (oldL t₀ oldR : ℝ) (q : ℚ) : Prop :=
  let ratio (y : D) := pos y/|neg y|
  ∃ L R slope gap width price : ℝ,∃ O : Set X,∃ τ : X → ℝ,
    oldL<L ∧ L<t₀ ∧ t₀<R ∧ R<oldR ∧ 0<slope ∧ 0<gap ∧ 0<width ∧ 0<price ∧
      IsOpen O ∧ c∈O ∧ τ c=t₀ ∧ ContDiffOn ℝ ∞ τ O ∧
      ∀ x∈O,τ x∈Ioo L R ∧ ratio (x,τ x)=quadraticSurd q ∧
        ratio (x,L)+gap<quadraticSurd q ∧ quadraticSurd q+gap<ratio (x,R) ∧
        (∀ t∈Icc L R,whereGood (x,t) ∧ slope≤deriv (fun s => ratio (x,s)) t ∧
          (ratio (x,t)=quadraticSurd q ↔ t=τ x) ∧ |t-τ x|≤|ratio (x,t)-quadraticSurd q|/slope) ∧
        ∀ K : ℕ,0<K → ∀ y∈Metric.closedBall (x,τ x) (width/(K:ℝ)^2),
          neg y<0 ∧ ∀ a b : ℕ,a+1≤K →
            price/((a:ℝ)+1)≤|((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y| ∧
            0 < |((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y|

/-- Bring a transverse reference time germ into a joint normalized spectrum.
Every material point in the final open neighborhood shares the same bracket
and the same quadratic target. -/
theorem original_material_time_window (pos neg : D → ℝ) (good : D → Prop) (c : X) (q : ℚ)
    {L t₀ R σ : ℝ} (ltime : L<t₀) (rtime : t₀<R) (slope : 0<σ) (f₀ : ℝ → ℝ)
    (floor : ∀ t∈Icc L R,σ≤deriv f₀ t) (hit : f₀ t₀=quadraticSurd q)
    (germ : (fun t => pos (c,t)/|neg (c,t)|) =ᶠ[𝓝 t₀] f₀)
    («near» : ∀ᶠ y in 𝓝 (c,t₀),good y ∧ neg y<0 ∧ ContDiffAt ℝ ∞ neg y ∧
      ContDiffAt ℝ ∞ (fun v => pos v/|neg v|) y) :
    OriginalMaterialTimeWindow pos neg good c L t₀ R q := by
  let ratio (y : D) := pos y/|neg y|
  let center : D := (c,t₀)
  have at₀ := «near».self_of_nhds
  have floor₀ : σ≤deriv (fun s => ratio (c,s)) t₀ := by
    change σ≤deriv (fun s => pos (c,s)/|neg (c,s)|) t₀
    rw [germ.deriv_eq]
    exact floor _ ⟨ltime.le,rtime.le⟩
  have hd := eventually_partial_deriv_gt_half ratio c t₀ (at₀.2.2.2.of_le (by norm_num))
    (slope.trans_le floor₀)
  have common := «near».and (hd.mono fun y hy => (div_le_div_of_nonneg_right floor₀ (by norm_num : (0:ℝ)≤2)).trans_lt hy)
  rw [nhds_prod_eq] at common
  obtain ⟨Q,hQ,J,hJ,rect⟩ := Filter.eventually_prod_iff.mp common
  obtain ⟨l,r,η,oldL,lt,tr,oldR,hη,low,high,inside⟩ :=
    exists_inner_closed_bracket_at_same_center ltime rtime slope floor (hJ.and germ)
  have left := inside l (left_mem_Icc.mpr (lt.trans tr).le)
  have right := inside r (right_mem_Icc.mpr (lt.trans tr).le)
  have lc : ContinuousAt (fun x => ratio (x,l)) c :=
    (rect hQ.self_of_nhds left.1).1.2.2.2.continuousAt.comp (f := fun x : X => (x,l))
      (continuousAt_id.prodMk continuousAt_const)
  have rc : ContinuousAt (fun x => ratio (x,r)) c :=
    (rect hQ.self_of_nhds right.1).1.2.2.2.continuousAt.comp (f := fun x : X => (x,r))
      (continuousAt_id.prodMk continuousAt_const)
  have lo : ratio (c,l)+η<quadraticSurd q := by rw [show ratio (c,l)=f₀ l from left.2,←hit]; exact low
  have hi : quadraticSurd q+η<ratio (c,r) := by rw [show ratio (c,r)=f₀ r from right.2,←hit]; exact high
  have lnear : ∀ᶠ x in 𝓝 c,ratio (x,l)+η<quadraticSurd q := (lc.add continuousAt_const).eventually (Iio_mem_nhds lo)
  have rnear : ∀ᶠ x in 𝓝 c,quadraticSurd q+η<ratio (x,r) := rc.eventually (Ioi_mem_nhds hi)
  obtain ⟨O,sub,openO,cO⟩ := mem_nhds_iff.mp ((hQ.and lnear).and rnear)
  have point (x : X) (hx : x∈O) (s : ℝ) (hs : s∈Icc l r) :=
    rect (sub hx).1.1 (inside s hs).1
  obtain ⟨τ,sτ,cert⟩ := exists_contDiffOn_bracket_time_of_residual ratio openO l r (quadraticSurd q) (σ/2)
    (half_pos slope) (by
      intro x hx
      have endpoints := sub hx
      have below : ratio (x,l)<quadraticSurd q :=
        (lt_add_of_pos_right (ratio (x,l)) hη).trans endpoints.1.2
      have above : quadraticSurd q<ratio (x,r) :=
        (lt_add_of_pos_right (quadraticSurd q) hη).trans endpoints.2
      obtain ⟨t,ht,target,_,inv⟩ := exists_unique_interior_center_of_deriv_floor
        (f := fun s => ratio (x,s)) (α := quadraticSurd q) (lt.trans tr) (half_pos slope)
        (fun s hs => (point x hx s hs).2.le) below above
      have ht' := Ioo_subset_Icc_self ht
      exact ⟨t,ht,target,inv,(point x hx t ht').1.2.2.2,((half_pos slope).trans (point x hx t ht').2).ne'⟩)
  have base : τ c=t₀ := (((cert c cO).2.2.1 t₀ ⟨lt.le,tr.le⟩).mp (germ.eq_of_nhds.trans hit)).symm
  let bound := -neg center/2
  have bg : 0<bound := half_pos (neg_pos.mpr at₀.2.1)
  have negative : neg center<0 := at₀.2.1
  have below : neg center < -bound := by dsimp only [bound]; linarith only [negative]
  have ng : ∀ᶠ y in 𝓝 center,neg y < -bound := at₀.2.2.1.continuousAt.eventually (Iio_mem_nhds below)
  have grade := original_finite_grade_window pos neg center q bg ng at₀.2.2.2
  have τbase : (c,τ c)=center := Prod.ext rfl base
  have exacts : ∀ᶠ x in 𝓝 c,pos (x,τ x)/|neg (x,τ x)|=quadraticSurd q :=
    Filter.eventually_of_mem (openO.mem_nhds cO) fun x hx => (cert x hx).2.1
  obtain ⟨O',openO',memO',width,price,hw,hp,bands⟩ := grade.moving_centers (fun x => (x,τ x)) c
    τbase (continuousAt_id.prodMk (sτ.contDiffAt (openO.mem_nhds cO)).continuousAt) exacts
  refine ⟨l,r,σ/2,η,width,price,O∩O',τ,oldL,lt,tr,oldR,half_pos slope,hη,hw,hp,openO.inter openO',
    ⟨cO,memO'⟩,base,sτ.mono inter_subset_left,?_⟩
  intro x hx
  rcases hx with ⟨hx,hx'⟩
  obtain ⟨ht,target,unique,inv⟩ := cert x hx
  refine ⟨ht,target,(sub hx).1.2,(sub hx).2,?_,bands x hx'⟩
  intro s hs
  exact ⟨(point x hx s hs).1.1,(point x hx s hs).2.le,unique s hs,inv s hs⟩

/-- The actual phase graph and the exact old time trace supply a common
closed material-time room. The chosen imaginary weight belongs to the same
unscaled physical columns for every nearby material parameter. -/
theorem original_phase_material_time_price
    (P F : D → Cols) (s : ℝ → ℂ) (H₀ : ℝ → Matrix «ι» «ι» ℂ) (c : X) (t₀ : ℝ)
    (good : D → Prop) (localGood : ∀ᶠ y in 𝓝 (c,t₀),good y)
    (smooth : ∀ᶠ y in 𝓝 (c,t₀),ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ F y)
    (ss : ∀ᶠ t in 𝓝 t₀,ContDiffAt ℝ ∞ s t) (small : ‖s t₀‖<1)
    (old : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let V := rightChartColumns (F (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      phaseCompatibilityMatrix U V=0 ∧ (phaseRowGram U V).PosDef ∧ twoColumnGram Z=phaseRowGram U V)
    (q : ℚ) {L R σ : ℝ} (hL : L<t₀) (hR : t₀<R) (hσ : 0<σ)
    (f₀ : ℝ → ℝ) (floor : ∀ t∈Icc L R,σ≤deriv f₀ t) (hit : f₀ t₀=quadraticSurd q)
    (trace : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      spectralRatio (gramCross Z) (gramDet Z)=f₀ t) :
    ∃ (θ : D → ℂ) (H : D → Matrix «ι» «ι» ℂ),
      (∀ᶠ t in 𝓝 t₀,θ (c,t)=s t) ∧
      let U (y : D) := rightChartColumns (P y) (θ y)
      let Z (y : D) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
      OriginalMaterialTimeWindow (fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => spectralMinus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => good y ∧ OriginalMaterialPhaseAt P F θ H y) c L t₀ R q := by
  have irr := (trace.self_of_nhds.trans hit).symm ▸ quadraticSurd_irrational q
  obtain ⟨θ,H,phase,central⟩ := original_material_spectral_germ P F s H₀ c t₀ smooth ss small old irr
  refine ⟨θ,H,central.mono (fun _ h => h.1),?_⟩
  let U (y : D) := rightChartColumns (P y) (θ y)
  let Z (y : D) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let pos (y : D) := spectralPlus (gramCross (Z y)) (gramDet (Z y))
  let neg (y : D) := spectralMinus (gramCross (Z y)) (gramDet (Z y))
  apply original_material_time_window pos neg _ c q hL hR hσ f₀ floor hit
  · filter_upwards [central,trace] with t ht hg
    exact ht.2.2.2.2.trans hg
  · filter_upwards [phase,localGood] with y hy hg
    have hphase := hy
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,negative,_,_,_,sn,sr⟩ := hphase
    exact ⟨⟨hg,hy⟩,negative,sn,sr⟩

#print axioms original_material_time_window
#print axioms original_phase_material_time_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ParameterTransport

open SmallEndpoint Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

open SliceCoordinates NativeStress DirectedMasterFunding _root_.CriticalEmbedding.Endpoint Incidence.ActualCopies Installation.TerminalMetricBudget
open Installation.TerminalShapeBudget Installation.FiniteInstallationFamily
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable {«D» raw z m ρ sf θ d ds ε δ C code}

variable {f : M → ReferenceAmbient n}
open scoped Manifold
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

local notation "bCount" => «D».beforePulse
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open _root_.CriticalEmbedding.Endpoint in
theorem referenceFirstsTransport
    {raw₂ : «D».Inputs → M → ℝ}
    {ψ₀ : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n)) → Fin 2 → M → ℝ}
    {φ₁ φ₂ : M → Fin («D».beforePulse+1) → ℝ}
    (hslow : masterSlowMap (fundedTorusAxis n) raw₂ =
      masterSlowMap (fundedTorusAxis n) raw)
    (hφ : φ₂ = φ₁) :
    let G₁ := characterPhysicalFields (Iso:=Fin «D».ordinaryCount)
      (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let G₂ := characterPhysicalFields (Iso:=Fin «D».ordinaryCount)
      (z.integerRead (fundedTorusAxis n)) (fun j => raw₂ (.inl j))
    (∀ a : RetainedPlanePoint n,
      G₂ (.inl (.inr (.inl a))) = G₁ (.inl (.inr (.inl a)))) →
    (∀ (a : Fin 2) (v : Bank n → ℝ),
      CoupledQuint.bankPotential G₂ a v = CoupledQuint.bankPotential G₁ a v) →
    WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ₀ ε φ₁ →
    WholePaymentFirsts.{_,0,0} «D» z m raw₂ sf d ds C code ψ₀ ε φ₂ := by
  classical
  intro G₁ G₂ hpoint hbank firsts
  subst φ₂
  delta WholePaymentFirsts
  intro G V N Ord W nw iw cw T base L strength e chart inv data
  have hp (a : RetainedPlanePoint n) :
      G (.inl (.inr (.inl a))) = G₁ (.inl (.inr (.inl a))) :=
    hpoint a
  have hb (a : Fin 2) (v : Bank n → ℝ) :
      CoupledQuint.bankPotential G a v = CoupledQuint.bankPotential G₁ a v :=
    hbank a v
  have hF :
      registeredTerminalFourier «D» T z raw₂ inv =
      registeredTerminalFourier «D» T z raw inv := by
    unfold registeredTerminalFourier
    rw [hslow]
  have hOld :
      registeredResidualPairs «D» z G inv data.residual =
      registeredResidualPairs «D» z G₁ inv data.residual := by
    have shift : residualShift «D» G inv = residualShift «D» G₁ inv := by
      funext i j x
      simp only [residualShift, hp]
    simp only [registeredResidualPairs, shift]
  have hPairs :
      registeredMasterPairs (four:=data) «D» m G inv
        (fun a j => ψ₀ (a,.inr j))
        (registeredResidualPairs «D» z G inv data.residual) =
      registeredMasterPairs (four:=data) «D» m G₁ inv
        (fun a j => ψ₀ (a,.inr j))
        (registeredResidualPairs «D» z G₁ inv data.residual) := by
    rw [hOld]
    simp only [registeredMasterPairs, registeredPrivate, hb]
  have hRecvs :
      fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε ψ₀ =
      fundedReceiverPlan (N:=N) (four:=data) «D» G₁ inv ε ψ₀ := by
    simp only [fundedReceiverPlan, invoicePrivate, hb]
  dsimp only
  rw [hF, hPairs, hRecvs]
  exact @firsts N Ord W nw iw cw T base L strength e chart


theorem referenceSmoothParameter
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solution : ContMDiff IM 𝓘(ℝ,Fin (bCount+1) → ℝ) ∞ Φ)
    (equation : ∀ x,couplingOperator ((nativeMeasuring «D»).operator ds) (ε,x) ((Φ) x) =
      fun i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x)
    (observed : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (installedOptionalScalar «D» raw z l)) :
    ∃ raw₂ : «D».Inputs → M → ℝ,
      (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw₂ i)) ∧
      masterSlowMap (fundedTorusAxis n) raw₂ = masterSlowMap (fundedTorusAxis n) raw ∧
      publicScalar (fundedTorusAxis n) z raw₂ = publicScalar (fundedTorusAxis n) z raw ∧
      installedOptionalScalar «D» raw₂ z = installedOptionalScalar «D» raw z ∧
      restoredScalarList pos (fundedTorusAxis n) z m «D».name (fun _ _ => 1) (fun _ _ => 1) raw₂ =
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw ∧
      let G₁ := characterPhysicalFields (Iso := Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
      let G₂ := characterPhysicalFields (Iso := Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw₂ (.inl j))
      (∀ p : RetainedPlanePoint n,G₂ (.inl (.inr (.inl p))) = G₁ (.inl (.inr (.inl p)))) ∧
      (∀ a v,G₂ (.inr (a,v)) = G₁ (.inr (a,v))) := by
  classical
  let base : M → Fin (bCount+1) → ℝ := fun x i =>
    restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
  let sol : M → Fin (bCount+1) → ℝ := Φ
  let A₁ := nativeMeasuring «D»
  let V₁ := Fin (bCount+1) → ℝ
  have hsol : ContMDiff IM 𝓘(ℝ,V₁) ∞ sol := solution
  have hOp : ContMDiff IM 𝓘(ℝ,V₁ →L[ℝ] V₁) ∞ (A₁.operator ds) := by
    exact contMDiff_finsetSum fun i _ => (hds i).smul contMDiff_const
  have hbase : ContMDiff IM 𝓘(ℝ,V₁) ∞ base := by
    have he : (fun x => sol x - ε • (A₁.operator ds x (sol x))) = base :=
      funext (fun x => equation x)
    rw [← he]
    exact hsol.sub ((contMDiff_const : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => ε)).smul
      (hOp.clm_apply hsol))
  have baseRow (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => base x i) :=
    (contMDiff_pi_module_iff.mp hbase) i
  have hold (l : OldLine n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (installedOptionalScalar «D» raw z l) :=
    observed l
  let e : Fin (n/20) ↪ OldLine n :=
    ⟨fun i => .inl ⟨i.val, by omega⟩,
      fun _ _ h => Fin.ext (congrArg (@Fin.val (2*n)) (Sum.inl.inj h))⟩
  let P := (z.oldRows.submatrix e id).map (Int.cast : ℤ → ℝ)
  have hP : P.det ≠ 0 := by
    unfold P
    rw [← Int.cast_det]
    exact_mod_cast z.primeTests.fullMinor e
  let slow := masterSlowMap (fundedTorusAxis n) raw
  let Y := fun x => P.mulVec (slow x)
  have hY (i : Fin (n/20)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => Y x i) := by
    have he : installedOptionalScalar «D» raw z (e i) = (fun x => Y x i) :=
      funext (oldScalar_eq_integer_read (fundedTorusAxis n) z raw (e i))
    rw [← he]
    exact hold _
  have back : (fun x => (P⁻¹).mulVec (Y x)) = slow := by
    funext x
    dsimp only [Y]
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP),Matrix.one_mulVec]
  have hslow : ContMDiff IM 𝓘(ℝ,Fin (n/20) → ℝ) ∞ slow := by
    rw [← back]
    apply contMDiff_pi_module_iff.mpr
    intro j
    change ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => ∑ k, (P⁻¹) j k * Y x k)
    exact contMDiff_finsetSum fun k _ => contMDiff_const.mul (hY k)
  have hinput (a : Fin 2) (j : MasterRegister n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (raw (.inl (basicInput n (Fin «D».ordinaryCount) (RemainingRegister n) a j))) := by
    fin_cases a
    · simpa [slow,masterSlowMap,basicInput] using
        (contMDiff_pi_module_iff.mp hslow) ((fundedTorusAxis n) (.inl j))
    · simpa [slow,masterSlowMap,basicInput] using
        (contMDiff_pi_module_iff.mp hslow) ((fundedTorusAxis n) (.inr (.inl j)))
  let G := characterPhysicalFields (Iso := Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  have hbank (a : Fin 2) (v : Bank n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G (.inr (a,v))) := by
    have he : G (.inr (a,v)) = (fun x => ∑ j, (z.elementary a (v,j) : ℝ) *
        raw (.inl (basicInput n (Fin «D».ordinaryCount) (RemainingRegister n) a j)) x) := by
      funext x
      fin_cases a <;> simp [G,characterPhysicalFields,numericalScalar,linearMaterialPotential,
        characterReadingMatrix,registerCoefficientMatrix,channel,SparseIntegerCharacters.integerRead,
        packCharacterNumbers,basicInput,Fintype.sum_sum_type]
    rw [he]
    exact contMDiff_finsetSum fun j _ => contMDiff_const.mul (hinput a j)
  let rows := fun (A : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ)
      (r : OldLine n → M → ℝ) (t : Fin 2 → M → ℝ) (w : «D».Inputs → M → ℝ) =>
    scalar (m := codeDimension (oldDegree n)) (DenseRewrittenFunding.layout m) z.actualShift A r
      (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * w (.inr (.inl j)) x) t
      (fun a j x => (z.masterScale a : ℝ) * w (.inr (.inr (a,j))) x)
  have hrow (i : FullPositions n pos (Fin «D».ordinaryCount)) :
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ (rows G ρ θ raw i) := by
    rw [← «D».name.apply_symm_apply i]
    exact baseRow («D».name.symm i)
  have hpt (p : RetainedPlanePoint n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (G (.inl (.inr (.inl p)))) := hrow (.inl (.inl p))
  have peel (c : ℝ) (hc : c ≠ 0) (u v w : M → ℝ) (hu : ContMDiff IM 𝓘(ℝ,ℝ) ∞ u)
      (h : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => u x + v x * (c * w x))) :
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => v x * w x) := by
    have he : (fun x => (u x + v x * (c * w x) - u x) * c⁻¹) = (fun x => v x * w x) := by
      funext x
      field_simp [hc] <;> ring
    rw [← he]
    exact (h.sub hu).mul contMDiff_const
  let ρ₂ : OldLine n → M → ℝ := fun _ _ => 1
  let θ₂ : Fin 2 → M → ℝ := fun _ _ => 1
  let raw₂ : «D».Inputs → M → ℝ := fun i =>
    match i with
    | .inl (.inr (.inr (.inr (.inr (.inr _))))) => fun _ => 0
    | .inl j => raw (.inl j)
    | .inr (.inl j) => fun x => ρ j.val.1 x * raw (.inr (.inl j)) x
    | .inr (.inr (a,j)) => fun x => θ a x * raw (.inr (.inr (a,j))) x
  have hs₂ : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw₂ i) := by
    rintro ((j | (j | (u | (p | (i | k))))) | (j | ⟨a,j⟩))
    · simpa [raw₂,basicInput] using hinput 0 j
    · simpa [raw₂,basicInput] using hinput 1 j
    · simpa [raw₂,slow,masterSlowMap] using
        (contMDiff_pi_module_iff.mp hslow) ((fundedTorusAxis n) (.inr (.inr u)))
    · have hp := hpt p
      unfold G at hp
      rw [physical_free_scalar] at hp
      exact hp
    · have hi : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G (.inl (.inr (.inr (.inl i))))) :=
        hrow (.inl (.inr (.inr i)))
      unfold G at hi
      rw [physical_free_scalar] at hi
      exact hi
    · exact contMDiff_const
    · exact peel _ (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
        (fun x => G (.inl (.inl j.val.1)) x - z.actualShift j * G (.inl (.inr (.inl j.val.2))) x)
        (ρ j.val.1) (raw (.inr (.inl j)))
        ((hold j.val.1).sub (contMDiff_const.mul (hpt j.val.2))) (hrow (.inl (.inr (.inl j))))
    · have hnz : (z.masterScale a : ℝ) ≠ 0 := by exact_mod_cast (z.masterPositive a).1.ne'
      exact peel _ hnz
        (linearMaterialPotential (paidFirst (DenseRewrittenFunding.layout m a) j) (fun v => G (.inr (a,v))))
        (θ a) (raw (.inr (.inr (a,j))))
        (linearMaterialPotential_smooth _ _ (hbank a)) (hrow (.inr (a,j)))
  let G₂ := characterPhysicalFields (Iso := Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw₂ (.inl j))
  have eqSlow : masterSlowMap (fundedTorusAxis n) raw₂ = masterSlowMap (fundedTorusAxis n) raw := by
    funext x j
    unfold masterSlowMap
    rcases (fundedTorusAxis n).symm j with k | (k | u) <;> rfl
  have eqOld (l : OldLine n) : G₂ (.inl (.inl l)) = G (.inl (.inl l)) := by
    funext x
    refine (oldScalar_eq_integer_read (fundedTorusAxis n) z raw₂ l x).trans ?_
    rw [eqSlow]
    exact (oldScalar_eq_integer_read (fundedTorusAxis n) z raw l x).symm
  have eqPoint (p : RetainedPlanePoint n) : G₂ (.inl (.inr (.inl p))) = G (.inl (.inr (.inl p))) := by
    unfold G₂ G
    rw [physical_free_scalar,physical_free_scalar]
  have eqIso (i : Fin «D».ordinaryCount) : G₂ (.inl (.inr (.inr (.inl i)))) = G (.inl (.inr (.inr (.inl i)))) := by
    unfold G₂ G
    rw [physical_free_scalar,physical_free_scalar]
  have eqBank (a : Fin 2) (v : Bank n) : G₂ (.inr (a,v)) = G (.inr (a,v)) := by
    funext x
    fin_cases a <;> simp [G₂,G,characterPhysicalFields,numericalScalar,linearMaterialPotential,
      characterReadingMatrix,registerCoefficientMatrix,channel,Fintype.sum_sum_type,raw₂]
  have eqPublic (a : Fin 2) (l : Fin (count n)) (i : Fin 2) :
      publicScalar (fundedTorusAxis n) z raw₂ a l i = publicScalar (fundedTorusAxis n) z raw a l i :=
    eqBank a (.inr (l,i))
  have eqOptional (l : OldLine n) : installedOptionalScalar «D» raw₂ z l = installedOptionalScalar «D» raw z l := eqOld l
  have swapScale (c a b : ℝ) : 1 * (c * (a * b)) = a * (c * b) := by rw [one_mul,mul_left_comm]
  have eqRows : rows G₂ ρ₂ θ₂ raw₂ = rows G ρ θ raw := by
    funext i x
    rcases i with (p | (j | i)) | ⟨a,j⟩
    · exact congrFun (eqPoint p) x
    · simp only [rows,scalar,edgeScalar,Pi.add_apply]
      apply congrArg₂ (· + ·)
      · exact congrArg₂ (fun a b : ℝ => a - z.actualShift j * b)
          (congrFun (eqOld j.val.1) x) (congrFun (eqPoint j.val.2) x)
      · exact swapScale (oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1) (ρ j.val.1 x) (raw (.inr (.inl j)) x)
    · exact congrFun (eqIso i) x
    · simp only [rows,scalar,rewrittenFundedScalar,fundedPaidPotential,linearMaterialPotential,Pi.add_apply]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro v _
        exact congrArg (fun b : ℝ => paidFirst (DenseRewrittenFunding.layout m a) j v * b) (congrFun (eqBank a v) x)
      · exact swapScale (z.masterScale a : ℝ) (θ a x) (raw (.inr (.inr (a,j))) x)
  have eqRestore : restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ₂ θ₂ raw₂ =
      restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw :=
    funext (fun i => congrFun eqRows («D».name i))
  exact ⟨raw₂,hs₂,eqSlow,funext (fun a => funext fun l => funext (eqPublic a l)),
    funext eqOptional,eqRestore,eqPoint,eqBank⟩

theorem referenceSeedSpray
    (seed₀ : UnitReferenceSeed (E := Model) f)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    ∃ B' : M×ℝ → Arr,
      let A := fun (i : Label) (y : M × Icc (0:ℝ) 1) =>
        energyColumnOperator (B' (y.1, (SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ y.2).val)
          (SliceCoordinates.sprayLabel n i))
      let Ω := Stress.referenceNormalSprayGlobalFamily (I := IM) f
        (Prod.fst : M × Icc (0:ℝ) 1 → M) (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) A
      ∃ _hnΩ : ∀ q y i u, Ω q y i u ∈ normalSpace (I := IM) f y.1,
        ContMDiff (𝓘(ℝ,Raw).prod (ModelWithCorners.prod IM (𝓡∂ 1))) 𝓘(ℝ,Raw) ∞
          (fun t : Raw × (M × Icc (0:ℝ) 1) => Ω t.1 t.2) ∧
        (∀ y i, Ω 0 y i = A i y) ∧
        (∀ q y i, seedColumnEnergy (Ω q y i) = (1:ℝ)^2) := by
  let B₀ : M×ℝ → Arr := fun y _ => SmallEndpoint.columnCoordinates (seed₀.columns y.1)
  let A₀ : Label → M × Icc (0:ℝ) 1 → FourEnergy →L[ℝ] Amb :=
    fun _ y => seed₀.columns y.1
  refine ⟨B₀, ?_⟩
  intro A
  have hA : A = A₀ := by
    funext i y
    exact SmallEndpoint.operator_coordinates (seed₀.columns y.1)
  have hπ : ContMDiff (ModelWithCorners.prod IM (𝓡∂ 1)) IM ∞
      (Prod.fst : M × Icc (0:ℝ) 1 → M) := contMDiff_fst
  obtain ⟨sm, initial, energy, normal, _⟩ :=
    Stress.referenceNormalSprayGlobalFamily_spec
      (I := IM) (IY := ModelWithCorners.prod IM (𝓡∂ 1))
      f (Prod.fst : M × Icc (0:ℝ) 1 → M)
      (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) A href imm hπ
      (fun _ _ => zero_lt_one) (fun _ => contMDiff_const)
      (fun _ => contMDiff_const) (fun i => by rw [hA]; exact seed₀.smooth.comp hπ)
      (fun y i => by rw [hA]; exact seed₀.normal y.1)
      (fun y _ => by
        rw [hA]
        change seedColumnEnergy (seed₀.columns y.1) = (1:ℝ)^2
        rw [seed₀.energy, one_pow])
      (id : M × Icc (0:ℝ) 1 → M × Icc (0:ℝ) 1)
      (fun _ _ => ![Stress.fourHarmonicAccelerationColumn 0,
        Stress.fourHarmonicAccelerationVelocity 0])
      (fun _ _ => Stress.fourHarmonicAcceleration_readings.2.2.2.1 0)
      (fun _ _ => rfl) (fun y i => by
        have nr (V : FourEnergy →L[ℝ] Amb) (eV : V = seed₀.columns y.1)
            (hnV : ∀ u, V u ∈ normalSpace (I := IM) f y.1) :
            3 ≤ Module.finrank ℝ (V.codRestrict (normalSpace (I := IM) f y.1) hnV).toLinearMap.range := by
          subst V
          exact seed₀.normal_rank y.1
        exact nr (A i (id y)) (congrFun (congrFun hA i) (id y)) (by
          rw [hA]
          exact seed₀.normal y.1))
  exact ⟨normal, sm, initial, energy⟩

variable {χ : RetainedSite n («D».beforePulse+1) → M → ℝ} {weight : Fin 4 → M → ℝ}
  {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}

theorem referenceSameHeld
    (raw₂ : «D».Inputs → M → ℝ) (ρ₂ : OldLine n → M → ℝ)
    (θ₂ : Fin 2 → M → ℝ)
    (hlist : restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ₂ θ₂ raw₂ =
      restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw)
    (hpub : publicScalar (fundedTorusAxis n) z raw₂ =
      publicScalar (fundedTorusAxis n) z raw)
    {lo hi : ℝ} (k : PaidMark n M lo hi) :
    nativeOriginalHeldOperator «D» raw₂ z m ρ₂ θ₂ d ds δ C code ε k =
    nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k := by
  dsimp only [nativeOriginalHeldOperator]
  rw [hlist,hpub]

theorem referenceSameReceipt
    (raw₂ : «D».Inputs → M → ℝ) (ρ₂ : OldLine n → M → ℝ)
    (θ₂ : Fin 2 → M → ℝ)
    (hlist : restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ₂ θ₂ raw₂ =
      restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw)
    (hpub : publicScalar (fundedTorusAxis n) z raw₂ =
      publicScalar (fundedTorusAxis n) z raw)
    (hold : installedOptionalScalar «D» raw₂ z = installedOptionalScalar «D» raw z)
    (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) :
        receiptInnerDebit «D» raw₂ z m ρ₂ sf θ₂ d ds ε δ C code
          χ weight weak fields (fun _ _ => 1) ratios p t cost =
        receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code
          χ weight weak fields (fun _ _ => 1) ratios p t cost := by
    have henergy :
        materialReferencePulseEnergy «D» raw₂ z m ρ₂ θ₂ ds ε weight weak fields cost =
        materialReferencePulseEnergy «D» raw z m ρ θ ds ε weight weak fields cost := by
      funext x
      dsimp only [materialReferencePulseEnergy, originalPulseRecipe]
      rw [hlist]
    unfold receiptInnerDebit
    rw [henergy]
    dsimp only [materialEnergyDebit, nativeSlowDebit]
    rw [hlist, hpub, hold]

theorem referenceSameSpray
    (raw₂ : «D».Inputs → M → ℝ) (ρ₂ : OldLine n → M → ℝ)
    (θ₂ : Fin 2 → M → ℝ)
    (hlist : restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ₂ θ₂ raw₂ =
      restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw)
    (hpub : publicScalar (fundedTorusAxis n) z raw₂ =
      publicScalar (fundedTorusAxis n) z raw)
    (hold : installedOptionalScalar «D» raw₂ z = installedOptionalScalar «D» raw z)
    :
    ∀ B' : M×ℝ → Arr,
      SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) orderₚ radius₁ B' →
      SliceCoordinates.NativePhysicalSprayAt «D» raw₂ z m ρ₂ sf θ₂ d ds ε δ C code
        (f:=f) orderₚ radius₁ B' := by
    intro B' live
    obtain ⟨hnΩ, smooth, initial, energy, a, ha, ball⟩ := live
    refine ⟨hnΩ, smooth, initial, energy, a, ha, ?_⟩
    intro u hu v
    obtain ⟨rank, onto, deriv⟩ := ball u hu v
    refine ⟨rank, ?_, deriv⟩
    intro target
    obtain ⟨⟨Q,hQ⟩,eq⟩ := onto target
    refine ⟨⟨Q,?_⟩,?_⟩
    · simpa only [originalIntegerHeld, hlist, hpub] using! hQ
    · simpa only [SliceCoordinates.heldCompression, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply,
        originalFourierResidual, originalMaskedOptional, hold] using! eq

/-- A smooth input encoding with the original phase equation and all its
first-order invoices. Both the held operator and every inner debit agree
pointwise. Any full physical spray remains valid at the same columns. -/
theorem smooth_reference_transport
    {ψ₀ : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n)) → Fin 2 → M → ℝ}
    (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ₀ ε Φ)
    (solution : ContMDiff IM 𝓘(ℝ,Fin (bCount+1) → ℝ) ∞ Φ)
    (equation : ∀ x,couplingOperator ((nativeMeasuring «D»).operator ds) (ε,x) ((Φ) x) =
      fun i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x)
    (hOld : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (installedOptionalScalar «D» raw z l)) :
    ∃ y : «D».Inputs → M → ℝ,
      let r : OldLine n → M → ℝ := fun _ _ => 1
      let t : Fin 2 → M → ℝ := fun _ _ => 1
      let base := fun (x : M) (i : Fin (bCount+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name r t y i x
      (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (y j)) ∧
      WholePaymentFirsts.{_,0,0} «D» z m y sf d ds C code ψ₀ ε (solvedScalarFamily (nativeMeasuring «D») ds base ε) ∧
      restoredScalarList pos (fundedTorusAxis n) z m «D».name r t y =
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw ∧
      (∀ k : PaidMark n M lowerₚ upperₚ,
        nativeOriginalHeldOperator «D» y z m r t d ds δ C code ε k =
          nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k) ∧
      (∀ (ratios : Fin «D».beforePulse → ℝ) (p t₀ cost : ℝ),
        receiptInnerDebit «D» y z m r sf t d ds ε δ C code χ weight weak fields
          (fun _ _ => 1) ratios p t₀ cost =
        receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
          (fun _ _ => 1) ratios p t₀ cost) ∧
      (∀ B' : M×ℝ → Arr,
        SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B' →
        SliceCoordinates.NativePhysicalSprayAt «D» y z m r sf t d ds ε δ C code (f:=f) orderₚ radius₁ B') := by
  classical
  obtain ⟨y,hy,hslow,hpub,hread,hlist,hpoint,hbank⟩ := referenceSmoothParameter (raw:=raw)
    («D»:=«D») (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)
    hds solution equation hOld
  refine ⟨y,?_⟩
  intro r t base
  have he : solvedScalarFamily (nativeMeasuring «D») ds base ε = Φ := by
    dsimp only [base,r,t]
    rw [hlist]
  have held (k : PaidMark n M lowerₚ upperₚ) :=
    referenceSameHeld («D»:=«D») (z:=z) (m:=m) (raw:=raw) (ρ:=ρ) (θ:=θ) (d:=d) (ds:=ds)
      (C:=C) (code:=code) (ε:=ε) (δ:=δ) y r t hlist hpub k
  refine ⟨hy,?_,hlist,held,?_,?_⟩
  · refine referenceFirstsTransport («D»:=«D») (raw:=raw) (raw₂:=y) (z:=z) (m:=m)
      (sf:=sf) (d:=d) (ds:=ds) (C:=C) (code:=code) (ε:=ε)
      (ψ₀:=ψ₀) hslow he hpoint ?_ (@firsts)
    intro a v
    simp only [CoupledQuint.bankPotential, linearMaterialPotential, hbank]
  · exact referenceSameReceipt («D»:=«D») (z:=z) (m:=m) (raw:=raw) (ρ:=ρ) (θ:=θ)
      (d:=d) (ds:=ds) (sf:=sf) (C:=C) (code:=code) (ε:=ε) (δ:=δ)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      y r t hlist hpub hread
  · exact referenceSameSpray («D»:=«D») (z:=z) (m:=m) (raw:=raw) (ρ:=ρ) (θ:=θ)
      (d:=d) (ds:=ds) (sf:=sf) (C:=C) (code:=code) (ε:=ε) (δ:=δ) (f:=f)
      y r t hlist hpub hread


variable {g g₀ : CriticalEmbedding.Reference.Draft.Metric n M} {h₇ : 7≤n}
  {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ} {dist : M → M → ℝ} {cb db : ℝ}
  {lim : M → ReferenceAmbient n}

/-- A change of scalar encoding keeps every signed form, every history
debit and all four harmonic columns on the original material solution. -/
theorem regular_history_inputs
    {ψ₀ : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n)) → Fin 2 → M → ℝ}
    (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ₀ ε Φ)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ y : «D».Inputs → M → ℝ,
      let r : OldLine n → M → ℝ := fun _ _ => 1
      let t : Fin 2 → M → ℝ := fun _ _ => 1
      let base := fun (x : M) (i : Fin (bCount+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name r t y i x
      (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (y j)) ∧
      WholePaymentFirsts.{_,0,0} «D» z m y sf d ds C code ψ₀ ε (solvedScalarFamily (nativeMeasuring «D») ds base ε) ∧
      HistoryCoordinates.solvedWindow «D» y z m r t d ds δ C code ε ∧
      HistoryCoordinates.GraphDebitPrices «D» y z m r sf t d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
      ∀ B' : M×ℝ → Arr,
        SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B' →
        SliceCoordinates.NativePhysicalSprayAt «D» y z m r sf t d ds ε δ C code (f:=f) orderₚ radius₁ B' := by
  classical
  have hOld (l : OldLine n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (installedOptionalScalar «D» raw z l) :=
    (prices (fun _ => 0) 0 0 1 zero_lt_one).1.residualPhase l (Finset.mem_univ _)
  obtain ⟨y,hy,firsts₂,hlist,held,receipts,carry⟩ := smooth_reference_transport
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (C:=C) (code:=code) (ε:=ε) (δ:=δ) (ψ₀:=ψ₀) (χ:=χ) (weight:=weight)
    (weak:=weak) (fields:=fields) (f:=f) hds (@firsts) solved.2.1 solved.2.2 hOld
  refine ⟨y,?_⟩
  intro r t base
  refine ⟨hy,@firsts₂,?_,?_,carry⟩
  · refine ⟨?_,?_,?_⟩
    · intro k
      rw [held k]
      exact solved.1 k
    · dsimp only [r,t]
      rw [hlist]
      exact solved.2.1
    · dsimp only [r,t]
      rw [hlist]
      exact solved.2.2
  · intro ratios p t₀ cost hc
    have hdebit : HistoryCoordinates.innerDebit «D» y z m r sf t d ds ε δ C code χ weight weak fields
          (fun _ _ => 1) ratios p t₀ cost =
        HistoryCoordinates.innerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
          (fun _ _ => 1) ratios p t₀ cost :=
      receipts ratios p t₀ cost
    dsimp only
    rw [hdebit]
    exact prices ratios p t₀ cost hc

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ParameterTransport
