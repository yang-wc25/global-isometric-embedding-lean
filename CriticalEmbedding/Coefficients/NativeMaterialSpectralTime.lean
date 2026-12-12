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

open NativeStress DirectedMasterFunding Endpoint Incidence.ActualCopies Installation.TerminalMetricBudget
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

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ParameterTransport
