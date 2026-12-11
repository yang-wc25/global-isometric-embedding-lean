import CriticalEmbedding.Coefficients.NativeSprayPhysicalRows
import CriticalEmbedding.Coefficients.NativeSmoothSmallEndpoint
import CriticalEmbedding.Stress.ReferenceNormalSprayPhysicalCompression

/-! # One true normal-coefficient spray on the entire material slab

Apply the physical normal-spray theorem to the previously constructed
independent slow field. The closed set on which its approximation is
prescribed is the whole unit pulse slab. Thus the field at the origin
is exactly the elected field. Both value and angular velocity are read
at the same original integer character, and the tested compression is
the original masked Fourier measurement on its original held kernel. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) «D» raw z m ρ θ d ds δ C code ε


open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem sprayTwoReads_independent (v : UnitMark) (i : Label) : LinearIndependent ℝ (sprayTwoReads z v i) :=
  (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).2.2.1 _

theorem sprayTwoReads_continuous (i : Label) (j : Fin 2) : Continuous (fun v : UnitMark => sprayTwoReads z v i j) := by
  let angle (v : UnitMark) := markedIntegerAngle (z.oldRows (ℓ i)) v.2
  have hrow : Continuous (fun t : Fin (n/20) → AddCircle (2*Real.pi) =>
      ∑ l, z.oldRows (ℓ i) l • t l) :=
    continuous_finsetSum _ fun l _ => (continuous_zsmul (z.oldRows (ℓ i) l)).comp (continuous_apply l)
  have char : Continuous angle := hrow.comp continuous_snd
  have htwo : Continuous (fun v : UnitMark => (2:ℕ) • angle v) := by
    simp only [two_nsmul]
    exact char.add char
  have c := Real.Angle.continuous_cos.comp char
  have s := Real.Angle.continuous_sin.comp char
  have c₂ := Real.Angle.continuous_cos.comp htwo
  have s₂ := Real.Angle.continuous_sin.comp htwo
  let u (v : UnitMark) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    ![(angle v).cos,(angle v).sin,((2:ℕ) • angle v).cos,((2:ℕ) • angle v).sin]
  let w (v : UnitMark) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    ![-(angle v).sin,(angle v).cos,-(2*((2:ℕ) • angle v).sin),2*((2:ℕ) • angle v).cos]
  fin_cases j
  · change Continuous (fun v => accelerationEnergyCoordinates (u v))
    apply accelerationEnergyCoordinates.toContinuousLinearEquiv.continuous.comp
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    apply continuous_pi
    intro l
    fin_cases l <;> first | exact c | exact s | exact c₂ | exact s₂
  · change Continuous (fun v => accelerationEnergyCoordinates (w v))
    apply accelerationEnergyCoordinates.toContinuousLinearEquiv.continuous.comp
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    apply continuous_pi
    intro l
    fin_cases l <;> first | exact s.neg | exact c | exact (continuous_const.mul s₂).neg | exact continuous_const.mul c₂

/-- The TB01 compressed map, evaluated on an original held stress,
is the identical physical weak operator, with the old batch order restored.
This holds at every table of genuine normal columns. -/
theorem spray_compression_eq (ord : lo≤hi) (v : UnitMark) (B : Raw)
    (normal : ∀ i t,B i t∈Nrm v.1.1) (Q : (Held ord v).ker) :
    let old : (Hold (sprayMark ord v)).ker := ⟨Q.val,(sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v) ▸ Q.property⟩
    (∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0))) Q =
    wk (fun l => columnCoordinates (B ((sprayLabel n).symm l))) (sprayMark ord v) old := by
  intro old
  let a (l : OldLine n) : Nrm v.1.1 :=
    (originalMaskedOptional (I := IM) «D» raw z sf ds v.1.1 l Q.val) •
      (Nrm v.1.1).orthogonalProjectionOnto (B ((sprayLabel n).symm l) (integerEnergyValue z.oldRows v.2 l))
  calc
    _ = ∑ i : Label,a (ℓ i) := by
      rw [ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      change (Row v i Q.val) • ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0)) = a (ℓ i)
      simp only [a,Equiv.symm_apply_apply]
      apply congrArg (fun w : Nrm v.1.1 => (Row v i Q.val) • w)
      apply Subtype.ext
      change B i (integerEnergyValue z.oldRows v.2 (ℓ i))=_
      exact ((Nrm v.1.1).starProjection_eq_self_iff.mpr (normal i _)).symm
    _ = ∑ l,a l := (sprayLabel n).sum_comp a
    _ = _ := by
      let cols₀ (l : OldLine n) : FourEnergy →ₗ[ℝ] Nrm v.1.1 :=
        ((Nrm v.1.1).orthogonalProjectionOnto.comp
          (energyColumnOperator (columnCoordinates (B ((sprayLabel n).symm l))))).toLinearMap
      change (∑ l, a l) = originalFourierResidual (I := IM) (Y := Nrm v.1.1)
        «D» raw z sf ds v.1.1 cols₀ v.2 Q.val
      refine Eq.trans ?_ (originalFourierResidual_apply (I := IM) (Y := Nrm v.1.1)
        «D» raw z sf ds v.1.1 cols₀ v.2 Q.val).symm
      simp only [a,cols₀,terminalFourierVector,operator_coordinates,ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply,integerEnergyValue,originalMaskedOptional,terminalCovector,
        ContinuousLinearMap.smul_apply,smul_eq_mul]

private theorem spray_compression_clm_iff (ord : lo≤hi) (v : UnitMark) (B : Raw)
    (normal : ∀ i t,B i t∈Nrm v.1.1) :
    Surjective ((∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0))) : (Held ord v).ker →L[ℝ] Nrm v.1.1) ↔
      Surjective (wk (fun l => columnCoordinates (B ((sprayLabel n).symm l))) (sprayMark ord v)) := by
  have same := sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v
  constructor
  · intro h b
    obtain ⟨Q,eq⟩ := h b
    exact ⟨⟨Q.val,same ▸ Q.property⟩,(spray_compression_eq «D» raw z m ρ sf θ d ds ε δ C code ord v B normal Q).symm.trans eq⟩
  · intro h b
    obtain ⟨Q,eq⟩ := h b
    let q : (Held ord v).ker := ⟨Q.val,same.symm ▸ Q.property⟩
    exact ⟨q,(spray_compression_eq «D» raw z m ρ sf θ d ds ε δ C code ord v B normal q).trans eq⟩

theorem spray_compression_surjective_iff (ord : lo≤hi) (v : UnitMark) (B : Raw)
    (normal : ∀ i t,B i t∈Nrm v.1.1) :
    Surjective (∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((B i).codRestrict (Nrm v.1.1) (normal i) (sprayTwoReads z v i 0))) ↔
      Surjective (wk (fun l => columnCoordinates (B ((sprayLabel n).symm l))) (sprayMark ord v)) := by
  simpa only [Surjective, Finset.sum_apply, ContinuousLinearMap.sum_apply] using
    (spray_compression_clm_iff «D» raw z m ρ sf θ d ds ε δ C code ord v B normal)

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

/-- The elected field is fixed at every pulse and material point
while TB01 supplies one raw ball, preserving all ranks, energies and
held epimorphisms together with both harmonic evaluation derivatives. -/
theorem physical_ball_of_elected_field (ord : lo≤hi)
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (V : Set (M×ℝ))
    (slab : (univ:Set M) ×ˢ Icc lo hi ⊆ V) (smooth : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y)
    (rank : ∀ y : Slo,allFourRankThree (B (y.1,y.2.val)))
    (epi : ∀ k : Marks,Surjective (wk (B (k.1,k.2.2.val)) k))
    (hR : ∀ i (y : Slo),0<radius i (y.1,y.2.val)) (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (hheld : ∀ k : Marks,Surjective (Hold k)) :
    NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B := by
  unfold NativePhysicalSprayAt
  intro Ω
  let A := Coeffs B ord
  let r := Rads radius ord
  have inV (y : UnitSlow) : Time ord y∈V := slab ⟨mem_univ _,(sprayPulse lo hi ord y.2).property⟩
  have hB : ContMDiff UnitModel 𝓘(ℝ,Arr) ∞ (fun y : UnitSlow => B (Time ord y)) :=
    smooth.comp_contMDiff (spraySlow_smooth (M := M) ord) inV
  have hA (i) : ContMDiff UnitModel 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A i) :=
    energyColumnOperator.contDiff.contMDiff.comp ((contMDiff_pi_module_iff.mp hB) (ℓ i))
  have oldNormal (i : Label) (y : UnitSlow) (t : FourEnergy) : A i y t∈Nrm y.1 :=
    (normal _ (inV y) _).1 t
  have energy (i : Label) (y : UnitSlow) : seedColumnEnergy (A i y)=r i y ^ 2 := by
    have eq := energyColumn_norm_sq ((A i y).toLinearMap)
    change ‖columnCoordinates (A i y)‖^2=seedColumnEnergy (A i y) at eq
    rw [show columnCoordinates (A i y)=B (Time ord y) (ℓ i) from coordinates_operator _,(normal _ (inV y) _).2] at eq
    exact eq.symm
  have oldRank (i : Label) (y : UnitSlow) : 3≤Module.finrank ℝ (A i y).toLinearMap.range :=
    rank (spraySlow ord y) (ℓ i)
  let φ (i : HeldIndex) (x : M) := Sol x (sprayHeldIndex «D» i)
  let diagonal (i : HeldIndex) (v : UnitMark) :=
    pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord v.1.2).val (sprayHeldIndex «D» i)
  let amp (i : HeldIndex) (v : UnitMark) :=
    siteAmplitude (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) d (sprayHeldIndex «D» i) v.1.1
  let mask (i : Label) (v : UnitMark) := installedOptionalMask «D» sf ds (ℓ i) v.1.1
  have cm : ContMDiff MarkModel IM ∞ (fun v : UnitMark => v.1.1) := contMDiff_fst.fst
  have cd (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (diagonal i) := by
    by_cases eq : sprayHeldIndex «D» i=Fin.last «D».beforePulse
    · simp only [diagonal,pulseDiagonal,if_pos eq]
      exact ((spraySlow_smooth (M := M) ord).snd.comp contMDiff_fst)
    · simp only [diagonal,pulseDiagonal,if_neg eq]
      exact contMDiff_const
  have ca (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (amp i) := (siteAmplitude_contMDiff upperSiteLabel d hinner _).comp cm
  have cq (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (mask i) :=
    (installedOptionalMask_smooth «D» sf ds hflag hsite _).comp cm
  have initial (v : UnitMark) : Surjective ((∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((A i v.1).codRestrict (Nrm v.1.1) (oldNormal i v.1) (sprayTwoReads z v i 0))) : (Held ord v).ker →L[ℝ] Nrm v.1.1) := by
    apply (spray_compression_clm_iff «D» raw z m ρ sf θ d ds ε δ C code ord v _ _).mpr
    have old : (fun l => columnCoordinates (A ((sprayLabel n).symm l) v.1))=B (Time ord v.1) := by
      funext l
      simp only [A,Equiv.apply_symm_apply,coordinates_operator]
    rw [old]
    exact epi (sprayMark ord v)
  have result := referenceNormalSprayGlobalFamily_exists_natural_stress_physical_ball
    (n/20) f href imm r (fun _ _ => (1:ℝ)) A
    (fun i y => hR (ℓ i) (spraySlow ord y)) (fun i => (rad (ℓ i)).comp (spraySlow_smooth (M := M) ord))
    (fun _ => contMDiff_const) (fun i => (hA i).continuous) oldNormal energy oldRank
    (S₀ := univ) (O := univ) isClosed_univ Filter.univ_mem (fun i => (hA i).contMDiffOn)
    (sprayTwoReads z) (sprayTwoReads_continuous z) (sprayTwoReads_independent z) (fun _ _ => rfl)
    (Held ord) Row (count n) (colors n) (masterSlowMap axis raw) (masterSlowMap_smooth axis raw hf)
    φ (fun i => (contMDiff_pi_module_iff.mp hsol) (sprayHeldIndex «D» i))
    (fun a l => sprayMasterRow z a l 0) (fun a l => sprayMasterRow z a l 1)
    (fun i => z.oldRows (ℓ i)) (fun i => recv (sprayHeldIndex «D» i)) diagonal amp mask cd ca cq δ C
    (fun i => Detector (sprayHeldIndex «D» i)) (sprayHeld_surjective «D» raw z m ρ θ d ds ε δ C code ord hheld)
    (1:ℝ) zero_lt_one
    (fun v Q i => sprayHeld_natural «D» raw z m ρ θ d ds ε δ C code ord v Q i)
    (fun v Q i => sprayRow_natural «D» raw z sf ds v Q i) initial
  obtain ⟨A',hn',_,_,eq,_,_,ball⟩ := result
  have same : A'=A := funext fun i => funext fun y => congrFun (eq (mem_univ y)) i
  subst A'
  obtain ⟨hnΩ,sm,origin,allEnergy,a,ha,all⟩ := ball
  refine ⟨hnΩ,?_⟩
  intro G₀
  refine ⟨sm,origin,?_,a,ha,?_⟩
  · intro q y i
    exact allEnergy q y i
  · intro q hq v
    obtain ⟨hRank,hOnto,hd,hD⟩ := all q hq v
    exact ⟨hRank,(spray_compression_clm_iff «D» raw z m ρ sf θ d ds ε δ C code ord v _ _).mp hOnto,hd,hD⟩

#print axioms spray_compression_eq
#print axioms spray_compression_surjective_iff
#print axioms physical_ball_of_elected_field

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
