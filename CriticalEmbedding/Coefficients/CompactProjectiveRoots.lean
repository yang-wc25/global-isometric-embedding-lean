import CriticalEmbedding.Coefficients.SimpleRootNeighborhood
import CriticalEmbedding.Coefficients.OriginalSlowCompression

/-! Compact normalized marks of the actual Fourier compression and their closed root graph. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance compactProjectiveRootsCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

local notation "Compression" => fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (code := code) seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse

open NativeStress

variable {a : NormalCoefficientParameters n} {v : Fin (n/20) → ℝ}
  {l : normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x}
local notation "Root" => fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Hchart" => nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε

theorem fixedSlowRoot_ambient_iff :
    Root a (v,l) ↔ ∀ Q : StressCoordinateModel n,Hchart (extChartAt Iₘ x x,v,pulse.val) Q=0 →
      (∑ i,chartOptionalRow D raw z sf ds b x i (extChartAt Iₘ x x,v,pulse.val) Q *
        inner ℝ l (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i)))=0 := by
  let y : Host := (extChartAt Iₘ x x,v,pulse.val)
  have reading (Q : (Hchart y).ker) : inner ℝ l (Compression a v Q) =
      ∑ i : OldLine n, chartOptionalRow (I := Iₘ) D raw z sf ds b x i y Q.val *
        inner ℝ l (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i)) := by
    rw [fixedSlowCompression_apply,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_smul_right l _ _
  constructor
  · intro h Q hQ
    let q : (Hchart y).ker := ⟨Q,hQ⟩
    exact (reading q).symm.trans (h q)
  · intro h Q
    exact (reading Q).trans (h Q.val Q.property)

theorem fixedSlowRoot_iff_markedFrameSection {fr : Fin (2*n-1) → Host → StressCoordinateModel n}
    (span : let y : Host := (extChartAt Iₘ x x,v,pulse.val)
      Submodule.span ℝ (range fun j => fr j y)=(Hchart y).ker) :
    Root a (v,l) ↔ markedFrameSection seed D raw z sf ds b lo hi x pulse a fr (v,l)=0 := by
  refine ⟨fixedSlowRoot.frame_zero seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a v l fr span,?_⟩
  intro hz
  rw [fixedSlowRoot_ambient_iff]
  let y : Host := (extChartAt Iₘ x x,v,pulse.val)
  let row (i : OldLine n) : Module.Dual ℝ Frm := (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y).toLinearMap
  let L : Module.Dual ℝ Frm := scalarIncidenceVariation row l
    (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle))) (fun i => seed.parameterNormal x (a i))
  have hL : L=0 := (dualEntries (2*n-1)).injective (hz.trans (map_zero _).symm)
  intro Q hQ
  have hm : Q∈(finiteFrameOperator (fun j => fr j y)).toLinearMap.range := by
    rw [finiteFrameOperator_range,span]
    exact hQ
  obtain ⟨w,hew⟩ := hm
  have eq : (∑ i, row i w * inner ℝ l (seed.parameterNormal x (a i)
      (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i)))=0 := by
    simpa only [L,scalarIncidenceVariation_apply,LinearMap.zero_apply] using DFunLike.congr_fun hL w
  change finiteFrameOperator (fun j => fr j y) w=Q at hew
  rw [finiteFrameOperator_apply] at hew
  have evalRow (i : OldLine n) : row i w = chartOptionalRow (I := Iₘ) D raw z sf ds b x i y Q := by
    change frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y w = _
    rw [frameOptionalRow,rowInFrame_apply,hew]
  simpa only [evalRow,y] using eq

theorem fixedSlowRoot_congr_lift (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (w : Ang) (same : (fun j => (v j : Real.Angle))=(fun j => (w j : Real.Angle))) :
    Root a (v,l) ↔ Root a (w,l) := by
  let hx := mem_extChartAt_source (I := Iₘ) x
  have held : Hchart (extChartAt Iₘ x x,v,pulse.val)=Hchart (extChartAt Iₘ x x,w,pulse.val) := by
    apply ContinuousLinearMap.ext
    intro Q
    apply PiLp.ext
    intro j
    rw [nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) b x D raw z m ρ θ d ds δ C ε hf hs x hx v pulse Q j,
        nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) b x D raw z m ρ θ d ds δ C ε hf hs x hx w pulse Q j,same]
  rw [fixedSlowRoot_ambient_iff,fixedSlowRoot_ambient_iff,held,same]
  rfl

include g in
theorem isClosed_fixedSlowRoot_graph (κ : ℝ) (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n)
    (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ) :
    IsClosed {s : Par×(Ang×Nrm x) | Root s.1 s.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨a,v,l⟩ hbad
  obtain ⟨U,ho,hy,_,fr,_,ker,hr,_,_,_,_,_⟩ := frames x x (mem_extChartAt_source (I := Iₘ) x) v pulse
  let y (q : Par×(Ang×Nrm x)) : Host := (extChartAt Iₘ x x,q.2.1,pulse.val)
  let S (q : Par×(Ang×Nrm x)) : Frm := markedFrameSection seed D raw z sf ds b lo hi x pulse q.1 fr q.2
  let O := y ⁻¹' U
  have hY : ContDiff ℝ ∞ y := contDiff_const.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  have op : IsOpen O := ho.preimage hY.continuous
  have sm : ContDiffOn ℝ ∞ S O :=
    fixedMarkProfile_smooth seed x contDiff_fst.contDiffOn (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun j => ((integerEnergyValue_lift_smooth z.oldRows j).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
      (fun i => (hr i).comp hY.contDiffOn (fun _ h => h))
  let V := O∩S ⁻¹' ({0} : Set Frm)ᶜ
  have hv : IsOpen V := sm.continuousOn.isOpen_inter_preimage op isClosed_singleton.isOpen_compl
  have eq (q : Par×(Ang×Nrm x)) (h : q∈O) : Root q.1 q.2 ↔ S q=0 :=
    fixedSlowRoot_iff_markedFrameSection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse (ker _ h).2
  exact ⟨V,fun t ht hit => ht.2 ((eq t ht.1).mp hit),hv,hy,fun zero => hbad ((eq _ hy).mpr zero)⟩

abbrev AngleUnitMarks (p : ℕ) (V : Type*) [NormedAddCommGroup V] :=
  (Fin p → Icc (-Real.pi) Real.pi) × (Metric.sphere (0:V) 1)

def angleUnitRepresentative {p : ℕ} {V : Type*} [NormedAddCommGroup V] (q : AngleUnitMarks p V) : (Fin p → ℝ)×V :=
  (fun j => (q.1 j).val,q.2.val)

theorem continuous_angleUnitRepresentative {p : ℕ} {V : Type*} [NormedAddCommGroup V] :
    Continuous (angleUnitRepresentative : AngleUnitMarks p V → (Fin p → ℝ)×V) :=
  (continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)

include g in
/-- All normalized roots over sufficiently nearby parameters lie in any
chosen open neighborhood of the roots over the given parameter. The
angle box includes both representatives at its cut, and the normal
sphere retains both signs. -/
theorem normalizedRoots_concentrate (κ : ℝ) (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n)
    (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (a₀ : Par) (V : Set (Par×AngleUnitMarks (n/20) (Nrm x))) (openV : IsOpen V)
    (covers : ∀ q,Root a₀ (angleUnitRepresentative q) → (a₀,q)∈V) :
    ∃ U : Set Par,IsOpen U ∧ a₀∈U ∧ ∀ a∈U,∀ q,Root a (angleUnitRepresentative q) → (a,q)∈V := by
  let Z := AngleUnitMarks (n/20) (Nrm x)
  let badWitness : Set (Par×Z) := {t | Root t.1 (angleUnitRepresentative t.2)}∩Vᶜ
  have hC : IsClosed badWitness := ((isClosed_fixedSlowRoot_graph seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).preimage
    (continuous_fst.prodMk (continuous_angleUnitRepresentative.comp continuous_snd))).inter openV.isClosed_compl
  let bad := Prod.fst '' badWitness
  have closed : IsClosed bad := isClosedMap_fst_of_compactSpace _ hC
  refine ⟨badᶜ,closed.isOpen_compl,?_,?_⟩
  · rintro ⟨⟨a,q⟩,⟨hit,miss⟩,rfl⟩
    exact miss (covers q hit)
  · intro a ha q hit
    by_contra miss
    exact ha ⟨(a,q),⟨hit,miss⟩,rfl⟩

/-- Changing an angular lift and multiplying both left data by the same
scalar preserves the zero derivative along every actual moving-kernel curve. -/
theorem heldRootDirection.change_representative (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (v w «ω» : Ang) (l dl : Nrm x) (scale : ℝ)
    (angles : (fun j => (v j : Real.Angle))=(fun j => (w j : Real.Angle)))
    (hit : heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a (v,l) («ω»,dl)) :
    heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a (w,scale•l) («ω»,scale•dl) := by
  let path (v : Ang) (t : ℝ) : Host := kernelFrameAngleLine (extChartAt Iₘ x x,v,pulse.val) «ω» t
  let star (v : Ang) := fun j => (v j : Real.Angle)
  let hx := mem_extChartAt_source (I := Iₘ) x
  have path_eq (u : Ang) (t : ℝ) : path u t=(extChartAt Iₘ x x,u+t•«ω»,pulse.val) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [path,kernelFrameAngleLine]
  have same (t : ℝ) : star (v+t•«ω»)=star (w+t•«ω») := by
    funext j
    change ((v j+t*«ω» j : ℝ) : Real.Angle)=((w j+t*«ω» j : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add,Real.Angle.coe_add,congrFun angles j]
  have H (t : ℝ) : Hchart (path v t)=Hchart (path w t) := by
    apply ContinuousLinearMap.ext
    intro Q
    apply PiLp.ext
    intro j
    rw [path_eq v t,path_eq w t,nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos)
      (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε hf hs x hx (v+t•«ω») pulse Q j,
      nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos)
        (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε hf hs x hx (w+t•«ω») pulse Q j]
    exact congrArg (fun angles₀ : Fin (n/20) → Real.Angle => originalIntegerHeld (I := Iₘ) (M := M)
      (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ θ d ds δ C ε (x,angles₀,pulse) (originalStressFrame (I := Iₘ) b x x hx Q) j) (same t)
  intro q hq kernel
  have old : ∀ᶠ t in 𝓝 (0:ℝ),q t∈(Hchart (path v t)).ker := by
    filter_upwards [kernel] with t ht
    rw [H]
    exact ht
  have hz := hit q hq old
  let obs (u : Ang) (left leftDot : Nrm x) (t : ℝ) := ∑ i,chartOptionalRow (I := Iₘ) D raw z sf ds b x i (path u t) (q t) *
    inner ℝ (left+t•leftDot) (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (torusLine (star u) «ω» t) i))
  change deriv (obs v l dl) 0=0 at hz
  change deriv (obs w (scale•l) (scale•dl)) 0=0
  have eq (t : ℝ) : obs w (scale•l) (scale•dl) t=scale*obs v l dl t := by
    have linear : scale•l+t•(scale•dl)=scale•(l+t•dl) := by rw [smul_add,smul_comm t scale]
    have scaled (u : Nrm x) : inner ℝ (scale • (l+t•dl)) u = scale * inner ℝ (l+t•dl) u :=
      real_inner_smul_left (l+t•dl) u scale
    have periodic (i : OldLine n) : chartOptionalRow D raw z sf ds b x i (path w t)=chartOptionalRow D raw z sf ds b x i (path v t) := by
      rw [path_eq w t,path_eq v t] <;> rfl
    change star v=star w at angles
    simp only [obs,linear,scaled,periodic,angles,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [eq]
  rw [deriv_const_mul_field,hz,mul_zero]

theorem exists_angleUnitRepresentative (v : Ang) (l : Nrm x) (hn : l≠0) :
    ∃ q : AngleUnitMarks (n/20) (Nrm x),
      (fun j => ((angleUnitRepresentative q).1 j : Real.Angle))=(fun j => (v j : Real.Angle)) ∧
      (angleUnitRepresentative q).2=‖l‖⁻¹•l := by
  let s (j : Fin (n/20)) : Icc (-Real.pi) Real.pi := ⟨(v j : Real.Angle).toReal,
    (v j : Real.Angle).neg_pi_lt_toReal.le,(v j : Real.Angle).toReal_le_pi⟩
  have unit : ‖l‖⁻¹•l∈Metric.sphere (0:Nrm x) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  refine ⟨(s,⟨_,unit⟩),?_,rfl⟩
  funext j
  change ((v j : Real.Angle).toReal : Real.Angle) = (v j : Real.Angle)
  exact Real.Angle.coe_toReal (v j : Real.Angle)

local notation "OriginalCompression" => originalSlowCompression (n := n) (M := M) (pos := pos)
  (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds lo hi ε δ C

/-- A failure of surjectivity on the original kernel gives a root in the compact
angle box and unit normal sphere at the same parameter, point, and pulse. -/
theorem originalSlowCompression_surjective_iff_no_unit_root
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : NormalCoefficientParameters n) :
    (∀ ζ : Fin (n/20) → Real.Angle,Surjective (OriginalCompression a (x,ζ,pulse))) ↔
      ∀ q : AngleUnitMarks (n/20) (Nrm x),¬Root a (angleUnitRepresentative q) := by
  have charts (v : Ang) := fixedSlowCompression_original_iff (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse v a hf hs
  constructor
  · intro all q hit
    let v : Ang := (angleUnitRepresentative q).1
    let l : Nrm x := q.2.val
    have onto : Surjective (Compression a v) := (charts v).mpr (all _)
    obtain ⟨Q,hQ⟩ := onto l
    have zero : inner ℝ l (Compression a v Q)=0 := hit Q
    have unit : ‖l‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using q.2.property
    rw [hQ,real_inner_self_eq_norm_sq,unit] at zero
    norm_num at zero
  · intro none ζ
    let angles (j : Fin (n/20)) : Icc (-Real.pi) Real.pi :=
      ⟨(ζ j).toReal,(ζ j).neg_pi_lt_toReal.le,(ζ j).toReal_le_pi⟩
    let v : Ang := fun j => (angles j).val
    have lift : (fun j => (v j : Real.Angle))=ζ := funext fun j => Real.Angle.coe_toReal (ζ j)
    suffices onto : Surjective (Compression a v) by
      have h := (charts v).mp onto
      rwa [lift] at h
    by_contra fail
    let L := (Compression a v).range
    obtain ⟨y,hy⟩ : ∃ y : Nrm x,y∉L := by
      by_contra! full
      exact fail (fun u => full u)
    let l := y-L.starProjection y
    have hl : l≠0 := fun h => hy (L.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
    have orth : l∈Lᗮ := Submodule.sub_starProjection_mem_orthogonal (K := L) y
    have hit : Root a (v,l) := fun Q => (L.mem_orthogonal' l).mp orth _ ⟨Q,rfl⟩
    have unit : ‖l‖⁻¹•l∈Metric.sphere (0 : Nrm x) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hl)]
    apply none (angles,⟨_,unit⟩)
    exact (fixedSlowRoot.rescale_left (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse (inv_ne_zero (norm_ne_zero_iff.mpr hl))).mpr hit

include g in
/-- Elect one parameter from the prescribed positive-measure set. A common open
neighborhood of that parameter keeps the original compression onto at every angle
and excludes every unit root at the fixed material point and pulse. -/
theorem elect_originalSlowCompression_root_free_neighborhood
    (hn : 100≤n) (hinj : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (r κ : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (P : Set (Fin k → ℝ)) (hP : 0<volume P) (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P,∃ U : Set (NormalCoefficientParameters n),IsOpen U ∧ coord p∈U ∧ ∀ a∈U,
      (∀ ζ : Fin (n/20) → Real.Angle,Surjective (OriginalCompression a (x,ζ,pulse))) ∧
        ∀ q : AngleUnitMarks (n/20) (Nrm x),¬Root a (angleUnitRepresentative q) := by
  obtain ⟨p,hp,onto⟩ := elect_originalSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (code := code) seed D raw z m ρ sf θ d ds b g lo hi ε δ C x hn hinj r κ rank frames pulse hf hs coord P hP hsub
  have criterion (a : NormalCoefficientParameters n) := originalSlowCompression_surjective_iff_no_unit_root
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf hs a
  have none := (criterion (coord p)).mp onto
  obtain ⟨U,hU,mem,excludes⟩ := normalizedRoots_concentrate (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse κ frames
    (coord p) ∅ isOpen_empty (fun q hit => (none q hit).elim)
  refine ⟨p,hp,U,hU,mem,?_⟩
  intro a ha
  have noRoot (q : AngleUnitMarks (n/20) (Nrm x)) : ¬Root a (angleUnitRepresentative q) :=
    fun hit => excludes a ha q hit
  exact ⟨(criterion a).mpr noRoot,noRoot⟩

include g in
/-- The original mainline supplies the rank ball, the parameter at each slow
point, and an open neighborhood on which every original angular compression
stays onto. No neighborhood or positive-measure test set is supplied. -/
theorem NativeMainlineWindow.fixedSlow_open_in_ball (hn : 100≤n)
    (href : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (full : NativeMainlineWindow (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) :
    ∃ r : ℝ,0<r ∧
      (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,∀ i x,
        3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
        (1/2 : ℝ)*∑ j : Fin 4,‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2=1) ∧
      ∃ e κ : ℝ,0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
        NativeMainlineGeometry (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
        ∀ (x : M) (pulse : Icc lo hi),∃ a∈Metric.ball (0 : NormalCoefficientParameters n) r,
          ∃ U : Set (NormalCoefficientParameters n),IsOpen U ∧ a∈U ∧ U⊆Metric.ball 0 r ∧
            ∀ p∈U,
              (∀ ζ : Fin (n/20) → Real.Angle,Surjective (originalSlowCompression (n := n) (M := M)
                (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds lo hi ε δ C p (x,ζ,pulse))) ∧
              ∀ q : AngleUnitMarks (n/20) (normalSpace (I := Iₘ) f x),
                ¬fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
                  seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse p (angleUnitRepresentative q) := by
  have solveWindow : ∃ a₀ : ℝ,0<a₀ ∧ ∀ ε∈Ioc 0 a₀,
      ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε) := by
    obtain ⟨_,_,paid⟩ := full
    obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,solve,_⟩ := paid
    refine ⟨a₀,ha₀,?_⟩
    intro ε hε
    exact (solve ε (by rw [abs_of_pos hε.1]; exact hε.2)).1
  obtain ⟨a₀,ha₀,solve⟩ := solveWindow
  obtain ⟨r,hr,rankEnergy,e,κ,he,hκ,works⟩ := NativeMainlineWindow.fixedSlow_in_ball
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi δ C hn href hinj hf full
  refine ⟨r,hr,rankEnergy,min e a₀,κ,lt_min he ha₀,hκ,?_⟩
  intro ε hε
  obtain ⟨geometry,elect⟩ := works ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have smooth := solve ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  refine ⟨geometry,?_⟩
  intro x pulse
  obtain ⟨a,ha,onto⟩ := elect x pulse
  have criterion (p : NormalCoefficientParameters n) := originalSlowCompression_surjective_iff_no_unit_root
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf smooth p
  have none := (criterion a).mp onto
  obtain ⟨U,hU,mem,excludes⟩ := normalizedRoots_concentrate (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse κ
    geometry.2.1 a ∅ isOpen_empty (fun q hit => (none q hit).elim)
  refine ⟨a,ha,U∩Metric.ball 0 r,hU.inter Metric.isOpen_ball,⟨mem,ha⟩,inter_subset_right,?_⟩
  intro p hp
  have noRoot (q : AngleUnitMarks (n/20) (normalSpace (I := Iₘ) f x)) :
      ¬fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse p (angleUnitRepresentative q) :=
    fun hit => excludes p hp.1 q hit
  exact ⟨(criterion p).mpr noRoot,noRoot⟩

#print axioms NativeMainlineWindow.fixedSlow_open_in_ball

/-- Compactness in every mark and every pair of marks turns local
exclusion at the reference parameter into a common parameter neighborhood. -/
theorem compact_mark_eventually {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] [CompactSpace Z]
    (p : P) (test : P×Z → Prop) (atMark : ∀ z,∀ᶠ t in 𝓝 (p,z),test t) :
    ∀ᶠ a in 𝓝 p,∀ z,test (a,z) := by
  let good : Set (P×Z) := {t | test t}
  have inU : ({p}:Set P)×ˢ (univ:Set Z) ⊆ interior good := by
    rintro ⟨a,z⟩ ⟨ha,_⟩
    obtain rfl : a=p := Set.mem_singleton_iff.mp ha
    exact mem_interior_iff_mem_nhds.mpr (atMark z)
  obtain ⟨W,V,hW,_,hp,all,fits⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
    (isCompact_univ : IsCompact (univ:Set Z)) isOpen_interior inU
  filter_upwards [hW.mem_nhds (hp (mem_singleton _))] with a ha
  exact fun z => interior_subset (fits ⟨ha,all (mem_univ z)⟩)

#print axioms isClosed_fixedSlowRoot_graph
#print axioms normalizedRoots_concentrate
#print axioms heldRootDirection.change_representative
#print axioms originalSlowCompression_surjective_iff_no_unit_root
#print axioms elect_originalSlowCompression_root_free_neighborhood
end CriticalEmbedding.Coefficients.FlagStarRows

