import CriticalEmbedding.Coefficients.NativeOriginalMovingOrdinary

/-! Continue the precise two right columns and the precise two left
stress columns of a reference angular curve. Both transported frames
agree with the prior functions on the complete reference time germ. -/

noncomputable section
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

section Rows
variable {X H E T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- For an actual left null vector the graph row is recovered from
its orthogonal projection onto the reference cokernel. -/
theorem original_cokernel_graph_recovers (B C : X →L[ℝ] H)
    (pivot : (rankQBlockA B C).IsInvertible) (l : H) (null : ∀ v,⟪l,C v⟫_ℝ=0) :
    schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l)=l := by
  apply (InnerProductSpace.toDual ℝ H).injective
  ext y
  change ⟪schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l),y⟫_ℝ=⟪l,y⟫_ℝ
  rw [schurCokernelGraph_inner,B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right]
  let x := rankQRangeSection B ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y))
  have zero : B.range.orthogonalProjectionOnto (y-C x)=0 := by
    rw [map_sub]
    change B.range.orthogonalProjectionOnto y-(rankQBlockA B C)
      ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y))=0
    rw [pivot.self_apply_inverse,sub_self]
  have mem : y-C x∈B.rangeᗮ := (B.range.orthogonalProjectionOnto_eq_zero_iff).mp zero
  have eq : (schurCokernelProjection B C y:H)=y-C x := by
    calc
      _ = (B.rangeᗮ.orthogonalProjectionOnto (y-C x):H) := by rw [map_sub]; rfl
      _ = _ := congrArg Subtype.val (B.rangeᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y-C x,mem⟩)
  rw [eq,inner_sub_right,null,sub_zero]

/-- Equal Schur residuals transfer both row equations and reproduce
the precise old row on its own slice, for any common pivot. -/
theorem original_schur_pair_transport (B C C' : X →L[ℝ] H)
    (old : (rankQBlockA B C).IsInvertible) (fresh : (rankQBlockA B C').IsInvertible)
    (same : rankQSchur B C'=rankQSchur B C) (r : X) (l : H)
    (right : C r=0) (left : ∀ v,⟪l,C v⟫_ℝ=0) :
    let kr := rankQKernelProjection B r
    let kl := B.rangeᗮ.orthogonalProjectionOnto l
    rankQKernelGraph B C kr=r ∧ schurCokernelGraph B C kl=l ∧
      C' (rankQKernelGraph B C' kr)=0 ∧ ∀ v,⟪schurCokernelGraph B C' kl,C' v⟫_ℝ=0 := by
  intro kr kl
  have rr := rankQKernelGraph_projection_of_mem_ker B C old r right
  have ll := original_cokernel_graph_recovers B C old l left
  refine ⟨rr,ll,?_,?_⟩
  · apply (rankQKernelGraph_mem_ker_iff B C' fresh kr).mpr
    rw [same]
    apply (rankQKernelGraph_mem_ker_iff B C old kr).mp
    change C (rankQKernelGraph B C (rankQKernelProjection B r))=0
    rwa [rr]
  · intro v
    calc
      _ = ⟪kl,rankQSchur B C' (rankQKernelProjection B v)⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C' fresh]
      _ = ⟪kl,rankQSchur B C (rankQKernelProjection B v)⟫_ℝ := by rw [same]
      _ = ⟪schurCokernelGraph B C kl,C v⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C old]
      _ = 0 := by rw [ll]; exact left v

/-- Start with the two entire reference functions along time. The
material and angular variations enter the same smooth graph. Smooth
input curves may have any number of reference time parameters. -/
theorem transport_original_ordinary_rows (A : E → X →L[ℝ] X →L[ℝ] H)
    (U : Set E) (opened : IsOpen U) (z₀ : E) (inU : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL)))
    (time : T) (displ : T → K) (r : T → Fin 2 → X) (l : T → Fin 2 → H) (atTime : displ time=0)
    (curve : ∀ᶠ t in 𝓝 time,ContDiffAt ℝ ∞ displ t ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A z₀ (ξ+(displ t:X)) (r t i)=0) ∧
      ∀ i v,⟪l t i,A z₀ (ξ+(displ t:X)) v⟫_ℝ=0) :
    ∃ (δ : E×T → K) (right : E×T → Fin 2 → X) (left : E×T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time,δ (z₀,t)=displ t ∧ right (z₀,t)=r t ∧ left (z₀,t)=l t) ∧
      ∀ᶠ z in 𝓝 (z₀,time),
        let B := A z.1 (ξ+(δ z:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ δ z ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
          (∀ i,B (right z i)=0) ∧ (∀ i v,⟪left z i,B v⟫_ℝ=0) ∧
          finrank ℝ B.ker=finrank ℝ (A z₀ (ξ+(displ z.2:X))).ker := by
  let B := A z₀ ξ
  obtain ⟨θ,fix,«near»⟩ := original_moving_schur_chart A U opened z₀ inU smooth ξ K onto
  let argument (z : E×T) := (z.1,displ z.2)
  let δ (z : E×T) := θ (argument z)
  let C (z : E×T) := A z.1 (ξ+(δ z:X))
  let C₀ (t : T) := A z₀ (ξ+(displ t:X))
  let right (z : E×T) (i : Fin 2) := rankQKernelGraph B (C z) (rankQKernelProjection B (r z.2 i))
  let left (z : E×T) (i : Fin 2) := schurCokernelGraph B (C z) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
  have src : Tendsto argument (𝓝 (z₀,time)) (𝓝 (z₀,(0:K))) := by
    simpa only [argument,atTime] using
      (continuousAt_fst.prodMk (curve.self_of_nhds.1.continuousAt.comp
        (continuousAt_snd : ContinuousAt Prod.snd (z₀,time)))).tendsto
  have hlocal := src.eventually «near»
  have hcurve := (continuous_snd.tendsto (z₀,time)).eventually curve
  have hdata : ∀ᶠ z : (E×T) in 𝓝 (z₀,time),
      ∀ i,rankQKernelGraph B (C₀ z.2) (rankQKernelProjection B (r z.2 i))=r z.2 i ∧
        schurCokernelGraph B (C₀ z.2) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))=l z.2 i ∧
        C z (right z i)=0 ∧ ∀ v,⟪left z i,C z v⟫_ℝ=0 := by
    filter_upwards [hlocal,hcurve] with z hz hc
    have row (i : Fin 2) := original_schur_pair_transport B (C₀ z.2) (C z)
      hz.2.2.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 (r z.2 i) (l z.2 i) (hc.2.2.2.1 i) (hc.2.2.2.2 i)
    exact row
  refine ⟨δ,right,left,?_,?_⟩
  · have line := (continuous_const.prodMk continuous_id :
        Continuous (fun t : T => (z₀,t))).continuousAt (x := time)
    have fixed : ∀ᶠ t in 𝓝 time,θ (z₀,displ t)=displ t := by
      exact curve.self_of_nhds.1.continuousAt.tendsto.eventually
        (show ∀ᶠ a in 𝓝 (displ time),θ (z₀,a)=a from atTime.symm ▸ fix)
    filter_upwards [fixed,line.tendsto.eventually hdata] with t ht rows
    have eq : C (z₀,t)=C₀ t := congrArg (fun a : K => A z₀ (ξ+(a:X))) ht
    refine ⟨ht,funext (fun i => ?_),funext (fun i => ?_)⟩
    · change rankQKernelGraph B (C (z₀,t)) _=r t i
      rw [eq]
      exact (rows i).1
    · change schurCokernelGraph B (C (z₀,t)) _=l t i
      rw [eq]
      exact (rows i).2.1
  · filter_upwards [hlocal,hcurve,hdata] with z hz hc rows
    have sd : ContDiffAt ℝ ∞ δ z := hz.2.1.comp z
      (contDiffAt_fst.prodMk (hc.1.comp z contDiffAt_snd))
    have sc : ContDiffAt ℝ ∞ C z := ((smooth.contDiffAt (opened.mem_nhds hz.1)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z sd))
    have lifts (i : Fin 2) := schur_lifted_pair_smooth B C
      (fun z : E×T => B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
      (fun z : E×T => rankQKernelProjection B (r z.2 i)) z sc
      (B.rangeᗮ.orthogonalProjectionOnto.contDiff.contDiffAt.comp z ((hc.2.2.1 i).comp z contDiffAt_snd))
      ((rankQKernelProjection B).contDiff.contDiffAt.comp z ((hc.2.1 i).comp z contDiffAt_snd)) hz.2.2.2.1
    exact ⟨hz.1,sd,fun i => (lifts i).1,fun i => (lifts i).2,fun i => (rows i).2.2.1,
      fun i => (rows i).2.2.2,hz.2.2.2.2.2.2⟩

/-- Transport rows in an arbitrary presentation of the right kernel and
left pairings. The coordinate space may vary with the base point. -/
private theorem transport_presented_rows {Y : E → Type*}
    [∀ p, AddCommGroup (Y p)] [∀ p, Module ℝ (Y p)]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c ∈ U) (smooth : ContDiffOn ℝ ∞ A U)
    (K : Submodule ℝ X) (u : X) (time : T) (ψ : T → K)
    (r : T → Fin 2 → X) (l : T → Fin 2 → H)
    (normal : Surjective ((rankQNormalBlock (A c (u + (ψ time : X)))).comp ((A c).comp K.subtypeL)))
    (R : ∀ p, p ∈ U → X → Submodule ℝ X) (cot : ∀ p, p ∈ U → X ≃ₗ[ℝ] Y p)
    (polar : ∀ p, p ∈ U → X → Y p → H → ℝ)
    (ker : ∀ p (h : p ∈ U) ξ, (A p ξ).ker = R p h ξ)
    (pair : ∀ p (h : p ∈ U) ξ v z, ⟪z, A p ξ v⟫_ℝ = polar p h ξ (cot p h v) z)
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u + (ψ t : X)
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, cot c hc (r t i) ∈ (R c hc ξ).map (cot c hc).toLinearMap) ∧
      ∀ i η, polar c hc ξ η (l t i) = 0) :
    ∃ (angle : E × T → X) (right : E × T → Fin 2 → X) (left : E × T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time, angle (c,t) = u + (ψ t : X) ∧ right (c,t) = r t ∧ left (c,t) = l t) ∧
      ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1 ∈ U,
        ContDiffAt ℝ ∞ angle y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
        finrank ℝ (R y.1 h (angle y)) = finrank ℝ (R c hc (u + (ψ y.2 : X))) ∧
        (∀ i, right y i ∈ R y.1 h (angle y)) ∧
        (∀ i, cot y.1 h (right y i) ∈ (R y.1 h (angle y)).map (cot y.1 h).toLinearMap) ∧
        ∀ i η, polar y.1 h (angle y) η (left y i) = 0 := by
  let ξ (t : T) := u + (ψ t : X)
  let inc (t : T) := ψ t - ψ time
  have eq (t : T) : ξ time + (inc t : X) = ξ t := by
    change (u + (ψ time : X)) + ((ψ t - ψ time : K) : X) = u + (ψ t : X)
    rw [Submodule.coe_sub]
    abel
  have reference : ∀ᶠ t in 𝓝 time, ContDiffAt ℝ ∞ inc t ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, A c (ξ time + (inc t : X)) (r t i) = 0) ∧
      ∀ i v, ⟪l t i, A c (ξ time + (inc t : X)) v⟫_ℝ = 0 := by
    filter_upwards [ref] with t h
    rw [eq]
    refine ⟨h.1.sub contDiffAt_const, h.2.1, h.2.2.1, ?_, ?_⟩
    · intro i
      obtain ⟨v, hv, ev⟩ := h.2.2.2.1 i
      have e : v = r t i := (cot c hc).injective ev
      change r t i ∈ (A c (ξ t)).ker
      rw [ker c hc (ξ t), ← e]
      exact hv
    · intro i v
      rw [pair c hc (ξ t) v (l t i)]
      exact h.2.2.2.2 i (cot c hc v)
  obtain ⟨χ, rights, lefts, fixed, vary⟩ :=
    transport_original_ordinary_rows A U opened c hc smooth (ξ time) K normal
      time inc r l (sub_self _) reference
  let dir (y : E × T) := ξ time + (χ y : X)
  refine ⟨dir, rights, lefts, ?_, ?_⟩
  · filter_upwards [fixed] with t h
    exact ⟨(congrArg (fun a : K => ξ time + (a : X)) h.1).trans (eq t), h.2⟩
  · filter_upwards [vary] with y h
    obtain ⟨hy, hχ, hr, hl, rz, lz, dim⟩ := h
    have member (i : Fin 2) : rights y i ∈ R y.1 hy (dir y) := by
      rw [← ker y.1 hy (dir y)]
      exact rz i
    refine ⟨hy, contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp y hχ), hr, hl,
      ?_, member, fun i => ⟨_, member i, rfl⟩, ?_⟩
    · rw [← ker y.1 hy (dir y), ← ker c hc (u + (ψ y.2 : X))]
      rw [eq y.2] at dim
      exact dim
    · intro i η
      obtain ⟨v, rfl⟩ := (cot y.1 hy).surjective η
      exact (pair y.1 hy (dir y) v (lefts y i)).symm.trans (lz i v)

end Rows

theorem OriginalOpeningReserve.map_in_ball {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
    {P V : (ℝ×ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix «ι» (Fin 2) ℝ} {b : Fin 2 → Fin 2 → ℝ}
    {g h : ℝ×ℝ → Prop} {δ : ℝ} (bought : OriginalOpeningReserve P V b g δ)
    (keep : ∀ y∈Metric.ball ((0,0):ℝ×ℝ) δ,g y → h y) : OriginalOpeningReserve P V b h δ := by
  obtain ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,«on»,tail⟩ := bought
  refine ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,?_,tail⟩
  intro s hs
  have small : (p,s)∈Metric.ball ((0,0):ℝ×ℝ) δ := by
    have hpos : 0<s := hL.trans_le hs.1
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos hpos] using
      max_lt pb (hs.2.trans_lt Rb)
  exact ⟨keep _ small («on» s hs).1,(«on» s hs).2⟩

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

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
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

set_option quotPrecheck false
local notation "Nrm" => normalSpace (I := IM) f
local notation "ProbeCoordinates" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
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
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)



local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "MarkForms" c:arg => Forms b P (MarkAt (c).1 (c).2)
local notation:max "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation:max "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

set_option quotPrecheck true

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Joint functions of the real sphere parameter, material mark and
reference time. The same left coefficients are read through the
original moving stress kernel isomorphism. -/
def MaterialKernelPatch.originalMovingRows
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (time : T) (ξ : T → Cov) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm) : Prop :=
  ∃ (angle : ChartParam×T → Cov) (right : ChartParam×T → Fin 2 → Cov)
      (left : ChartParam×T → Fin 2 → LeftSpace c hc imm),
    (∀ᶠ t in 𝓝 time,angle (c,t)=ξ t ∧ right (c,t)=r t ∧ left (c,t)=l t) ∧
    ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1∈P.rawSource,
      let Q := fun i => (MarkTensor y.1 h imm) (P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 h imm
        ((MarkRiesz c hc imm).symm (left y i)))
      let original := (rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y)).map (MarkCot y.1 h).toLinearMap
      let mark := sprayMark ord (μ y.1.2)
      ContDiffAt ℝ ∞ angle y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
      finrank ℝ (rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y))=
        finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
      (∀ i,right y i ∈ rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y)) ∧
      (∀ i,(MarkCot y.1 h) (right y i)∈original) ∧
      ∀ i η,originalPolarRow mark.1 ((MarkCot y.1 h) (angle y)) η (Q i).val=0

/-- Both original null equations and all three functions are preserved
along the reference angular curve. The nearby material operator is
supplied by the physical spray. -/
theorem MaterialKernelPatch.original_moving_rows_of_reference
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (K : Submodule ℝ Cov) (u : Cov)
    (time : T) (ψ : T → K) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (square : finrank ℝ (MarkCmp c hc imm).ker=finrank ℝ Cov)
    (onto : Surjective (intrinsicTerminalSchur (MarkForms c) K (MarkCmp c hc imm) (u+(ψ time:Cov))))
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u+(ψ t:Cov)
      let right := (rightAt (MarkForms c) (MarkCmp c hc imm) ξ).map (MarkCot c hc).toLinearMap
      let Q := fun i => (MarkTensor c hc imm) ((MarkRiesz c hc imm).symm (l t i))
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) t) ∧ (∀ i,(MarkCot c hc) (r t i)∈right) ∧
        ∀ i η,originalPolarRow (sprayMark ord (μ c.2)).1 ((MarkCot c hc) ξ) η (Q i).val=0) :
    P.originalMovingRows b c hc imm time (fun t => u+(ψ t:Cov)) r l := by
  let C₀ := MarkCmp c hc imm
  let riesz := MarkRiesz c hc imm
  let ξ (t : T) := u+(ψ t:Cov)
  obtain ⟨A,sA,center,read,_⟩ := P.fixed_value_direction_field b width spray c.1 c.2 hc imm hf hflag hsite
  have normal : Surjective ((rankQNormalBlock (A c (ξ time))).comp ((A c).comp K.subtypeL)) := by
    rw [center]
    exact (original_schur_normal_onto_iff (MarkForms c) C₀ square K (ξ time)).mpr onto
  have eval (p : ChartParam) (h : p∈P.rawSource) (χ v : Cov) (z : LeftSpace c hc imm) :
      ⟪z,A p χ v⟫_ℝ = originalPolarRow (sprayMark ord (μ p.2)).1 ((MarkCot p h) χ) ((MarkCot p h) v)
        ((MarkTensor p h imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z))).val := by
    have pair := originalOpeningRiesz_pair (MarkForms c) C₀ (riesz.symm z) (A p χ v)
    rw [show originalOpeningRiesz (MarkForms c) C₀ (riesz.symm z)=z from riesz.apply_symm_apply z] at pair
    rw [pair,(read p.1 p.2 h χ).2]
    exact (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) h imm).choose_spec.1 _ χ v
  refine transport_presented_rows (Y := fun p : ChartParam => TangentSpace IM (μ p.2).1.1 →L[ℝ] ℝ)
    A P.rawSource P.raw_submersion.1 c hc sA K u time ψ r l normal
    (fun p h χ => rightAt (MarkForms p) (MarkCmp p h imm) χ) (fun p h => MarkCot p h)
    (fun p h χ η z => originalPolarRow (sprayMark ord (μ p.2)).1 ((MarkCot p h) χ) η
      ((MarkTensor p h imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z))).val)
    (fun p h χ => (read p.1 p.2 h χ).1) eval ?_
  simpa only [P.varyingStressEquiv_self] using ref

set_option quotPrecheck false
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "AtMark" t:arg => sprayMark ord (μ t)




open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}


local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "AtNative" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "AtCot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)



local notation:max "TrueCov" w:arg => (TangentSpace IM (μ (w).1.2).1.1 →L[ℝ] ℝ)

set_option quotPrecheck true


/-- For every angular radius, keep the newly transported rows, the
full projective chart and the old spectral eigenvalues at the very same
positive opening and time. The right and left frames on the reference
slice agree as functions of both reference variables. -/
theorem MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧
        ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    let u := L.u j w
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (W_at w) (C_at w hx) (u+(x:Cov)))=2}
    ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
      ∃ (ψ : ℝ×ℝ → Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → LeftSpace w.1 hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let ξ (t : ℝ×ℝ) := u+(ψ t:Cov)
        let tab (y : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2)
          (basis w.1.2) (ξ y) (r y) (l y)
        let chart := (originalAngularChart pivot u gauge).trans (AtCot w hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
          ![Pi.single 0 (1:ℝ),d₂] (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x ∧
              P.originalMovingOrdinaryAt b w.1 hx imm pivot (ξ y)
                ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign ∧
              P.originalMovingRows b w.1 hx imm y ξ r l) α := by
  intro u ordinary
  obtain ⟨gauge,U,openU,origin,_,_,_,_,_,branch⟩ :=
    L.moving_quadratic_reserve_of_winning_group w hw hx j width spray hflag hsite hf names normal basis schur good
  obtain ⟨ψ,r,l,d₂,hd₂,_,a₀,c₀,c₁,rad,gain,ind,pr,pg,low,rows,buy⟩ := branch
  refine ⟨gauge,U,openU,origin,ψ,r,l,d₂,hd₂,?_⟩
  intro α hα
  refine OriginalOpeningReserve.mono_radius (β := α) ?_ (min_le_left α rad)
  apply (buy α hα).map_in_ball
  intro y small field
  have loc : Metric.ball ((0,0):ℝ×ℝ) rad∈𝓝 y :=
    Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_right α rad) small)
  have ref := loc.mono fun t ht => rows.2 t ht
  have square := (AtStress w hx).finrank_eq.symm.trans
    (RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j)
  obtain ⟨angular,physical⟩ := field.1
  obtain ⟨_,_,_,_,_,_,_,regular⟩ := physical
  exact ⟨angular.1,angular.2,field.2,
    P.original_moving_rows_of_reference b width spray w.1 hx imm hf hflag hsite Tang u y ψ r l square regular ref⟩

end Program

end MaterialPatchProofs

#print axioms original_cokernel_graph_recovers
#print axioms transport_original_ordinary_rows
#print axioms MaterialKernelPatch.original_moving_rows_of_reference
#print axioms MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group
#print axioms original_schur_pair_transport
#print axioms OriginalOpeningReserve.map_in_ball

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
