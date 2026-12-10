import CriticalEmbedding.Coefficients.OriginalPacketRankStrata
import CriticalEmbedding.Coefficients.JointFirstRank
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # One material parameter with weak cokernel of dimension at most one

In a local material frame the actual compressed Fourier matrix has height
`n-1` and width `2*n-1`. At a fixed marked point every entry can vary
independently through the same finite sphere parameter. The Schur equation
at a pivot of exact rank cuts out the lower-rank matrices locally. Both the
angle and the real pulse coordinate are included in the moving mark.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Function Set Module Bundle Manifold Matrix Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

section LocalRank

variable {k h w : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
local notation "Src" => (Fin k → ℝ) × X

/-- Local projection of the rank-at-most-current-rank locus. Only the
derivative at the nominated parameter and mark is used. The surrounding
reader can use a different projected output fiber at every such point. -/
theorem materialSchur_local_null (U : Set Src) (hU : IsOpen U)
    (read : Src → RectBlock h w) (smooth : ContDiffOn ℝ ∞ read U)
    (s : Src) (hs : s∈U) (onto : Surjective (fderiv ℝ read s))
    (fee : let r := (Matrix.of (read s)).rank
      finrank ℝ X < (h-r)*(w-r)) :
    ∃ N : Set Src, IsOpen N ∧ s∈N ∧ N⊆U ∧
      volume (Prod.fst '' {t∈N | (Matrix.of (read t)).rank ≤ (Matrix.of (read s)).rank})=0 := by
  classical
  let A := Matrix.of (read s)
  let r := A.rank
  obtain ⟨i,j,hinv⟩ := existsInvertibleRectangularPivot A
  let rows := (completeFirstPivot i).choose
  let cols := (completeFirstPivot j).choose
  let split := orderedFirstBlock rows cols
  let chart (t : Src) := split (read t)
  let pivot := rectangularPivotOpen r (h-r) (w-r)
  let O := U∩chart ⁻¹' pivot
  have chartSm : ContDiffOn ℝ ∞ chart U := split.contDiff.comp_contDiffOn smooth
  have openO : IsOpen O := chartSm.continuousOn.isOpen_inter_preimage hU (isOpen_rectangularPivot r (h-r) (w-r))
  have atPivot : chart s∈pivot := by
    have eq : Matrix.of (chart s).1.1=A.submatrix i j := by
      ext l u
      change A (rows (.inl l)) (cols (.inl u))=A (i l) (j u)
      rw [(completeFirstPivot i).choose_spec,(completeFirstPivot j).choose_spec]
    change (Matrix.of (chart s).1.1).det ≠ 0
    rwa [eq]
  have hsO : s∈O := ⟨hs,atPivot⟩
  let normal := rectangularNormal (r := r) (m := h-r) (n := w-r)
  let F := normal ∘ chart
  have smN : ContDiffOn ℝ ∞ normal pivot := contDiffOn_rectangularNormal r (h-r) (w-r)
  have smF : ContDiffOn ℝ ∞ F O := smN.comp (chartSm.mono inter_subset_left) (fun _ ht => ht.2)
  have zero (t : Src) (ht : t∈O) (small : (Matrix.of (read t)).rank≤r) : F t=0 := by
    apply ((rectangularNormalChartSpec (chart t) ht.2).1).mp
    rw [orderedFirstBlock_matrix]
    exact ((Matrix.of (read t)).rank_submatrix_le rows cols).trans small
  have smRead := (smooth.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have smAt := (smN.contDiffAt ((isOpen_rectangularPivot r (h-r) (w-r)).mem_nhds atPivot)).differentiableAt (by simp)
  have derivative : fderiv ℝ F s=(fderiv ℝ normal (chart s)).comp (split.comp (fderiv ℝ read s)) :=
    (smAt.hasFDerivAt.comp s (split.hasFDerivAt.comp s smRead.hasFDerivAt)).fderiv
  have sub : Surjective (fderiv ℝ F s) := by
    rw [derivative]
    exact (rectangularNormalChartSpec (chart s) atPivot).2.1.comp ((orderedFirstBlock_surjective rows cols).comp onto)
  have dim : finrank ℝ Src < k+finrank ℝ (fderiv ℝ F s).toLinearMap.range := by
    rw [LinearMap.range_eq_top.mpr sub,finrank_top,Module.finrank_prod,Module.finrank_fin_fun]
    have hd : finrank ℝ (RectBlock (h-r) (w-r))=(h-r)*(w-r) := by
      change finrank ℝ (Fin (h-r) → Fin (w-r) → ℝ)=_
      rw [Module.finrank_pi_fintype]
      simp
    rw [hd]
    exact Nat.add_lt_add_left fee _
  obtain ⟨V,hV,hsv,_,null⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    openO smF contDiff_fst.contDiffOn hsO (zero s hsO le_rfl) dim
  refine ⟨V∩O,hV.inter openO,⟨hsv,hsO⟩,fun _ ht => ht.2.1,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨ht,small⟩,rfl⟩
  exact ⟨t,⟨ht.1,zero t ht.2 small⟩,rfl⟩

end LocalRank

section Material

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Nrm" => normalSpace (I := IM) f
local notation "Par" => NormalCoefficientParameters n
local notation "Host" => HeldChartMark Model (n/20)
local notation "FC" => Fin (2*n-1) → ℝ
local notation "Ref" => ReferenceAmbient n

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalPacketCorankElectionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (lo hi : ℝ) (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n)) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n)

local notation "Src" => (Fin k → ℝ) × Host
local notation "U₀" => Fin (2*n-1) → Host → StressCoordinateModel n
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "Bop" => originalSlowCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code
local notation "angle" y:max => (fun j : Fin (n/20) => ((Prod.fst (Prod.snd y) j : ℝ) : Real.Angle))

/-- Matrix on an unrestricted chart coordinate for the pulse and the
lifted angles, with the moving normal outputs projected onto the anchor
normal space. It agrees with the actual reading on physical marks. -/
def projectedPacketMatrix (c anchor : M) (fr : U₀) (basis : Basis (Fin (n-1)) ℝ (Nrm anchor))
    (t : Src) : RectBlock (n-1) (2*n-1) :=
  fun i j => basis.coord i ((Nrm anchor).orthogonalProjectionOnto
    (∑ l,frameOptionalRow «D» raw z sf ds b c fr l t.2 (Pi.single j 1) •
      seed.deformed (coord t.1) l ((extChartAt IM c).symm t.2.1) (integerEnergyValue z.oldRows (angle t.2) l)))

/-- All matrix entries vary smoothly in the same parameter and in the
full set of material, angular and pulse coordinates of a local chart. -/
theorem projectedPacketMatrix_smooth (c anchor : M) (fr : U₀) (basis : Basis (Fin (n-1)) ℝ (Nrm anchor))
    (U : Set Host) (inside : U ⊆ (extChartAt IM c).target ×ˢ univ)
    (rows : ∀ i, ContDiffOn ℝ ∞ (frameOptionalRow «D» raw z sf ds b c fr i) U)
    (hf : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Ref) f x)) :
    ContDiffOn ℝ ∞ (projectedPacketMatrix «D» raw z seed sf ds b coord c anchor fr basis) (univ ×ˢ U) := by
  let W : Set Src := univ ×ˢ U
  let inv := (extChartAt IM c).symm
  have foot : ContMDiffOn 𝓘(ℝ,Src) IM ∞ (fun t : Src => inv t.2.1) W :=
    (contMDiffOn_extChartAt_symm c).comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn (fun _ ht => (inside ht.2).1)
  have pars : ContMDiffOn 𝓘(ℝ,Src) 𝓘(ℝ,Par) ∞ (fun t : Src => coord t.1) W :=
    (coord.contDiff.comp contDiff_fst).contMDiff.contMDiffOn
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  let L := (basis.coord i).toContinuousLinearMap.comp (Nrm anchor).orthogonalProjectionOnto
  apply L.contDiff.comp_contDiffOn
  apply ContDiffOn.sum
  intro l _
  have into : MapsTo (fun t : Src => t.2) W U := fun _ ht => ht.2
  have row := ((rows l).comp contDiff_snd.contDiffOn into).clm_apply (contDiffOn_const (c := (Pi.single j 1 : FC)))
  have coeff := ((seed.deformed_smooth hf inj l).comp_contMDiffOn (pars.prodMk foot)).contDiffOn
  have phi : ContDiff ℝ ∞ (fun t : Src => t.2.2.1) := (contDiff_fst.comp contDiff_snd).comp contDiff_snd
  exact row.smul (coeff.clm_apply (((integerEnergyValue_lift_smooth z.oldRows l).comp phi).contDiffOn))

local notation "markOf" x:max y:max p:max => ((x,angle y,p) : PaidMark n M lo hi)
local notation "comb" fr:max y:max => Fintype.linearCombination ℝ (fun j => fr j y)

/-- A material frame parametrizes the actual paid kernel at its own mark.
This identification is independent of the Fourier parameter. -/
theorem originalFrameKernelEquiv (c x : M) (hx : x∈(extChartAt IM c).source)
    (v : Fin (n/20) → ℝ) (p : Icc lo hi) (fr : U₀)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (indep : let y : Host := (extChartAt IM c x,v,p.val)
      LinearIndependent ℝ (fun j => fr j y))
    (spans : let y : Host := (extChartAt IM c x,v,p.val)
      Submodule.span ℝ (range fun j => fr j y)=(nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε y).ker) :
    let y : Host := (extChartAt IM c x,v,p.val)
    let mark := markOf x y p
    ∃ E : FC ≃ₗ[ℝ] (hold mark).ker,
      ∀ u, (E u).val=originalStressFrame b c x hx ((comb fr y) u) := by
  intro y mark
  let e := originalStressFrame b c x hx
  let G := hold mark
  let h := comb fr y
  have image : h.range=(nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε y).ker := (Fintype.range_linearCombination ℝ _).trans spans
  have ker (Q : StressCoordinateModel n) : Q∈(nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε y).ker ↔ e Q∈G.ker := by
    change (nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε y) Q=0 ↔ G (e Q)=0
    constructor
    · intro hQ
      funext j
      exact (nativeIntegerHeldChart_original b c «D» raw z m ρ θ d ds δ C code ε hf hs x hx v p Q j).symm.trans
        (congrArg (fun u : EuclideanSpace ℝ (Fin («D».beforePulse+1)) => u j) hQ)
    · intro hQ
      exact PiLp.ext fun j => (nativeIntegerHeldChart_original b c «D» raw z m ρ θ d ds δ C code ε hf hs x hx v p Q j).trans (congrFun hQ j)
  let L : FC →ₗ[ℝ] G.ker := (e.toLinearEquiv.toLinearMap.comp h).codRestrict G.ker
    (fun u => (ker _).mp (image ▸ ⟨u,rfl⟩ : h u∈(nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε y).ker))
  have hinj : Injective h := linearIndependent_iff_injective_fintypeLinearCombination.mp indep
  have injL : Injective L := fun u v huv => hinj (e.injective (congrArg (fun w : G.ker => w.val) huv))
  have surL : Surjective L := by
    rintro ⟨Q,hQ⟩
    have mem : e.symm Q∈(nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε y).ker := (ker _).mpr (by rwa [e.apply_symm_apply])
    rw [← image] at mem
    obtain ⟨u,hu⟩ := mem
    exact ⟨u,Subtype.ext ((congrArg e hu).trans (e.apply_symm_apply _))⟩
  exact ⟨LinearEquiv.ofBijective L ⟨injL,surL⟩,fun _ => rfl⟩

/-- On a physical mark each projected matrix entry is the corresponding
coordinate of the original Fourier compression, on the original tensor
named by the local held frame. -/
theorem projectedPacketMatrix_entry (c anchor x : M) (hx : x∈(extChartAt IM c).source)
    (v : Fin (n/20) → ℝ) (p : Icc lo hi) (fr : U₀) (basis : Basis (Fin (n-1)) ℝ (Nrm anchor))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) :
    let y : Host := (extChartAt IM c x,v,p.val)
    let mark := markOf x y p
    ∀ (E : FC ≃ₗ[ℝ] (hold mark).ker),
      (∀ u, (E u).val=originalStressFrame b c x hx ((comb fr y) u)) →
      ∀ (a : Fin k → ℝ) i j, projectedPacketMatrix «D» raw z seed sf ds b coord c anchor fr basis (a,y) i j =
        basis.coord i ((Nrm anchor).orthogonalProjectionOnto (((Bop (coord a) mark) (E (Pi.single j 1)) : Nrm x) : Ref)) := by
  intro y mark E hE a i j
  let u : FC := Pi.single j 1
  have row (l) : frameOptionalRow «D» raw z sf ds b c fr l y u=originalMaskedOptional «D» raw z sf ds x l (E u).val := by
    rw [hE]
    exact frameOptionalRow_original «D» raw z sf ds b c hf fr l x hx v p.val u
  apply congrArg (basis.coord i)
  apply congrArg (Nrm anchor).orthogonalProjectionOnto
  change (∑ l, frameOptionalRow «D» raw z sf ds b c fr l y u •
    seed.deformed (coord a) l ((extChartAt IM c).symm (extChartAt IM c x)) (integerEnergyValue z.oldRows (angle y) l)) =
      (Nrm x).subtype ((Bop (coord a) mark) (E u))
  rw [(extChartAt IM c).left_inv hx]
  change _ = (Nrm x).subtype ((∑ l : OldLine n,
    (originalMaskedOptional (I := IM) «D» raw z sf ds x l).toLinearMap.smulRight
      (seed.parameterNormal x (coord a l) (integerEnergyValue z.oldRows (angle y) l))) (E u).val)
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,row] <;> rfl

/-- Projection onto an anchor normal fiber can only decrease the actual
rank. At the anchor this projection is exactly the identity. -/
theorem projectedPacketMatrix_rank (c anchor x : M) (hx : x∈(extChartAt IM c).source)
    (v : Fin (n/20) → ℝ) (p : Icc lo hi) (fr : U₀) (basis : Basis (Fin (n-1)) ℝ (Nrm anchor))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) :
    let y : Host := (extChartAt IM c x,v,p.val)
    let mark := markOf x y p
    ∀ (E : FC ≃ₗ[ℝ] (hold mark).ker), (∀ u, (E u).val=originalStressFrame b c x hx ((comb fr y) u)) →
      ∀ a : Fin k → ℝ, let A := Matrix.of (projectedPacketMatrix «D» raw z seed sf ds b coord c anchor fr basis (a,y))
        A.rank≤finrank ℝ (Bop (coord a) mark).range ∧
          (anchor=x → A.rank=finrank ℝ (Bop (coord a) mark).range) := by
  intro y mark E hE a A
  let L := (Nrm anchor).orthogonalProjectionOnto.toLinearMap.comp (Nrm x).subtype
  let O : (hold mark).ker →ₗ[ℝ] Nrm x := Bop (coord a) mark
  let G := (L.comp O).comp E.toLinearMap
  let b₀ := Pi.basisFun ℝ (Fin (2*n-1))
  have eq : A=LinearMap.toMatrix b₀ basis G := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b₀, Pi.basisFun_apply]
    exact projectedPacketMatrix_entry «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord c anchor x hx
      v p fr basis hf E hE a i j
  have dim : A.rank=finrank ℝ (L.comp O).range := by
    rw [eq,Matrix.rank_eq_finrank_range_toLin _ basis b₀,Matrix.toLin_toMatrix]
    change finrank ℝ ((L.comp O).comp E.toLinearMap).range=_
    exact congrArg (fun S : Submodule ℝ (Nrm anchor) => finrank ℝ S)
      (LinearMap.range_comp_of_range_eq_top (L.comp O) E.range)
  refine ⟨?_,?_⟩
  · rw [dim,LinearMap.range_comp]
    exact Submodule.finrank_map_le L O.range
  · intro hax
    subst anchor
    have hid : L=LinearMap.id := LinearMap.ext fun u => (Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self u
    rwa [hid,LinearMap.id_comp] at dim

/-- The matrix reader on a frame chart is a submersion at each nominated
physical point whose normal fiber is used as the projection anchor.
The perturbation changes only the original coefficient parameter. -/
theorem projectedPacketMatrix_anchor_onto (c x : M) (hx : x∈(extChartAt IM c).source)
    (v : Fin (n/20) → ℝ) (p : Icc lo hi) (fr : U₀) (basis : Basis (Fin (n-1)) ℝ (Nrm x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (κ : ℝ) (hκ : 0<κ) (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d metric lo hi δ C code ε κ)
    (a : Fin k → ℝ) (rank : ∀ i,3≤finrank ℝ (seed.deformed (coord a) i x).toLinearMap.range) :
    let y : Host := (extChartAt IM c x,v,p.val)
    let mark := markOf x y p
    let read := projectedPacketMatrix «D» raw z seed sf ds b coord c x fr basis
    ∀ (E : FC ≃ₗ[ℝ] (hold mark).ker), (∀ u,(E u).val=originalStressFrame b c x hx ((comb fr y) u)) →
      DifferentiableAt ℝ read (a,y) → Surjective (fderiv ℝ read (a,y)) := by
  intro y mark read E hE diff Y
  let byCol (j : Fin (2*n-1)) := basis.equivFun.symm (fun i => Y i j)
  let target := ((Pi.basisFun ℝ (Fin (2*n-1))).constr ℝ byCol).comp E.symm.toLinearMap
  obtain ⟨u,der,_⟩ := originalPacket_held_velocities «D» raw z seed m ρ sf θ d ds ε δ C code mark metric
    (coord a) κ hκ floor rank target 0
  let ds₀ : Src := (coord.symm u,0)
  let ray (t : ℝ) := (a,y)+t•ds₀
  have path : HasDerivAt (fun t : ℝ => read (ray t)) (fderiv ℝ read (a,y) ds₀) 0 :=
    diff.hasFDerivAt.hasLineDerivAt ds₀
  refine ⟨ds₀,?_⟩
  funext i j
  let w := E (Pi.single j 1)
  have first := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp path) i)) j
  have second := (basis.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (der w)
  have readEq (t : ℝ) : read (ray t) i j = basis.coord i (Bop (coord a+t•u) mark w) := by
    have lift : ray t = (a+t•coord.symm u,y) := by simp [ray,ds₀,Prod.smul_mk]
    rw [lift]
    change projectedPacketMatrix «D» raw z seed sf ds b coord c x fr basis (a+t•coord.symm u,y) i j=_
    rw [projectedPacketMatrix_entry «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord c x x hx
      v p fr basis hf E hE, map_add,map_smul,coord.apply_symm_apply]
    exact congrArg (basis.coord i) ((Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self _)
  have along : fderiv ℝ read (a,y) ds₀ i j=basis.coord i (target w) :=
    first.unique (second.congr_of_eventuallyEq (Filter.Eventually.of_forall readEq))
  rw [along]
  change basis.coord i (((Pi.basisFun ℝ (Fin (2*n-1))).constr ℝ byCol) (E.symm (E (Pi.single j 1))))=_
  rw [E.symm_apply_apply, ← Pi.basisFun_apply ℝ (Fin (2*n-1)) j,
    (Pi.basisFun ℝ (Fin (2*n-1))).constr_basis ℝ byCol j]
  exact basis.coord_equivFun_symm i _

/-- Physical points of an exact rank in a given lifted material chart.
The real pulse coordinate is required to be in the original paid interval. -/
def packetRankMarks (rad : ℝ) (c : M) (r : ℕ) : Set Src :=
  {t | coord t.1 ∈ Metric.closedBall (0 : Par) rad ∧ ∃ x∈(extChartAt IM c).source, ∃ p : Icc lo hi,
    t.2.1=extChartAt IM c x ∧ t.2.2.2=p.val ∧ finrank ℝ (Bop (coord t.1) (x,angle t.2,p)).range=r}

/-- The actual exact-rank locus has null parameter projection when the
weak cokernel has dimension at least two, allowing the material point,
all angles, and the pulse to vary jointly. -/
theorem packetRankMarks_projection_null (rad κ : ℝ) (hκ : 0<κ)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d metric lo hi δ C code ε κ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) rad, ∀ i x,3≤finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Ref) f x))
    (c : M) (r : ℕ) (defect : r+2≤n-1) :
    volume (Prod.fst '' packetRankMarks «D» raw z seed m ρ sf θ d ds ε δ C code lo hi coord rad c r)=0 := by
  let bad := packetRankMarks «D» raw z seed m ρ sf θ d ds ε δ C code lo hi coord rad c r
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume bad Prod.fst
  rintro ⟨a,loc,v,ss⟩ ⟨ha,x,hx,p,hy,hp,hR⟩
  dsimp only at hy hp
  subst loc
  subst ss
  let y : Host := (extChartAt IM c x,v,p.val)
  let mark := markOf x y p
  obtain ⟨U,ho,hyU,inside,fr,_,frame,rows,_,_,_,_,_⟩ := frames c x hx v p
  have hdim : finrank ℝ (Nrm x)=n-1 := referenceHorizontalNormal_finrank (I := IM) f
    (by simp [CriticalEmbedding.E]) x (inj x)
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x) hdim
  let read := projectedPacketMatrix «D» raw z seed sf ds b coord c x fr basis
  have smooth := projectedPacketMatrix_smooth «D» raw z seed sf ds b coord c x fr basis U inside rows href inj
  let W : Set Src := univ ×ˢ U
  have openW : IsOpen W := isOpen_univ.prod ho
  have atW : (a,y)∈W := ⟨mem_univ _,hyU⟩
  obtain ⟨E,hE⟩ := originalFrameKernelEquiv «D» raw z m ρ θ d ds ε δ C code lo hi b c x hx v p fr hf hs
    (frame y hyU).1 (frame y hyU).2
  have rd := projectedPacketMatrix_rank «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord c x x hx v p fr basis hf E hE a
  have size : (Matrix.of (read (a,y))).rank=r := (rd.2 rfl).trans hR
  have sur := projectedPacketMatrix_anchor_onto «D» raw z seed m ρ sf θ d ds ε δ C code lo hi metric b coord
    c x hx v p fr basis hf κ hκ floor a (fun i => rank (coord a) ha i x) E hE
    ((smooth.contDiffAt (openW.mem_nhds atW)).differentiableAt (by simp))
  have fee : finrank ℝ Host < ((n-1)-r)*((2*n-1)-r) := by
    have hd : finrank ℝ Host=n+(n/20+1) := by
      simp [HeldChartMark,CriticalEmbedding.E,Module.finrank_prod,Module.finrank_fin_fun]
    rw [hd]
    exact (show n+(n/20+1)<2*(n+2) by omega).trans_le (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨N,hN,hsN,hNW,null⟩ := materialSchur_local_null W openW read smooth (a,y) atW sur (by simpa only [size] using fee)
  refine ⟨N,hN,hsN,measure_mono_null ?_ null⟩
  rintro _ ⟨⟨a',loc',v',ss'⟩,⟨hb,hn⟩,rfl⟩
  obtain ⟨_,x',hx',p',hy',hp',small⟩ := hb
  dsimp only at hy' hp'
  subst loc'
  subst ss'
  let y' : Host := (extChartAt IM c x',v',p'.val)
  have hy'U : y'∈U := (hNW hn).2
  obtain ⟨E',hE'⟩ := originalFrameKernelEquiv «D» raw z m ρ θ d ds ε δ C code lo hi b c x' hx' v' p' fr hf hs
    (frame y' hy'U).1 (frame y' hy'U).2
  have bound := (projectedPacketMatrix_rank «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord
    c x x' hx' v' p' fr basis hf E' hE' a').1
  refine ⟨(a',y'),⟨hn,?_⟩,rfl⟩
  exact bound.trans ((le_of_eq small).trans (le_of_eq size.symm))

/-- A single member of the original finite parameter space works across
every material component, pulse, and angle. Coordinate lifting uses the
existing finite material atlas. -/
theorem ae_originalPacket_corank_le_one (rad κ : ℝ) (hκ : 0<κ)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) rad, ∀ i x,3≤finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Ref) f x)) :
    ∀ᵐ a ∂(volume : Measure (Fin k → ℝ)), coord a∈Metric.closedBall (0 : Par) rad →
      ∀ t : PaidMark n M lo hi, finrank ℝ (Nrm t.1 ⧸ (Bop (coord a) t).range)≤1 := by
  have floor := originalFloor_of_optionalFrames «D» raw z m ρ sf θ d ds ε δ C code metric b κ frames hf hs
  let excluded (c : «D».atlas.centers) (r : ℕ) := Prod.fst '' packetRankMarks «D» raw z seed m ρ sf θ d ds
    ε δ C code lo hi coord rad c.val r
  have each (c : «D».atlas.centers) (r : ℕ) : ∀ᵐ a ∂(volume : Measure (Fin k → ℝ)), r+2≤n-1 → a∉excluded c r := by
    by_cases h : r+2≤n-1
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (packetRankMarks_projection_null «D» raw z seed m ρ sf θ d ds
        ε δ C code lo hi metric b coord rad κ hκ frames floor rank hf hs href inj c.val r h)] with a ha
      exact fun _ => ha
    · exact Filter.Eventually.of_forall fun _ hr => (h hr).elim
  have allRanks (c : «D».atlas.centers) := ae_all_iff.mpr (each c)
  filter_upwards [ae_all_iff.mpr allRanks] with a good
  intro ha t
  rcases t with ⟨x,ζ,p⟩
  let T := Bop (coord a) (x,ζ,p)
  have hdim : finrank ℝ (Nrm x)=n-1 := referenceHorizontalNormal_finrank (I := IM) f
    (by simp [CriticalEmbedding.E]) x (inj x)
  have bill := T.range.finrank_quotient_add_finrank
  change finrank ℝ (Nrm x ⧸ T.range) + finrank ℝ T.range = finrank ℝ (Nrm x) at bill
  rw [hdim] at bill
  by_contra! hard
  change 1<finrank ℝ (Nrm x ⧸ T.range) at hard
  have defect : finrank ℝ T.range+2≤n-1 := by
    rw [Nat.add_comm]
    exact (Nat.add_le_add_right hard _).trans_eq bill
  obtain ⟨c,hx,_⟩ := «D».atlas.covers x
  apply good c (finrank ℝ T.range) defect
  let v : Fin (n/20) → ℝ := fun i => (ζ i).toReal
  let y : Host := (extChartAt IM c.val x,v,p.val)
  have angles : (fun j => (v j : Real.Angle))=ζ := funext fun j => Real.Angle.coe_toReal _
  have rankEq := congrArg (fun γ : Fin (n/20) → Real.Angle =>
    finrank ℝ (Bop (coord a) (x,γ,p)).range) angles
  exact ⟨(a,y),⟨ha,x,hx,p,rfl,rfl,rankEq⟩,rfl⟩

/-- On the elected physical interval and the entire original material
manifold, one common parameter leaves at most one missing output
coordinate in every complete packet frame. A positive-measure parameter
region inside the rank-three ball can be specified before this choice. -/
theorem ElectedPulseGeometry.elect_corank_one (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Ref) f x))
    (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (sub : ∀ a∈P, coord a∈Metric.closedBall (0 : Par) rad) :
    ∃ a∈P, ∀ (t : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)) {q : ℕ}
      (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      (e : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm t.1),
      let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε t
      let R := originalFourierResidual (I := IM) «D» raw z sf ds t.1 (fun i => seed.parameterNormal t.1 (coord a i)) t.2.1
      let S := completePacketOperator names e G R
      let c := finrank ℝ ((Fin q → ℝ) ⧸ S.range)
      c≤1 ∧ finrank ℝ S.ker=n+c ∧ finrank ℝ S.range+c=q := by
  obtain ⟨κ,hκ,geometry,every,_,fields⟩ := geom
  let fixed : M → Icc (materialPulseLower 4) (materialPulseUpper 4) :=
    fun _ => ⟨materialPulseLower 4,le_rfl,(materialPulseInterval 4).2.1.le⟩
  have rank (a : Par) (ha : a∈Metric.closedBall (0 : Par) rad) (i : OldLine n) (x : M) :
      3≤finrank ℝ (seed.deformed a i x).toLinearMap.range := by
    have supply := (fields a ha).1 1 le_rfl fixed (fun _ => 0) 0 0 (fun _ => 1) (fun _ => 0)
    exact (supply.2.2.2.2.1 i x).1
  have ae := ae_originalPacket_corank_le_one «D» raw z seed m ρ sf θ d ds ε δ C code
    (materialPulseLower 4) (materialPulseUpper 4) metric b coord rad κ hκ geometry.2.1 rank hf hs href inj
  have pick (pred : (Fin k → ℝ) → Prop) (h : ∀ᵐ a ∂volume, pred a) : ∃ a∈P, pred a := by
    by_contra none
    apply hP.ne'
    exact measure_mono_null (fun a ha hpa => none ⟨a,ha,hpa⟩) (ae_iff.mp h)
  obtain ⟨a,ha,good⟩ := pick _ ae
  refine ⟨a,ha,?_⟩
  intro t q names e G R S c
  have dims := originalPacket_stratum_dimensions «D» raw z seed m ρ sf θ d ds ε δ C code t metric b names e (coord a) (every t).1
  have co : c=finrank ℝ (Nrm t.1 ⧸ (R.domRestrict G.ker).range) := dims.1
  rw [co]
  exact ⟨good (sub a ha) t,dims.2.2.1,dims.2.1⟩

end Material

#print axioms materialSchur_local_null
#print axioms projectedPacketMatrix_anchor_onto
#print axioms packetRankMarks_projection_null
#print axioms ae_originalPacket_corank_le_one
#print axioms ElectedPulseGeometry.elect_corank_one

end CriticalEmbedding.Coefficients.NativeStress
