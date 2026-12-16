import CriticalEmbedding.Coefficients.NativeSpatialOperatorPrice
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Installation.Bridges
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Pure finite-dimensional unit-kernel transport, mean reader decomposition,
compact full-row-rank stability, and weighted spatial/dilated jet prices
extracted along a clean dependency boundary from `NativeOriginalMaterialSpectralRoom`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup ContinuousLinearMap.toNormedSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Stress NativeStress KernelTransport Installation Continuation
open Endpoint Convergence NewBatch09

section UnitKernelTransport

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- A single perturbation radius stays in the open set of surjective shapes
on the whole compact family. It also applies when that family is empty. -/
theorem compact_full_row_rank_radius (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → Surjective F := by
  classical
  let U : Set (S₁→L[ℝ] N₁) := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have patch (i : K) : ∃ r>0,Metric.ball i.val r⊆U := Metric.mem_nhds_iff.mp
    (opened.mem_nhds (show i.val∈U from onto _ i.property))
  choose radius positive within using patch
  let balls (i : K) := Metric.ball i.val (radius i/2)
  have cover : K⊆⋃ i : K,balls i := by
    intro C hC
    exact mem_iUnion.mpr ⟨⟨C,hC⟩,Metric.mem_ball_self (half_pos (positive _))⟩
  obtain ⟨I,sub⟩ := compact.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) cover
  obtain ⟨δ₁,hδ,small⟩ := positive_floor_on_finset (fun i => radius i/2)
    (fun i => half_pos (positive i)) I
  refine ⟨δ₁,hδ,?_⟩
  intro C hC F close
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub hC)
  apply within i
  apply Metric.mem_ball.mpr
  calc
    dist F i.val ≤ dist F C+dist C i.val := dist_triangle _ _ _
    _ < radius i/2+radius i/2 :=
      add_lt_add_of_le_of_lt ((show dist F C≤δ₁ by simpa only [dist_eq_norm] using close).trans
        (small i hi)) (Metric.mem_ball.mp mem)
    _ = radius i := add_halves _


/-- The two linear operators that act on an arbitrary full stress demand.
The first gives the actual row coefficient. The second restricts the same
demand to the weighted kernel projection. -/
def completeMeanReaders (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁) :
    (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ N₁) × (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ S₁) :=
  ((ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip (metricRowRightInverse metric F),
   (ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip (metricKernelProjection metric F))

theorem completeMeanReaders_apply (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    (completeMeanReaders metric F).1 demand=metricRowCoefficient metric F demand ∧
    (completeMeanReaders metric F).2 demand=demand.comp (metricKernelProjection metric F) :=
  ⟨rfl,rfl⟩

/-- The unscaled coefficient and the residual demand on the kernel add to
the original full demand on each stress, including those outside the kernel. -/
theorem completeMeanReaders_decompose (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) (Q : S₁) :
    (completeMeanReaders metric F).1 demand (F Q) +
      (completeMeanReaders metric F).2 demand Q=demand Q := by
  change demand (metricRowRightInverse metric F (F Q))+
    demand (Q-metricRowRightInverse metric F (F Q))=demand Q
  rw [map_sub]
  abel

/-- Part of the same full demand carried by the rows, pulled back to the
whole stress space. -/
def fullRowDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  (metricRowCoefficient metric F demand).comp F

/-- Part of that demand evaluated on the actual weighted kernel projection. -/
def fullKernelDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  demand.comp (metricKernelProjection metric F)

theorem fullDemandParts_sum (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand := by
  ext Q
  exact completeMeanReaders_decompose metric F demand Q

/-- The two pieces are exact on the full row and on its kernel. The row
piece gives the identical coefficient of the normal position. -/
theorem fullDemandParts_exact (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁)
    (onto : Surjective F) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand ∧
    (∀ Q∈F.ker,fullRowDemand metric F demand Q=0 ∧ fullKernelDemand metric F demand Q=demand Q) ∧
    metricRowCoefficient metric F (fullRowDemand metric F demand)=metricRowCoefficient metric F demand ∧
    metricRowCoefficient metric F (fullKernelDemand metric F demand)=0 := by
  let R := metricRowRightInverse metric F
  have right : Function.RightInverse R F := metricRowRightInverse_rightInverse metric positive F onto
  refine ⟨fullDemandParts_sum metric F demand,?_,?_,?_⟩
  · intro Q hQ
    have zero : F Q=0 := hQ
    constructor
    · change demand (R (F Q))=0
      rw [zero,map_zero,map_zero]
    · change demand (metricKernelProjection metric F Q)=demand Q
      rw [metricKernelProjection_of_mem metric F Q hQ]
  · ext w
    change demand (R (F (R w)))=demand (R w)
    rw [right w]
  · ext w
    change demand (R w-R (F (R w)))=0
    rw [right w,sub_self,map_zero]

/-- The same scalar weight is applied to both full demands. Only the
row part contributes to the true normal coefficient. -/
theorem fullDemandParts_weighted (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁)
    (onto : Surjective F) (demand : StrongDual ℝ S₁) (weight : ℝ) :
    let a := weight • fullRowDemand metric F demand
    let b := weight • fullKernelDemand metric F demand
    a+b=weight • demand ∧ (∀ Q∈F.ker,a Q=0 ∧ b Q=weight*demand Q) ∧
      metricRowCoefficient metric F a=weight • metricRowCoefficient metric F demand ∧
      metricRowCoefficient metric F b=0 := by
  intro a b
  obtain ⟨sum,split,same,zero⟩ := fullDemandParts_exact metric positive F onto demand
  have scale (T : StrongDual ℝ S₁) :
      metricRowCoefficient metric F (weight • T)=weight • metricRowCoefficient metric F T := by
    ext w
    rfl
  constructor
  · exact (smul_add weight _ _).symm.trans (congrArg (fun T : StrongDual ℝ S₁ => weight • T) sum)
  refine ⟨?_,(scale _).trans (congrArg (fun T : StrongDual ℝ N₁ => weight • T) same),?_⟩
  · intro Q h
    change weight*fullRowDemand metric F demand Q=0 ∧ weight*fullKernelDemand metric F demand Q=weight*demand Q
    exact ⟨(congrArg (fun v : ℝ => weight*v) (split Q h).1).trans (mul_zero weight),
      congrArg (fun v : ℝ => weight*v) (split Q h).2⟩
  · change metricRowCoefficient metric F (weight • fullKernelDemand metric F demand)=0
    rw [scale,zero,smul_zero]

/-- Naturality of the entire weighted right inverse and kernel projection
under actual equivalences of both stress and output. The two domain
metrics are related by their full bilinear identity. -/
theorem fullMetricRow_transport {S₂ N₂ : Type*} [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
    [FiniteDimensional ℝ S₂] [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (pos₂ : ∀ Q:S₂,Q≠0→0<metric₂ Q Q)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v)) :
    (metricRowRightInverse metric₂ G).comp output.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricRowRightInverse metric F) ∧
      (metricKernelProjection metric₂ G).comp source.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricKernelProjection metric F) := by
  have full : Surjective G := by
    intro w
    obtain ⟨z,rfl⟩ := output.surjective w
    obtain ⟨v,rfl⟩ := onto z
    exact ⟨source v,rows v⟩
  have kernel (v : S₁) := metricKernelProjection_change metric metric₂ positive pos₂
    F G onto full source output energy rows v
  constructor
  · ext w
    obtain ⟨v,rfl⟩ := onto w
    let R := metricRowRightInverse metric F
    let S := metricRowRightInverse metric₂ G
    change S (output (F v))=source (R (F v))
    calc
      S (output (F v)) = source v-metricKernelProjection metric₂ G (source v) := by
        rw [←rows v]
        change S (G (source v))=source v-(source v-S (G (source v)))
        abel
      _ = source (v-metricKernelProjection metric F v) := by rw [map_sub,kernel v]
      _ = source (R (F v)) := congrArg source (show v-(v-R (F v))=R (F v) by abel)
  · ext Q
    exact (kernel Q).symm

/-- All three complete stress readings transport under the same row,
stress identification and transported original forcing. -/
theorem fullDemandParts_transport {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (pos₂ : ∀ Q:S₂,Q≠0→0<metric₂ Q Q)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (source v)=T v) :
    (metricRowCoefficient metric₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      (fullRowDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand metric F T ∧
      (fullKernelDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand metric F T := by
  obtain ⟨inv,proj⟩ := fullMetricRow_transport metric metric₂ positive pos₂ F G onto source output energy rows
  have ir (w : N₁) : metricRowRightInverse metric₂ G (output w)=source (metricRowRightInverse metric F w) :=
    DFunLike.congr_fun inv w
  have pr (v : S₁) : metricKernelProjection metric₂ G (source v)=source (metricKernelProjection metric F v) :=
    DFunLike.congr_fun proj v
  refine ⟨?_,?_,?_⟩
  · ext w
    change T₂ (metricRowRightInverse metric₂ G (output w))=T (metricRowRightInverse metric F w)
    rw [ir,same]
  · ext Q
    change T₂ (metricRowRightInverse metric₂ G (G (source Q)))=T (metricRowRightInverse metric F (F Q))
    rw [rows,ir,same]
  · ext Q
    change T₂ (metricKernelProjection metric₂ G (source Q))=T (metricKernelProjection metric F Q)
    rw [pr,same]

/-- An invertible change of output alone leaves the kernel projection
unchanged and composes out of the right inverse. -/
theorem fullMetricRow_output_change {N₂ : Type*} [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂]
    [FiniteDimensional ℝ N₂] (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁) (onto : Surjective F)
    (output : N₁≃L[ℝ] N₂) :
    let G := output.toContinuousLinearMap.comp F
    (metricRowRightInverse metric G).comp output.toContinuousLinearMap=metricRowRightInverse metric F ∧
      metricKernelProjection metric G=metricKernelProjection metric F := by
  intro G
  obtain ⟨inv,proj⟩ := fullMetricRow_transport metric metric positive positive F G onto
    (ContinuousLinearEquiv.refl ℝ S₁) output (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨ContinuousLinearMap.ext (fun w => DFunLike.congr_fun inv w),
    ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun proj Q)⟩

/-- The full differential keeps the derivative of a moving output basis.
On a kernel vector its contribution to the differentiated row vanishes.
All derivatives of the transported inverse and of the kernel projector
agree as whole operators in the same stress coordinates. -/
theorem fullMetricRow_output_change_derivative {X N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂]
    [FiniteDimensional ℝ N₂] (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (F : X→S₁→L[ℝ] N₁) (G : X→S₁→L[ℝ] N₂) (output : X→N₁≃L[ℝ] N₂)
    (x : X) (hf : DifferentiableAt ℝ F x)
    (ho : DifferentiableAt ℝ (fun z => (output z).toContinuousLinearMap) x)
    (onto : Surjective (F x))
    (align : G=ᶠ[𝓝 x] fun z => (output z).toContinuousLinearMap.comp (F z)) :
    let L := fun z => (output z).toContinuousLinearMap
    let R := fun z => metricRowRightInverse metric (F z)
    let R₂ := fun z => metricRowRightInverse metric (G z)
    (∀ ξ Q,fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)+fderiv ℝ L x ξ (F x Q)) ∧
    (∀ ξ (Q : (F x).ker),fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)) ∧
    (∀ ξ w,fderiv ℝ R x ξ w=R₂ x (fderiv ℝ L x ξ w)+fderiv ℝ R₂ x ξ (L x w)) ∧
    ∀ k : ℕ,iteratedFDeriv ℝ k (fun z => (R₂ z).comp (L z)) x=iteratedFDeriv ℝ k R x ∧
      iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (G z)) x=
        iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (F z)) x := by
  intro L R R₂
  have hG := (ho.hasFDerivAt.clm_comp hf.hasFDerivAt).congr_of_eventuallyEq align
  have fullG : Surjective (G x) := by
    rw [align.self_of_nhds]
    exact (output x).surjective.comp onto
  have rg : DifferentiableAt ℝ R₂ x :=
    ((metricRowRightInverse_smooth metric positive (G x) fullG).differentiableAt (by simp)).comp x
      hG.differentiableAt
  have hon : ∀ᶠ z in 𝓝 x,Surjective (F z) :=
    hf.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have same : ∀ᶠ z in 𝓝 x,(R₂ z).comp (L z)=R z ∧
      metricKernelProjection metric (G z)=metricKernelProjection metric (F z) := by
    filter_upwards [hon,align] with z hz eq
    change (metricRowRightInverse metric (G z)).comp (output z).toContinuousLinearMap=metricRowRightInverse metric (F z) ∧ _
    rw [eq]
    exact fullMetricRow_output_change metric positive (F z) hz (output z)
  have ri : (fun z => (R₂ z).comp (L z))=ᶠ[𝓝 x] R := same.mono (fun _ h => h.1)
  have pi₀ : (fun z => metricKernelProjection metric (G z))=ᶠ[𝓝 x]
      fun z => metricKernelProjection metric (F z) := same.mono (fun _ h => h.2)
  have deriv (ξ : X) (Q : S₁) : fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)+fderiv ℝ L x ξ (F x Q) :=
    congrArg (fun H : X→L[ℝ] S₁→L[ℝ] N₂ => H ξ Q) hG.fderiv
  refine ⟨deriv,?_,?_,?_⟩
  · intro ξ Q
    have zero : F x Q=0 := Q.property
    simpa only [zero,map_zero,add_zero] using deriv ξ Q
  · intro ξ w
    have differential := (rg.hasFDerivAt.clm_comp ho.hasFDerivAt).congr_of_eventuallyEq ri.symm
    exact congrArg (fun H : X→L[ℝ] N₁→L[ℝ] S₁ => H ξ w) differential.fderiv
  · intro k
    exact ⟨(ri.iteratedFDeriv ℝ k).eq_of_nhds,(pi₀.iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- Coordinate transport of the original invariant demands in every
spatial derivative order. A varying stress identification is inside the
differentiated functions. -/
theorem fullDemandParts_transport_jets {X S₂ N₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : X→S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : X→S₂≃L[ℝ] StrongDual ℝ S₂)
    (F : X→S₁→L[ℝ] N₁) (G : X→S₂→L[ℝ] N₂)
    (source : X→S₁≃L[ℝ] S₂) (output : X→N₁≃L[ℝ] N₂)
    (T : X→StrongDual ℝ S₁) (T₂ : X→StrongDual ℝ S₂) (x : X)
    (continuous : ContinuousAt F x) (onto : Surjective (F x))
    (charts : ∀ᶠ z in 𝓝 x,(∀ v:S₁,v≠0→0<metric z v v) ∧ (∀ v:S₂,v≠0→0<metric₂ z v v) ∧
      (∀ v w,metric₂ z (source z v) (source z w)=metric z v w) ∧
      (∀ v,G z (source z v)=output z (F z v)) ∧ (∀ v,T₂ z (source z v)=T z v)) :
    ∀ k : ℕ,
      iteratedFDeriv ℝ k (fun z => (metricRowCoefficient (metric₂ z) (G z) (T₂ z)).comp
        (output z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => metricRowCoefficient (metric z) (F z) (T z)) x ∧
      iteratedFDeriv ℝ k (fun z => (fullRowDemand (metric₂ z) (G z) (T₂ z)).comp
        (source z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => fullRowDemand (metric z) (F z) (T z)) x ∧
      iteratedFDeriv ℝ k (fun z => (fullKernelDemand (metric₂ z) (G z) (T₂ z)).comp
        (source z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => fullKernelDemand (metric z) (F z) (T z)) x := by
  have epi : ∀ᶠ z in 𝓝 x,Surjective (F z) :=
    continuous.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have all := (charts.and epi).mono (fun z h => fullDemandParts_transport (metric z) (metric₂ z)
    h.1.1 h.1.2.1 (F z) (G z) h.2 (source z) (output z) h.1.2.2.1 h.1.2.2.2.1
    (T z) (T₂ z) h.1.2.2.2.2)
  intro k
  constructor
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.1)
  constructor
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.2.1)
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.2.2)


/-- An original demand which vanishes on the full kernel has an exact,
unique transpose on the row space. This statement uses no comparison to
any other coordinate metric. -/
theorem fullRowDemand_annihilator (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ v:S₁,v≠0→0<metric v v) (F : S₁→L[ℝ] N₁) (onto : Surjective F)
    (T : StrongDual ℝ S₁) (ann : ∀ v∈F.ker,T v=0) :
    fullKernelDemand metric F T=0 ∧ fullRowDemand metric F T=T ∧
      ∀ β:StrongDual ℝ N₁, β.comp F=T ↔ β=metricRowCoefficient metric F T := by
  have zero : fullKernelDemand metric F T=0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact ann _ (metricKernelProjection_mem metric positive F onto v)
  have total := fullDemandParts_sum metric F T
  rw [zero,add_zero] at total
  refine ⟨zero,total,?_⟩
  intro β
  constructor
  · intro lift
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := onto z
    exact (DFunLike.congr_fun lift v).trans (DFunLike.congr_fun total v).symm
  · rintro rfl
    exact total

/-- The same full detected demand has the same coefficient after source
and output changes. The two metrics here are independently prescribed
positive metrics. The argument uses the full kernel of the actual row. -/
theorem annihilatingRowCoefficient_transport {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S₁,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (E : S₁≃L[ℝ] S₂) (L : N₁≃L[ℝ] N₂) (rows : ∀ v,G (E v)=L (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (E v)=T v)
    (ann : ∀ v∈F.ker,T v=0) :
    (metricRowCoefficient metric₂ G T₂).comp L.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      fullRowDemand metric F T=T ∧ fullRowDemand metric₂ G T₂=T₂ := by
  have onto₂ : Surjective G := by
    intro w
    obtain ⟨z,rfl⟩ := L.surjective w
    obtain ⟨v,rfl⟩ := onto z
    exact ⟨E v,rows v⟩
  have ann₂ (w : S₂) (null : w∈G.ker) : T₂ w=0 := by
    obtain ⟨v,rfl⟩ := E.surjective w
    have hz : G (E v)=0 := null
    have fv : F v=0 := L.injective ((rows v).symm.trans (hz.trans (map_zero L).symm))
    exact (same v).trans (ann v fv)
  obtain ⟨_,old,uniq⟩ := fullRowDemand_annihilator metric pos F onto T ann
  have new := (fullRowDemand_annihilator metric₂ pos₂ G onto₂ T₂ ann₂).2.1
  refine ⟨(uniq _).mp ?_,old,new⟩
  apply ContinuousLinearMap.ext
  intro v
  change metricRowCoefficient metric₂ G T₂ (L (F v))=T v
  rw [←rows v]
  exact (DFunLike.congr_fun new (E v)).trans (same v)

/-- Chain rule for the whole operator on overlapping material
coordinates. The change in the stress coordinate contributes even on
the kernel of the shape. -/
theorem movingShapeChart_derivative {X Z S₂ N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂]
    (φ : Z→X) (F : X→S₁→L[ℝ] N₁) (G : Z→S₂→L[ℝ] N₂)
    (E : Z→S₁→L[ℝ] S₂) (L : Z→N₁→L[ℝ] N₂) (y : Z)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ E y) (ld : DifferentiableAt ℝ L y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v)) :
    (∀ η v,G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)+fderiv ℝ L y η (F (φ y) v)) ∧
    ∀ η (v : (F (φ y)).ker),G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v) := by
  have eqn : (fun z => (G z).comp (E z))=ᶠ[𝓝 y] fun z => (L z).comp (F (φ z)) :=
    germ.mono (fun _ h => ContinuousLinearMap.ext h)
  have left := gd.hasFDerivAt.clm_comp ed.hasFDerivAt
  have right := ld.hasFDerivAt.clm_comp (fd.hasFDerivAt.comp y pd.hasFDerivAt)
  have deriv (η : Z) (v : S₁) :=
    congrArg (fun C : Z→L[ℝ] S₁→L[ℝ] N₂ => C η v)
      (left.unique (right.congr_of_eventuallyEq eqn))
  refine ⟨deriv,?_⟩
  intro η v
  have zero : F (φ y) v=0 := v.property
  simpa only [zero,map_zero,add_zero] using
    (show G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)+fderiv ℝ L y η (F (φ y) v) from deriv η v)

/-- Full readings of the same kernel column in two material charts. Only
the derivative of the output gauge drops out. The change of the stress
basis is evaluated by the same physical mixed demand. -/
theorem movingAnnihilatingRead_chart {X Z S₂ N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S₁,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (φ : Z→X) (F : X→S₁→L[ℝ] N₁) (G : Z→S₂→L[ℝ] N₂)
    (E : Z→S₁≃L[ℝ] S₂) (L : Z→N₁≃L[ℝ] N₂) (y : Z)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ (fun z => (E z).toContinuousLinearMap) y)
    (ld : DifferentiableAt ℝ (fun z => (L z).toContinuousLinearMap) y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v))
    (onto : Surjective (F (φ y))) (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂)
    (same : ∀ v,T₂ (E y v)=T v) (ann : ∀ v∈(F (φ y)).ker,T v=0) :
    ∀ η (v : (F (φ y)).ker),
      metricRowCoefficient metric₂ (G y) T₂ (fderiv ℝ G y η (E y v))=
        metricRowCoefficient metric (F (φ y)) T (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)-
        T₂ (fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η v) := by
  intro η v
  have differential := (movingShapeChart_derivative φ F G (fun z => (E z).toContinuousLinearMap)
    (fun z => (L z).toContinuousLinearMap) y pd fd gd ed ld germ).2 η v
  obtain ⟨co,_,new⟩ := annihilatingRowCoefficient_transport metric metric₂ pos pos₂ (F (φ y))
    (G y) onto (E y) (L y) germ.self_of_nhds T T₂ same ann
  let β := metricRowCoefficient metric₂ (G y) T₂
  let V := fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (v:S₁)
  let U := fderiv ℝ F (φ y) (fderiv ℝ φ y η) (v:S₁)
  have tt : β (G y V)=T₂ V := DFunLike.congr_fun new V
  have cc : β (L y U)=metricRowCoefficient metric (F (φ y)) T U := DFunLike.congr_fun co U
  have price : β (G y V+fderiv ℝ G y η (E y v))=β (L y U) := congrArg β differential
  rw [map_add,tt,cc] at price
  change β (fderiv ℝ G y η (E y v))=metricRowCoefficient metric (F (φ y)) T U-T₂ V
  linarith only [price]

/-- On one true material normal fiber both the entire packet row and its
frozen-angle jet change by the single isometry coming from the actual
normal bases and paid row order. The inverse and the two pieces of the
forcing therefore read the same original stress. -/
theorem completeObservation_demand_transport {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {m r h a : ℕ} (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E a)) (oldBasis newBasis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (shape : S₁→L[ℝ] (CriticalEmbedding.E (m+1)×CriticalEmbedding.E a))
    (angular : B→L[ℝ] S₁→L[ℝ] (CriticalEmbedding.E (m+1)×CriticalEmbedding.E a))
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (onto : Surjective ((completeObservationMap oldNames W oldBasis).comp shape))
    (demand : StrongDual ℝ S₁) :
    let old := completeObservationMap oldNames W oldBasis
    let current := completeObservationMap newNames W newBasis
    let F := old.comp shape
    let G := current.comp shape
    let D₀ := ((ContinuousLinearMap.compL ℝ S₁ _ _) old).comp angular
    let D₁ := ((ContinuousLinearMap.compL ℝ S₁ _ _) current).comp angular
    let L := (completeObservationOutputEquiv oldNames newNames W oldBasis newBasis).toContinuousLinearEquiv
    Surjective G ∧ (metricRowRightInverse metric G).comp L.toContinuousLinearMap=metricRowRightInverse metric F ∧
    metricKernelProjection metric G=metricKernelProjection metric F ∧
    fullRowDemand metric G demand=fullRowDemand metric F demand ∧
    fullKernelDemand metric G demand=fullKernelDemand metric F demand ∧
    ∀ v Q,metricRowCoefficient metric G demand (D₁ v Q)=metricRowCoefficient metric F demand (D₀ v Q) := by
  intro old current F G D₀ D₁ L
  obtain ⟨alignment,derivative⟩ := completeObservation_output_pair oldNames newNames W oldBasis newBasis shape angular
  have rowEq : G=L.toContinuousLinearMap.comp F := alignment.symm
  have sur : Surjective G := by
    rw [rowEq]
    exact L.surjective.comp onto
  have rows (Q : S₁) : G Q=L (F Q) := DFunLike.congr_fun rowEq Q
  obtain ⟨inverse,project⟩ := fullMetricRow_output_change metric positive F onto L
  rw [←rowEq] at inverse project
  obtain ⟨coef,mean,ker⟩ := fullDemandParts_transport metric metric positive positive F G onto
    (ContinuousLinearEquiv.refl ℝ S₁) L (fun _ _ => rfl) rows demand demand (fun _ => rfl)
  refine ⟨sur,inverse,project,ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun mean Q),
    ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun ker Q),?_⟩
  intro v Q
  have jet : L (D₀ v Q)=D₁ v Q := DFunLike.congr_fun (DFunLike.congr_fun derivative v) Q
  rw [←jet]
  exact DFunLike.congr_fun coef (D₀ v Q)

/-- The genuine split of any smooth varying demand remains smooth on the
surjective locus of its own row. -/
theorem fullDemandParts_smoothOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (onto : ∀ x∈Ω,Surjective (row x)) :
    ContDiffOn ℝ ∞ (fun x => fullRowDemand metric (row x) (demand x)) Ω ∧
      ContDiffOn ℝ ∞ (fun x => fullKernelDemand metric (row x) (demand x)) Ω := by
  have inv : ContDiffOn ℝ ∞ (fun x => metricRowRightInverse metric (row x)) Ω := by
    intro x hx
    exact (metricRowRightInverse_smooth metric positive (row x) (onto x hx)).comp_contDiffWithinAt x (sr x hx)
  have proj : ContDiffOn ℝ ∞ (fun x => metricKernelProjection metric (row x)) Ω :=
    contDiffOn_metricKernelProjection (fun _ : X => metric) row contDiffOn_const sr (fun _ _ => positive) onto
  exact ⟨(sd.clm_comp inv).clm_comp sr,sd.clm_comp proj⟩

private theorem completeMeanReaders_smooth (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) :
    ContDiffOn ℝ ∞ (completeMeanReaders metric) {F : S₁→L[ℝ] N₁ | Surjective F} := by
  let U : Set (S₁→L[ℝ] N₁) := {F | Surjective F}
  have first : ContDiffOn ℝ ∞ (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F h => (metricRowRightInverse_smooth metric positive F h).contDiffWithinAt
  have second : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  have h₁ : IsBoundedLinearMap ℝ (fun A : N₁ →L[ℝ] S₁ => (ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip A) :=
    ⟨⟨fun _ _ => by ext d v; simp, fun _ _ => by ext d v; simp⟩,
     ⟨1, zero_lt_one, fun A => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg A)) fun d => by
       change ‖d.comp A‖ ≤ 1 * ‖A‖ * ‖d‖; rw [one_mul, mul_comm]; exact d.opNorm_comp_le A⟩⟩
  have h₂ : IsBoundedLinearMap ℝ (fun A : S₁ →L[ℝ] S₁ => (ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip A) :=
    ⟨⟨fun _ _ => by ext d v; simp, fun _ _ => by ext d v; simp⟩,
     ⟨1, zero_lt_one, fun A => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg A)) fun d => by
       change ‖d.comp A‖ ≤ 1 * ‖A‖ * ‖d‖; rw [one_mul, mul_comm]; exact d.opNorm_comp_le A⟩⟩
  exact (h₁.contDiff.comp_contDiffOn first).prodMk (h₂.contDiff.comp_contDiffOn second)

/-- A uniform operator price for the two readers automatically applies to
every later demand by multiplication by its norm. -/
def FullMeanReaderJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  ‖metricKernelProjection metric F‖≤price ∧
  (∀ k≤order,‖iteratedFDeriv ℝ k (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) F‖≤price) ∧
  (∀ demand : StrongDual ℝ S₁,‖metricRowCoefficient metric F demand‖≤price*‖demand‖ ∧
    ‖demand.comp (metricKernelProjection metric F)‖≤price*‖demand‖) ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (completeMeanReaders metric : (S₁→L[ℝ] N₁)→_) F‖≤price

/-- A closed tube about a compact family of full rows lies entirely in the
surjective locus. On the entire tube the weighted right inverse has one price
through any fixed order, including in directions transverse to the family. -/
theorem compact_full_metric_and_mean_jets (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  classical
  let A := S₁→L[ℝ] N₁
  let U : Set A := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  obtain ⟨d,hd,«near»⟩ := compact_full_row_rank_radius K compact onto
  let δ₁ := min d early
  have hδ : 0<δ₁ := lt_min hd hearly
  let tube : Set A := (fun z : A×A => z.1+z.2) '' (K ×ˢ Metric.closedBall (0:A) δ₁)
  have kt : IsCompact tube :=
    (compact.prod (isCompact_closedBall (0:A) δ₁)).image (continuous_fst.add continuous_snd)
  have sub : tube⊆U := by
    rintro F ⟨⟨C,P⟩,⟨hC,hP⟩,rfl⟩
    apply «near» C hC (C+P)
    rw [show C+P-C=P by abel]
    exact (show ‖P‖≤δ₁ by simpa only [Metric.mem_closedBall,dist_zero_right] using hP).trans (min_le_left _ _)
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  have smooth : ContDiffOn ℝ ∞ R U := fun F hF =>
    (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  obtain ⟨price,hprice,bnd⟩ := compactChartFiniteOrders order (fun _ : Unit => R)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => smooth.of_le (by simp))
  obtain ⟨mean,hmean,mb⟩ := compactChartFiniteOrders order (fun _ : Unit => completeMeanReaders (N₁:=N₁) metric) (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => (completeMeanReaders_smooth (N₁:=N₁) metric positive).of_le (by simp))
  let proj : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have sp : ContDiffOn ℝ ∞ proj U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  obtain ⟨p,hp,pb⟩ := compactChartFiniteOrders order (fun _ : Unit => proj)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => sp.of_le (by simp))
  let total := max price (max mean p)
  have br : price≤total := le_max_left _ _
  have bm : mean≤total := (le_max_left _ _).trans (le_max_right _ _)
  have bp : p≤total := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ₁,hδ,min_le_right _ _,total,hprice.trans_le br,?_⟩
  intro C hC F close
  have member : F∈tube := by
    refine ⟨(C,F-C),⟨hC,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using close
    · change C+(F-C)=F
      abel
  have surj : Surjective F := sub member
  constructor
  · refine ⟨surj,metricRowRightInverse_rightInverse metric positive F surj,?_,?_⟩
    · have b₀ : ‖R F‖≤price := by
        simpa only [norm_iteratedFDeriv_zero] using bnd () 0 (Nat.zero_le _) F member
      exact b₀.trans br
    · intro k hk
      exact (bnd () k hk F member).trans br
  · have pn : ‖proj F‖≤p := by
      simpa only [norm_iteratedFDeriv_zero] using pb () 0 (Nat.zero_le _) F member
    refine ⟨pn.trans bp,fun k hk => (pb () k hk F member).trans bp,?_,?_⟩
    · have b₀ : ‖completeMeanReaders metric F‖≤mean := by
        simpa only [norm_iteratedFDeriv_zero] using mb () 0 (Nat.zero_le _) F member
      intro demand
      obtain ⟨coef,res⟩ := completeMeanReaders_apply metric F demand
      rw [←coef,←res]
      change max ‖(completeMeanReaders metric F).1‖ ‖(completeMeanReaders metric F).2‖≤mean at b₀
      have first : ‖(completeMeanReaders metric F).1‖≤total :=
        (le_max_left _ _).trans (b₀.trans bm)
      have second : ‖(completeMeanReaders metric F).2‖≤total :=
        (le_max_right _ _).trans (b₀.trans bm)
      exact ⟨((completeMeanReaders metric F).1.le_opNorm demand).trans
        (mul_le_mul_of_nonneg_right first (norm_nonneg _)),
        ((completeMeanReaders metric F).2.le_opNorm demand).trans
        (mul_le_mul_of_nonneg_right second (norm_nonneg _))⟩
    · intro k hk
      exact (mb () k hk F member).trans bm

/-- The entire previously purchased closed row tube keeps all subsequent finite-order prices. -/
theorem compact_full_metric_and_mean_jets_on_paid_tube
    (K : Set (S₁ →L[ℝ] N₁)) (compact : IsCompact K) (δ : ℝ) (_hδ : 0 < δ)
    (fullNear : ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ → Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) :
    ∀ m : ℕ, ∃ price > (0 : ℝ), ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ →
      FullMetricRowJetPrice metric m price F ∧ FullMeanReaderJetPrice metric m price F := by
  let A := S₁ →L[ℝ] N₁
  let tube : Set A := (fun z : A × A => z.1 + z.2) '' (K ×ˢ Metric.closedBall (0:A) δ)
  have kt : IsCompact tube :=
    (compact.prod (isCompact_closedBall (0:A) δ)).image (continuous_fst.add continuous_snd)
  have ontoTube : ∀ F ∈ tube, Surjective F := by
    rintro F ⟨⟨C,P⟩,⟨hC,hP⟩,rfl⟩
    apply fullNear C hC (C+P)
    rw [show C+P-C=P by abel]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hP
  intro m
  obtain ⟨η,hη,_,price,hprice,pays⟩ :=
    compact_full_metric_and_mean_jets tube kt ontoTube metric positive m 1 zero_lt_one
  refine ⟨price,hprice,?_⟩
  intro C hC F close
  have member : F ∈ tube := by
    refine ⟨(C,F-C),⟨hC,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using close
    · change C+(F-C)=F
      abel
  exact pays F member F (by simpa only [sub_self,norm_zero] using hη.le)

theorem compact_full_metric_row_jets (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      FullMetricRowJetPrice metric order price F := by
  obtain ⟨δ₁,hδ,cap,price,hprice,pays⟩ :=
    compact_full_metric_and_mean_jets K compact onto metric positive order early hearly
  exact ⟨δ₁,hδ,cap,price,hprice,fun C hC F hF => (pays C hC F hF).1⟩

/-- Postcomposing a smooth family of complete operators with a fixed
covector costs at most its norm in every derivative order. -/
private theorem fixedDemand_jet_le
    {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (demand : StrongDual ℝ B) (family : X→A→L[ℝ] B) (x : X)
    (smooth : ContDiffAt ℝ ∞ family x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => demand.comp (family z)) x‖ ≤
      ‖demand‖*‖iteratedFDeriv ℝ k family x‖ := by
  let post := (ContinuousLinearMap.compL ℝ A B ℝ) demand
  have normPost : ‖post‖≤‖demand‖ :=
    post.opNorm_le_bound (norm_nonneg _) (fun L => demand.opNorm_comp_le L)
  change ‖iteratedFDeriv ℝ k (post ∘ family) x‖≤_
  rw [post.iteratedFDeriv_comp_left smooth (by simp : (k:ℕ∞ω)≤∞)]
  exact (post.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right normPost (norm_nonneg _))

/-- The price also bounds the actual two fixed-demand functions at every
order, including nonzero orders. The demand may be supplied after the
price and can have arbitrary norm. -/
theorem FullMeanReaderJetPrice.fixed_demand (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) (inversePrice : FullMetricRowJetPrice metric order price F)
    (readerPrice : FullMeanReaderJetPrice metric order price F) (demand : StrongDual ℝ S₁)
    (k : ℕ) (hk : k≤order) :
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => metricRowCoefficient metric C demand) F‖≤
        price*‖demand‖ ∧
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => demand.comp (metricKernelProjection metric C)) F‖≤
        price*‖demand‖ := by
  let U := {C : S₁→L[ℝ] N₁ | Surjective C}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have proj : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  have regular := (proj F inversePrice.1).contDiffAt (opened.mem_nhds inversePrice.1)
  rw [mul_comm price]
  exact ⟨(fixedDemand_jet_le demand (metricRowRightInverse metric) F
      (metricRowRightInverse_smooth metric positive F inversePrice.1) k).trans
      (mul_le_mul_of_nonneg_left (inversePrice.2.2.2 k hk) (norm_nonneg _)),
    (fixedDemand_jet_le demand (metricKernelProjection metric) F regular k).trans
      (mul_le_mul_of_nonneg_left (readerPrice.2.1 k hk) (norm_nonneg _))⟩

/-- The explicit spatial Leibniz sum for a later varying demand. The scale
comes from the complete row; no derivative of the demand is hidden in
the earlier constant. -/
def spatialMeanReaderFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*
    ((i.factorial:ℝ)*price*(spatialRowJetScale row x order)^i)*‖iteratedFDeriv ℝ (k-i) demand x‖

private theorem spatial_reader_apply_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (reader : A→StrongDual ℝ S→L[ℝ] B) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ reader U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i reader (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => reader (row z) (demand z)) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row oΩ oU sr.continuousOn
  have hv : x∈V := ⟨hx,hr⟩
  have sub : V⊆Ω := fun _ h => h.1
  have map : MapsTo row V U := fun _ h => h.2
  have comp := so.comp (sr.mono sub) map
  have product := norm_iteratedFDerivWithin_clm_apply comp (sd.mono sub) ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at product
  apply product.trans
  apply Finset.sum_le_sum
  intro i hi
  have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
  have bound := spatial_operator_comp_price row reader oΩ oU sr so x hx hr order i (ik.trans hk)
    price (fun t ht => fees t (ht.trans ik))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (norm_nonneg _)

/-- An operator and its full stress covector can both move with the spatial
coordinate. The operator-lifting map has norm at most one. -/
private theorem spatial_variable_demand_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (op : A→B→L[ℝ] S) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ op U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i op (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (op (row z))) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let V := Ω ∩ row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row oΩ oU sr.continuousOn
  have hv : x ∈ V := ⟨hx, hr⟩
  have sub : V ⊆ Ω := fun _ h => h.1
  have map : MapsTo row V U := fun _ h => h.2
  have comp : ContDiffOn ℝ ∞ (op ∘ row) V := so.comp (sr.mono sub) map
  have product := (ContinuousLinearMap.compL ℝ B S ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (sd.mono sub) comp ov.uniqueDiffOn hv (n := k) (by simp) (ContinuousLinearMap.norm_compL_le ℝ B S ℝ)
  simp only [iteratedFDerivWithin_of_isOpen _ ov hv, ContinuousLinearMap.compL_apply] at product
  apply product.trans
  dsimp only [spatialMeanReaderFee]
  rw [← Finset.sum_range_reflect (fun i => (k.choose i : ℝ) *
    ((i.factorial : ℝ) * price * (spatialRowJetScale row x order) ^ i) * ‖iteratedFDeriv ℝ (k - i) demand x‖) (k + 1)]
  apply Finset.sum_le_sum
  intro i hi
  have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hsub : k + 1 - 1 - i = k - i := by omega
  have hsub2 : k - (k - i) = i := Nat.sub_sub_self ik
  rw [hsub, hsub2, Nat.choose_symm ik]
  have bound := spatial_operator_comp_price row op oΩ oU sr so x hx hr order (k - i) ((Nat.sub_le k i).trans hk)
    price (fun t ht => fees t (ht.trans (Nat.sub_le k i)))
  have h1 : ‖iteratedFDeriv ℝ i demand x‖ * ‖iteratedFDeriv ℝ (k - i) (op ∘ row) x‖ ≤
      ((k - i).factorial : ℝ) * price * (spatialRowJetScale row x order) ^ (k - i) *
      ‖iteratedFDeriv ℝ i demand x‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)
  calc
    (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i demand x‖ * ‖iteratedFDeriv ℝ (k - i) (op ∘ row) x‖
      = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i demand x‖ * ‖iteratedFDeriv ℝ (k - i) (op ∘ row) x‖) := mul_assoc _ _ _
    _ ≤ (k.choose i : ℝ) * (((k - i).factorial : ℝ) * price * (spatialRowJetScale row x order) ^ (k - i) *
          ‖iteratedFDeriv ℝ i demand x‖) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (k.choose i : ℝ) * (((k - i).factorial : ℝ) * price * (spatialRowJetScale row x order) ^ (k - i)) *
          ‖iteratedFDeriv ℝ i demand x‖ := (mul_assoc _ _ _).symm

/-- After a spatial chart and its forcing have been chosen, the earlier
operator price gives all spatial derivatives. The row needs to be onto
at the center alone. Its jets and those of the actual forcing enter the
displayed factorial and Leibniz costs. -/
theorem FullMeanReaderJetPrice.spatial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (opened : IsOpen Ω) (smoothRow : ContDiffOn ℝ ∞ row Ω) (smoothDemand : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (order : ℕ) (price : ℝ)
    (inversePrice : FullMetricRowJetPrice metric order price (row x))
    (readerPrice : FullMeanReaderJetPrice metric order price (row x)) (k : ℕ) (hk : k≤order) :
    let scale := spatialRowJetScale row x order
    let fee := spatialMeanReaderFee row demand x order k price
    ‖iteratedFDeriv ℝ k (fun z => metricRowRightInverse metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricRowCoefficient metric (row z) (demand z)) x‖≤fee ∧
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (metricKernelProjection metric (row z))) x‖≤fee := by
  intro scale fee
  let A := S₁→L[ℝ] N₁
  let U := {F : A | Surjective F}
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have hr : row x∈U := inversePrice.1
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  let P : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have rs : ContDiffOn ℝ ∞ R U := fun F hF =>
    (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have ps : ContDiffOn ℝ ∞ P U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  have rb (i : ℕ) (hi : i≤k) := inversePrice.2.2.2 i (hi.trans hk)
  have pb (i : ℕ) (hi : i≤k) := readerPrice.2.1 i (hi.trans hk)
  exact ⟨spatial_operator_comp_price row R opened oU smoothRow rs x hx hr order k hk price rb,
    spatial_operator_comp_price row P opened oU smoothRow ps x hx hr order k hk price pb,
    spatial_variable_demand_price row R demand opened oU smoothRow rs smoothDemand x hx hr order k hk price rb,
    spatial_variable_demand_price row P demand opened oU smoothRow ps smoothDemand x hx hr order k hk price pb⟩

/-- The actual normal mean coefficient carries the factor `-1/2`. -/
theorem FullMeanReaderJetPrice.spatial_normal_mean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)) x‖≤
      (1/2:ℝ)*spatialMeanReaderFee row demand x J k K := by
  let coef := fun z => metricRowCoefficient metric (row z) (demand z)
  have bound := (FullMeanReaderJetPrice.spatial metric positive row demand opened sr sd x hx J K hR hP k hk).2.2.1
  have rs := (metricRowRightInverse_smooth metric positive (row x) hR.1).comp x
    (sr.contDiffAt (opened.mem_nhds hx))
  have sc : ContDiffAt ℝ ∞ coef x := (sd.contDiffAt (opened.mem_nhds hx)).clm_comp rs
  have d : ContDiffAt ℝ k coef x := sc.of_le (by simp)
  change ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • coef z) x‖≤_
  rw [iteratedFDeriv_const_smul_apply' (a:=(-1/2:ℝ)) d,norm_smul]
  have half : ‖(-1/2:ℝ)‖=1/2 := by norm_num
  rw [half]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-- The complete position price includes all derivatives of the normal
frame and all derivatives of the true coefficient. Riesz conversion is
an isometry and adds no factor. -/
def spatialNormalPositionFee {X A S N Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (row : X→A) (demand : X→StrongDual ℝ S) (frame : X→N→L[ℝ] Y)
    (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i frame x‖*
    ((1/2:ℝ)*spatialMeanReaderFee row demand x order (k-i) price)

/-- The normal position built with the earlier inverse price and the
original moving frame and forcing. Each derivative splits over these same
quantities at the same material point. -/
theorem FullMeanReaderJetPrice.spatial_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    ‖iteratedFDeriv ℝ k pos x‖≤spatialNormalPositionFee row demand frame x J k K := by
  intro pos
  let sharp : StrongDual ℝ N₁ ≃ₗᵢ[ℝ] N₁ := (InnerProductSpace.toDual ℝ N₁).symm
  let coef := fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened oU sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have inverseSmooth : ContDiffOn ℝ ∞
      (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F hF => (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have rs : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse metric (row z)) V :=
    inverseSmooth.comp (sr.mono sub) (fun _ h => h.2)
  have cs : ContDiffOn ℝ ∞ coef V := ((sd.mono sub).clm_comp rs).const_smul _
  have vs : ContDiffOn ℝ ∞ (sharp ∘ coef) V :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn cs
  have applied := norm_iteratedFDerivWithin_clm_apply (sf.mono sub) vs ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at applied
  apply applied.trans
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv,
    sharp.norm_iteratedFDeriv_comp_left coef x (k-i)]
  have paid := FullMeanReaderJetPrice.spatial_normal_mean metric positive row demand opened sr sd
    x hx J K hR hP (k-i) ((Nat.sub_le _ _).trans hk)
  exact mul_le_mul_of_nonneg_left paid (mul_nonneg (by positivity) (norm_nonneg _))

/-- The weighted derivative sampled in a normal mean chart uses one
additional ordinary derivative of exactly that position. -/
theorem FullMeanReaderJetPrice.weighted_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (width : ℝ) (nonneg : 0≤width) (k : ℕ) (hk : k+1≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    width^k*‖iteratedFDeriv ℝ k (fderiv ℝ pos) x‖≤
      width^k*spatialNormalPositionFee row demand frame x J (k+1) K := by
  intro pos
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (FullMeanReaderJetPrice.spatial_normal_position metric positive
    row demand frame opened sr sd sf x hx J K hR hP (k+1) hk) (pow_nonneg nonneg _)

/-- Row and kernel parts of the original varying forcing in the spatial
coordinate. Their sum is the original forcing on every stress, so the
row part has a direct bound by its kernel complement and the full input. -/
theorem FullMeanReaderJetPrice.spatial_demand_parts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialMeanReaderFee row demand x J k K
    iteratedFDeriv ℝ k a x+iteratedFDeriv ℝ k b x=iteratedFDeriv ℝ k demand x ∧
    ‖iteratedFDeriv ℝ k a x‖≤‖iteratedFDeriv ℝ k demand x‖+fee ∧
      ‖iteratedFDeriv ℝ k b x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have openedV : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have smooth := fullDemandParts_smoothOn metric positive row demand (sr.mono sub)
    (sd.mono sub) (fun _ h => h.2)
  have eq : a=demand-b := funext fun z => eq_sub_iff_add_eq.mpr (fullDemandParts_sum metric (row z) (demand z))
  have dz : ContDiffAt ℝ k demand x := (sd.contDiffAt (opened.mem_nhds hx)).of_le (by simp)
  have bz : ContDiffAt ℝ k b x := (smooth.2.contDiffAt (openedV.mem_nhds hv)).of_le (by simp)
  have identity : iteratedFDeriv ℝ k a x=iteratedFDeriv ℝ k demand x-iteratedFDeriv ℝ k b x := by
    rw [eq,iteratedFDeriv_sub_apply dz bz]
  have bound := (FullMeanReaderJetPrice.spatial metric positive row demand opened sr sd x hx J K hR hP k hk).2.2.2
  refine ⟨eq_sub_iff_add_eq.mp identity,?_,bound⟩
  rw [identity]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl bound)

/-- The two full demands of a spatially weighted chart are priced with
the same previously bought K. All derivatives of its actual local weight
are retained in the product rule. -/
def spatialWeightedDemandFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (weight : X→ℝ) (x : X)
    (J k : ℕ) (K : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i weight x‖*
    (‖iteratedFDeriv ℝ (k-i) demand x‖+spatialMeanReaderFee row demand x J (k-i) K)

theorem FullMeanReaderJetPrice.weighted_spatial_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (weight : X→ℝ)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sw : ContDiffOn ℝ ∞ weight Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialWeightedDemandFee row demand weight x J k K
    ‖iteratedFDeriv ℝ k (fun z => weight z • a z) x‖≤fee ∧
      ‖iteratedFDeriv ℝ k (fun z => weight z • b z) x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have smooth := fullDemandParts_smoothOn metric positive row demand (sr.mono sub) (sd.mono sub) (fun _ h => h.2)
  have both (l : ℕ) (hl : l≤k) := FullMeanReaderJetPrice.spatial_demand_parts
    metric positive row demand opened sr sd x hx J K hR hP l (hl.trans hk)
  have buy (part : X→StrongDual ℝ S₁) (sp : ContDiffOn ℝ ∞ part V)
      (prior : ∀ l≤k,‖iteratedFDeriv ℝ l part x‖≤
        ‖iteratedFDeriv ℝ l demand x‖+spatialMeanReaderFee row demand x J l K) :
      ‖iteratedFDeriv ℝ k (fun z => weight z • part z) x‖≤fee := by
    have pr := norm_iteratedFDerivWithin_smul_le (sw.mono sub) sp ov.uniqueDiffOn hv
      (by simp : (k:ℕ∞ω)≤∞)
    rw [iteratedFDerivWithin_of_isOpen k ov hv] at pr
    apply pr.trans
    apply Finset.sum_le_sum
    intro i _
    rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
    exact mul_le_mul_of_nonneg_left (prior (k-i) (Nat.sub_le _ _)) (mul_nonneg (by positivity) (norm_nonneg _))
  exact ⟨buy a smooth.1 (fun l hl => (both l hl).2.1),
    buy b smooth.2 (fun l hl => (both l hl).2.2.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

private theorem demand_binomial_sum (a b : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * a^i * b^(k-i)) = (a+b)^k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bound the two product rules on already rescaled fields. The outer sum retains
the order assigned to the weight and the order left for the moving row. -/
private theorem bounded_spatial_demand_fee {X A S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (row : X → A) (demand : X → StrongDual ℝ S)
    (weight : X → ℝ) (x : X) (J k : ℕ) (hk : k ≤ J) {K R «D» W : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hD : 0 ≤ «D») (hW : 0 ≤ W)
    (rj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l row x‖ ≤ R)
    (dj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l demand x‖ ≤ «D»)
    (wj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l weight x‖ ≤ W) :
    let H := 1 + ((J : ℝ)+1)*R
    spatialWeightedDemandFee row demand weight x J k K ≤
      W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J) := by
  intro H
  have hH : 1 ≤ H := by
    dsimp [H]
    apply le_add_of_nonneg_right
    positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hS : 0 ≤ spatialRowJetScale row x J :=
    zero_le_one.trans (le_max_left _ _)
  have scale : spatialRowJetScale row x J ≤ H := by
    apply max_le hH
    calc
      _ ≤ ∑ _i ∈ Finset.range (J+1), R := Finset.sum_le_sum fun i hi =>
        rj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = ((J:ℝ)+1)*R := by simp [nsmul_eq_mul]
      _ ≤ H := le_add_of_nonneg_left zero_le_one
  have inner (l : ℕ) (hl : l ≤ J) :
      spatialMeanReaderFee row demand x J l K ≤ K*(J.factorial:ℝ)*«D»*(H+1)^l := by
    unfold spatialMeanReaderFee
    calc
      _ ≤ ∑ i ∈ Finset.range (l+1), (l.choose i:ℝ) * ((J.factorial:ℝ)*K*H^i) * «D» := by
        apply Finset.sum_le_sum
        intro i hi
        have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hl
        have fac : (i.factorial:ℝ) ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_le ij
        have coeff := mul_le_mul (mul_le_mul_of_nonneg_right fac hK)
          (pow_le_pow_left₀ hS scale i) (pow_nonneg hS i)
          (mul_nonneg (Nat.cast_nonneg _) hK)
        exact mul_le_mul (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _))
          (dj (l-i) ((Nat.sub_le l i).trans hl)) (norm_nonneg _) (by positivity)
      _ = K*(J.factorial:ℝ)*«D»*(∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*H^i*(1:ℝ)^(l-i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [one_pow]
        ring
      _ = _ := by rw [demand_binomial_sum]
  unfold spatialWeightedDemandFee
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*W*(«D»+K*(J.factorial:ℝ)*«D»*(H+1)^(k-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
      have lj := (Nat.sub_le k i).trans hk
      have fee_nonneg : 0 ≤ spatialMeanReaderFee row demand x J (k-i) K := by
        unfold spatialMeanReaderFee
        exact Finset.sum_nonneg fun _ _ => by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (wj i ij) (Nat.cast_nonneg _))
        (add_le_add (dj (k-i) lj) (inner (k-i) lj))
        (add_nonneg (norm_nonneg _) fee_nonneg) (mul_nonneg (Nat.cast_nonneg _) hW)
    _ = W*«D»*((∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(1:ℝ)^(k-i)) +
        K*(J.factorial:ℝ)*(∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(H+1)^(k-i))) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, one_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = W*«D»*((2:ℝ)^k + K*(J.factorial:ℝ)*(2+H)^k) := by
      rw [demand_binomial_sum, demand_binomial_sum, show (1:ℝ)+1=2 by norm_num,
        show 1+(H+1)=2+H by ring]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hD)
      apply add_le_add (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 2+H) hk)
        (mul_nonneg hK (Nat.cast_nonneg _))

/-- The two complete demands satisfy a common bound at every original observation
point. The input weight is multiplied into each demand exactly once. Dilation
preserves the row at the center and hence the previously purchased operator price. -/
theorem FullMeanReaderJetPrice.dilated_weighted_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁, Q≠0 → 0<metric Q Q)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω B : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R «D» W : ℝ}
    (rj : WeightedJetBound J v B row R) (dj : WeightedJetBound J v B demand «D»)
    (wj : WeightedJetBound J v B weight W) (x : X) (hx : x∈Ω) (obs : x∈B) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k ≤ J) :
    let H := 1 + ((J:ℝ)+1)*R
    let fee := W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J)
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x‖ ≤ fee ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x‖ ≤ fee := by
  intro H fee
  let φ := fun t : X => x+(v:ℝ) • t
  have φsmooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have mid : φ 0 = x := by simp [φ]
  have mem : (0:X) ∈ φ ⁻¹' Ω := by
    change φ 0 ∈ Ω
    rwa [mid]
  have r0 : FullMetricRowJetPrice metric J K ((row ∘ φ) 0) := by simpa only [Function.comp_apply, mid] using hR
  have p0 : FullMeanReaderJetPrice metric J K ((row ∘ φ) 0) := by simpa only [Function.comp_apply, mid] using hP
  have old := FullMeanReaderJetPrice.weighted_spatial_demand_parts metric positive
    (row ∘ φ) (demand ∘ φ) (weight ∘ φ) (opened.preimage φsmooth.continuous)
    (sr.comp φsmooth.contDiffOn (fun _ h => h)) (sd.comp φsmooth.contDiffOn (fun _ h => h))
    (sw.comp φsmooth.contDiffOn (fun _ h => h)) 0 mem J K r0 p0 k hk
  have estimated := bounded_spatial_demand_fee (row ∘ φ) (demand ∘ φ) (weight ∘ φ) 0 J k hk
    ((norm_nonneg _).trans hP.1) rj.1 dj.1 wj.1 (bounded_material_dilated_jet row obs rj)
    (bounded_material_dilated_jet demand obs dj) (bounded_material_dilated_jet weight obs wj)
  have pRow := norm_material_dilated_jet
    (fun z => weight z • fullRowDemand metric (row z) (demand z)) x v k
  have pKernel := norm_material_dilated_jet
    (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x v k
  exact ⟨pRow.symm.trans_le (old.1.trans estimated), pKernel.symm.trans_le (old.2.trans estimated)⟩



/-- Uniform comparison of two kernels around a compact family of surjections.
The pivot is fixed for each neighborhood. Pulling the perturbed direction back
to that pivot covers the entire perturbed unit sphere. The return graph lands
in the kernel at exactly the requested nominal parameter. -/
theorem compact_kernel_sphere_approximation
    (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → ∀ v∈F.ker,‖v‖=1 →
      ∃ u∈C.ker,‖u‖=1 ∧ ‖v-u‖<ε₁ := by
  classical
  have patch (i : K) : ∃ r>0,∀ A∈Metric.ball i.val r,
      (rankQBlockA i.val A).IsInvertible ∧ ∀ σ : i.val.ker,‖σ‖=1 →
        ‖normalizedStressGraph i.val A σ-(σ:S₁)‖<ε₁/2 := by
    have hi : (rankQBlockA i.val i.val).IsInvertible := by
      rw [rankQBlockA_self]
      exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
    have piv := ((rankQBlockA_contDiff i.val).continuous.continuousAt (x:=i.val)).tendsto.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
    have «near» := piv.and (normalizedStressGraph_uniform_near_self i.val (half_pos pos))
    obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp «near»
    exact ⟨r,hr,good⟩
  choose radius positive good using patch
  let U := fun i : K => Metric.ball i.val (radius i/2)
  have cover : K⊆⋃ i : K,U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (positive _))⟩
  obtain ⟨I,sub⟩ := compact.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  obtain ⟨δ,hδ,small⟩ := positive_floor_on_finset (fun i => radius i/2)
    (fun i => half_pos (positive i)) I
  refine ⟨δ,hδ,?_⟩
  intro C hC F close v hv unit
  obtain ⟨i,hi,Cin⟩ := mem_iUnion₂.mp (sub hC)
  have dC : dist C i.val<radius i/2 := Metric.mem_ball.mp Cin
  have dF : dist F i.val<radius i := by
    calc
      _ ≤ dist F C+dist C i.val := dist_triangle F C i.val
      _ < radius i/2+radius i/2 :=
        add_lt_add_of_le_of_lt ((show dist F C≤δ by simpa only [dist_eq_norm] using close).trans (small i hi)) dC
      _ = radius i := add_halves _
  obtain ⟨hFc,fc⟩ := good i F (Metric.mem_ball.mpr dF)
  obtain ⟨hCc,cc⟩ := good i C (Metric.mem_ball.mpr (dC.trans (half_lt_self (positive i))))
  obtain ⟨s,hs,eqv⟩ := normalizedStressGraph_surjective i.val F hFc v hv unit
  let u := normalizedStressGraph i.val C s
  have nz : s≠0 := by
    intro z
    rw [z,norm_zero] at hs
    exact zero_ne_one hs
  refine ⟨u,normalizedStressGraph_mem i.val C (onto i.val i.property) hCc s,
    normalizedStressGraph_norm i.val C nz,?_⟩
  have dv : ‖v-(s:S₁)‖<ε₁/2 := by rw [←eqv]; exact fc s hs
  have du : ‖(s:S₁)-u‖<ε₁/2 := by rw [norm_sub_rev]; exact cc s hs
  calc
    ‖v-u‖ ≤ ‖v-(s:S₁)‖+‖(s:S₁)-u‖ := by simpa only [dist_eq_norm] using dist_triangle v (s:S₁) u
    _ < ε₁/2+ε₁/2 := add_lt_add dv du
    _ = ε₁ := add_halves _

/-- Radial normalization in a varying prescribed metric. The Euclidean
unit direction is the argument of the Schur graph, while the returned
vector has energy one in the metric at the same material base. -/
def energyUnitRadial {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁) : S₁ :=
  (Real.sqrt (energy (x,v)))⁻¹ • v

theorem energyUnitRadial_one {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁)
    (pos : 0<energy (x,v)) (scale : ∀ r : ℝ,energy (x,r • v)=r*r*energy (x,v)) :
    energy (x,energyUnitRadial energy x v)=1 := by
  let a := Real.sqrt (energy (x,v))
  have ha : a≠0 := (Real.sqrt_pos.mpr pos).ne'
  have sq : a^2=energy (x,v) := Real.sq_sqrt pos.le
  change energy (x,a⁻¹ • v)=1
  rw [scale,←sq]
  field_simp [ha]

private theorem energyUnitRadial_recover {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁)
    (nz : v≠0) (unit : energy (x,v)=1)
    (scale : ∀ r : ℝ,energy (x,r • v)=r*r*energy (x,v)) :
    energyUnitRadial energy x (‖v‖⁻¹ • v)=v := by
  have normpos := norm_pos_iff.mpr nz
  have sc : Real.sqrt (energy (x,‖v‖⁻¹ • v))=‖v‖⁻¹ := by
    rw [scale,unit,mul_one,←sq,Real.sqrt_sq (inv_nonneg.mpr normpos.le)]
  change (Real.sqrt (energy (x,‖v‖⁻¹ • v)))⁻¹ • (‖v‖⁻¹ • v)=v
  rw [sc,inv_inv,smul_smul,mul_inv_cancel₀ normpos.ne',one_smul]

/-- The uniform stress radius remains valid with the varying original
metric at a fixed material point, for every direction of the perturbed
kernel. No basis of either kernel varies in this statement. -/
theorem compact_energy_kernel_approximation
    {X : Type*} [PseudoMetricSpace X] (B : Set X) (compact : IsCompact B)
    (K : Set (S₁→L[ℝ] N₁)) (compactK : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (energy : X×S₁→ℝ) (co : ContinuousOn energy (B ×ˢ univ))
    (positive : ∀ x∈B,∀ v : S₁,v≠0 → 0<energy (x,v))
    (scale : ∀ x∈B,∀ (v : S₁) (r : ℝ),energy (x,r • v)=r*r*energy (x,v))
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ x∈B,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → ∀ v∈F.ker,energy (x,v)=1 →
      ∃ u∈C.ker,energy (x,u)=1 ∧ ‖v-u‖<ε₁ := by
  let U := B ×ˢ Metric.sphere (0:S₁) 1
  have kc : IsCompact U := compact.prod (isCompact_sphere _ _)
  have epos (w : X×S₁) (hw : w∈U) : 0<energy w := by
    apply positive w.1 hw.1 w.2
    intro z
    have unit := mem_sphere_zero_iff_norm.mp hw.2
    rw [z,norm_zero] at unit
    exact zero_ne_one unit
  have radial : ContinuousOn (fun w : X×S₁ => energyUnitRadial energy w.1 w.2) U := by
    have econt : ContinuousOn energy U := co.mono (fun w h => ⟨h.1,mem_univ _⟩)
    exact (econt.sqrt.inv₀ (fun w h => (Real.sqrt_pos.mpr (epos w h)).ne')).smul continuous_snd.continuousOn
  have uc := kc.uniformContinuousOn_of_continuous radial
  obtain ⟨η,hη,transfer⟩ := Metric.uniformContinuousOn_iff.mp uc ε₁ pos
  obtain ⟨δ,hδ,«near»⟩ := compact_kernel_sphere_approximation K compactK onto η hη
  refine ⟨δ,hδ,?_⟩
  intro x hx C hC F close v hv unit
  have nz : v≠0 := by
    rintro rfl
    have hz := scale x hx 0 0
    simp only [zero_smul,zero_mul] at hz
    exact zero_ne_one (hz.symm.trans unit)
  let v₁ := ‖v‖⁻¹ • v
  have vu : ‖v₁‖=1 := norm_smul_inv_norm nz
  obtain ⟨u,hu,uu,hdist⟩ := «near» C hC F close v₁ (F.ker.smul_mem _ hv) vu
  let u₁ := energyUnitRadial energy x u
  have live : 0<energy (x,u) := epos (x,u) ⟨hx,mem_sphere_zero_iff_norm.mpr uu⟩
  refine ⟨u₁,C.ker.smul_mem _ hu,energyUnitRadial_one energy x u live (scale x hx u),?_⟩
  have vd : dist (x,v₁) (x,u)<η := by
    change max (dist x x) (dist v₁ u)<η
    rw [dist_self,max_eq_right (dist_nonneg:0≤dist v₁ u),dist_eq_norm]
    exact hdist
  have final := transfer (x,v₁) ⟨hx,mem_sphere_zero_iff_norm.mpr vu⟩ (x,u)
    ⟨hx,mem_sphere_zero_iff_norm.mpr uu⟩ vd
  change dist (energyUnitRadial energy x v₁) u₁<ε₁ at final
  rw [energyUnitRadial_recover energy x v nz unit (scale x hx v),dist_eq_norm] at final
  exact final

end UnitKernelTransport

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
