import CriticalEmbedding.Convergence.PhysicalAppendedTemplateProbe
import CriticalEmbedding.Feedback.HistoryFramePrice

/-! Transfer a nominated physical pencil to a preselected normal
frame without paying the mark-dependent change of basis as a late
constant. The row graph is evaluated at the actual sampled shape. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open MeasuredCluster
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
variable {n h m N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {A S F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
variable {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

namespace ReferenceOutputRoom.SamplingTemplate

variable {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {packet : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {angular : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)
local notation "ProbeRaw" => (A × (Yout →L[ℝ] Yout)) ×
  ((S →L[ℝ] Yout) × (Model →L[ℝ] S →L[ℝ] Yout))



private theorem pivot_kernel (C₀ C : S →L[ℝ] Yout)
    (onto : Surjective C₀) (pivot : (rankQBlockA C₀ C).IsInvertible) (q : C₀.ker) :
    rankQKernelGraph C₀ C q ∈ C.ker := by
  let v : C₀.range := ⟨C (rankQKernelGraph C₀ C q),onto _⟩
  have projection : C₀.range.orthogonalProjectionOnto v = 0 :=
    rankQKernelGraph_range_block C₀ C pivot q
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at projection
  exact congrArg Subtype.val projection

/-- Half of a paid tube has compact closure in the full tube, even
when the set of stem values nominated by one cell is not closed. -/
theorem inner_graph_price (C₀ : S →L[ℝ] Yout)
    (K : Set (S →L[ℝ] Yout)) (compact : IsCompact K)
    (family : Set (S →L[ℝ] Yout)) (subset : family ⊆ K)
    (onto : Surjective C₀) (pos : 0 < ρ)
    (pivot : ∀ C ∈ family, ∀ C' : S →L[ℝ] Yout, ‖C'-C‖ ≤ ρ →
      (rankQBlockA C₀ C').IsInvertible) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ C ∈ family, ∀ C' : S →L[ℝ] Yout, ‖C'-C‖ ≤ ρ/2 →
      ∀ q : C₀.ker, rankQKernelGraph C₀ C' q ∈ C'.ker ∧
        ‖rankQKernelGraph C₀ C' q‖ ≤ bound*‖q‖ := by
  letI : ProperSpace (S →L[ℝ] Yout) := FiniteDimensional.proper ℝ _
  let pool := {C' : S →L[ℝ] Yout | ∃ C ∈ family, ‖C'-C‖ ≤ ρ/2}
  have poolCompact : IsCompact (closure pool) := by
    have large : IsCompact (Metric.cthickening (ρ/2) K) := compact.cthickening
    apply large.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ large.isClosed
    rintro C' ⟨C,hC,near₀⟩
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (subset hC)
      ((dist_eq_norm _ _).trans_le near₀)
  have secure (C' : S →L[ℝ] Yout) (h : C' ∈ closure pool) :
      (rankQBlockA C₀ C').IsInvertible := by
    obtain ⟨C₁,⟨C,hC,small⟩,close₀⟩ := Metric.mem_closure_iff.mp h (ρ/2) (half_pos pos)
    refine pivot C hC C' ?_
    rw [←dist_eq_norm]
    rw [←dist_eq_norm] at small
    exact (dist_triangle _ C₁ _).trans
      ((add_le_add close₀.le small).trans_eq (add_halves ρ))
  have regular : ContinuousOn (rankQKernelGraph C₀) (closure pool) :=
    fun C' hw => (schur_graphs_smooth_at_pivot C₀ C' (secure C' hw)).1.continuousAt.continuousWithinAt
  obtain ⟨A₀,fee⟩ := poolCompact.exists_bound_of_continuousOn (f:=rankQKernelGraph C₀) regular
  refine ⟨max A₀ 0,le_max_right _ _,?_⟩
  intro C hc C' near₀ q
  have hx : C' ∈ closure pool := subset_closure ⟨C,hc,near₀⟩
  exact ⟨pivot_kernel C₀ C' onto (secure C' hx) q,
    ((rankQKernelGraph C₀ C').le_opNorm q).trans (mul_le_mul_of_nonneg_right
      ((fee C' hx).trans (le_max_left _ _)) (norm_nonneg _))⟩
#print axioms inner_graph_price

/-- The bound uses only the fixed packet and the original window. It
does not quantify over a new sample-dependent kernel cap. -/
theorem probe_frame_price (k : T.centers) (paid : T.QuadraticWindows)
    (cp : ContinuousOn packet B) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ τ : ℝ, τ ≤ ρ/2 →
      ∀ w ∈ nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
        (T.window k) τ, ∀ q : (T.nominatedShape k).ker,
        rankQKernelGraph (T.nominatedShape k) w.2.1 q ∈ w.2.1.ker ∧
          ‖rankQKernelGraph (T.nominatedShape k) w.2.1 q‖ ≤ bound*‖q‖ := by
  let anchors := i.core ×ˢ orthogonalOutputActions Yout
  let anchor := outputOrbitShape (i.shape packet)
  have ck : ContinuousOn (i.shape packet) i.core :=
    i.continuousCarrier.clm_comp (cp.mono i.subset)
  have lift (u : A × (Yout →L[ℝ] Yout)) (hu : u∈anchors) : u.1∈i.core := hu.1
  have c₀ : ContinuousOn anchor anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have compact : IsCompact (anchor '' anchors) :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=Yout))).image_of_continuousOn c₀
  let family := (fun z : anchors => anchor z.val) '' T.window k
  have inside : family ⊆ anchor '' anchors := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have pivot : T.ShapePivotRadius ρ := T.shapePivotRadius_smaller paid ρ T.positive le_rfl
  have onto : Surjective (T.nominatedShape k) := (T.source k.val).onto
  obtain ⟨bound,bp,all⟩ := inner_graph_price (T.nominatedShape k)
    (anchor '' anchors) compact family inside onto T.positive (by
      rintro _ ⟨z,hz,rfl⟩ C gap
      exact pivot k z hz C gap)
  refine ⟨bound,bp,?_⟩
  intro τ small w hw q
  obtain ⟨z,hz,_,shape,_⟩ := hw
  exact all _ ⟨z,hz,rfl⟩ w.2.1 (shape.trans small) q
#print axioms probe_frame_price

/-- The *same* covector columns and row basis as for the nominated
Hessian can be inserted here. The isometric frame belongs to the
actual output row, and is allowed to vary after the price is fixed. -/
theorem probe_registered_frame [FiniteDimensional ℝ F] (k : T.centers)
    (paid : T.QuadraticWindows) (cp : ContinuousOn packet B)
    (β : Basis (Fin n) ℝ (StrongDual ℝ Model))
    (rows : Basis (Fin n) ℝ (T.nominatedShape k).ker)
    (normal : Basis (Fin n) ℝ (StrongDual ℝ Model))
    (basis : Basis (Fin n) ℝ F) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ τ : ℝ, τ ≤ ρ/2 →
      ∀ w ∈ nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
        (T.window k) τ, ∀ e₀ : w.2.1.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ Model,
      |(nativeRegisteredPencilMatrix j β
        (fun l => rankQKernelGraph (T.nominatedShape k) w.2.1 (rows l)) ξ).det| ≤
      cost * |(nativeRegisteredPencilMatrix j normal
        (fun l => (e₀.symm (basis l) : S)) ξ).det| := by
  obtain ⟨bound,bp,all⟩ := T.probe_frame_price k paid cp
  obtain ⟨cost,one,price⟩ := history_frame_price (S:=S) normal basis
    (bound*‖fun l => rows l‖) ‖fun l => β l‖
  refine ⟨cost,one,?_⟩
  intro τ small w hw e₀ ξ
  let read := fun l => rankQKernelGraph (T.nominatedShape k) w.2.1 (rows l)
  have active : ∀ l, read l ∈ w.2.1.ker := fun l => (all τ small w hw (rows l)).1
  have debit : ∀ l, ‖read l‖ ≤ bound*‖fun t => rows t‖ :=
    fun l => (all τ small w hw (rows l)).2.trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun t => rows t) l) bp)
  obtain ⟨R,C,hr,hc,cap⟩ := price w.2.1.ker e₀ read β active debit
    (fun l => norm_le_pi_norm (fun t => β t) l)
  have det := nativeRegisteredPencilMatrix_change j normal β (fun l => (e₀.symm (basis l) : S))
    read R C hr hc ξ
  change |(nativeRegisteredPencilMatrix j β read ξ).det| ≤ _
  rw [det,abs_mul]
  exact mul_le_mul_of_nonneg_right cap (abs_nonneg _)
#print axioms probe_registered_frame

end ReferenceOutputRoom.SamplingTemplate
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
