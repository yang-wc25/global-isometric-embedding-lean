import CriticalEmbedding.Endpoint.NativeKernelMaterial
import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum

/-!
# Uniform prices on one material kernel graph

The basis at each center is transported from a single central kernel.
The observation projection is the original material projection. A
two-variable inverse converts the Riesz-projected test tensor into
coordinates of those exact continued rows throughout a common window.
-/
noncomputable section
open Set Filter Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical InnerProductSpace NNReal Matrix ComplexOrder
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open Convergence Convergence.Smoothing CriticalEmbedding.Installation CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem graph_evaluation_jet {n J : ℕ} {S V : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (E n)} {x : E n} (openU : IsOpen U) (sub : ({x} : Set (E n)) ⊆ U)
    (v : {r : ℝ // 0 < r}) (v1 : (v : ℝ) ≤ 1) (t : S) (f : E n → S →L[ℝ] V) (C : ℝ)
    (smoo : ContDiffOn ℝ ∞ f U) (hC : 0 ≤ C) (bound : ∀ a ≤ J, ‖iteratedFDeriv ℝ a f x‖ ≤ C) :
    ForcingJet J v U {x} (fun y => f y t) (‖t‖ * C) := by
  have full : ForcingJet J v U {x} f C := by
    refine ⟨smoo,smoo.of_le (by simp),hC,?_⟩
    intro j hj y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le v1)).trans (bound j hj)
  let ev := ContinuousLinearMap.apply ℝ V t
  have norm : ‖ev‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun L => (L.le_opNorm t).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear openU sub ev full).increase (mul_le_mul_of_nonneg_right norm hC)

private theorem graph_segment_entry_bound {n : ℕ} {κ : Type*} [Fintype κ]
    (W : E n ≃L[ℝ] E n) (M : E n → Matrix κ (Fin n) ℂ) (a : κ) (i : Fin n) (y : E n)
    {P back b : ℝ} {h order : ℕ} (β : ℕ) (hP : 0 ≤ P)
    (hBack : ‖W.symm.toContinuousLinearMap‖ ≤ back) (hb : 0 ≤ b) (small : b ≤ 1) (limit : h ≤ order)
    (physical : ‖iteratedFDeriv ℝ h (fun t => M t a i) (W.symm y)‖ ≤ P) :
    b^β * ‖iteratedFDeriv ℝ h (fun t => sourceCoordinates W M t a i) y‖ ≤ P * (max 1 back)^order := by
  have coframe := inverse_coframe_entry_jet W M (W.symm y) h a i
  rw [W.apply_symm_apply] at coframe
  have shrink := pow_le_pow_left₀ (norm_nonneg _) (hBack.trans (le_max_right 1 back)) h
  have one : 1 ≤ max 1 back := le_max_left _ _
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb small)).trans
    (coframe.trans (mul_le_mul physical (shrink.trans (pow_le_pow_right₀ one limit)) (by positivity) hP))

section Slices
variable {Z E V «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype «ι»]

/-- Price the observer derivatives on the true compact product using
the joint open-buffer germs. The row type may depend on its order. -/
theorem exists_compact_observer_price (U : Set Z) (O : Set E) (ou : IsOpen U) (oo : IsOpen O)
    (K : Set Z) (A : Set E) (kU : K⊆U) (aO : A⊆O) (ck : IsCompact K) (ca : IsCompact A)
    (f : «ι» → Z × E → V) (reg : ∀ a,ContDiffOn ℝ ∞ (f a) (U ×ˢ O)) (J : ℕ) :
    ∃ C ≥ (0:ℝ),∀ z∈K,∀ x∈A,∀ a,∀ j≤J,
      ‖iteratedFDeriv ℝ j (fun y => f a (z,y)) x‖≤C := by
  classical
  have prodK : K ×ˢ A⊆U ×ˢ O := Set.prod_mono kU aO
  obtain ⟨C,paid⟩ : ∃ C : «ι» × Fin (J+1) → ℝ,∀ a : «ι» × Fin (J+1),∀ q∈K ×ˢ A,
      ‖iteratedFDeriv ℝ a.2.val (fun y => f a.1 (q.1,y)) q.2‖≤C a := by
    choose C inputs using fun a : «ι» × Fin (J+1) =>
      (ck.prod ca).exists_bound_of_continuousOn
        ((spatial_slice_jet_smoothOn (f a.1) (U ×ˢ O) (ou.prod oo) (reg a.1) a.2.val).continuousOn.mono prodK)
    exact ⟨C,inputs⟩
  obtain ⟨B,bound⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro z hz x hx a j hj
  let index : «ι» × Fin (J+1) := (a,⟨j,by omega⟩)
  exact (paid index (z,x) ⟨hz,hx⟩).trans ((bound ⟨index,rfl⟩).trans (le_max_right _ _))

end Slices

private theorem graph_family_jet_price {n : ℕ} {κ S V : Type*}
    [Fintype κ] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U K A : Set (E n)} (op : IsOpen U) (ki : K ⊆ U) (ai : A ⊆ U)
    (ck : IsCompact K) (ca : IsCompact A) (J : ℕ)
    (f : κ → E n → E n → S →L[ℝ] V)
    (reg : ∀ a, ContDiffOn ℝ ∞ (fun p : E n × E n => f a p.1 p.2) (U ×ˢ U)) :
    ∃ P ≥ (0:ℝ), ∀ z∈K, ∀ x∈A, ∀ v : {r : ℝ // 0 < r}, (v:ℝ) ≤ 1 → ∀ t : S,
      ∀ a, ForcingJet J v U {x} (fun y => f a z y t) (‖t‖*P) := by
  obtain ⟨P,hP,cb⟩ := exists_compact_observer_price U U op op K A ki ai ck ca
    (fun (a : κ) (p : E n × E n) => f a p.1 p.2) reg J
  refine ⟨P,hP,?_⟩
  intro z hz x hx v v1 t a
  have pair : ContDiffOn ℝ ∞ (fun y : E n => (z,y)) U := contDiffOn_const.prodMk contDiffOn_id
  have smooth : ContDiffOn ℝ ∞ (f a z) U :=
    (reg a).comp pair (fun _ hy => ⟨ki hz,hy⟩)
  exact graph_evaluation_jet op (singleton_subset_iff.mpr (ai hx)) v v1 t (f a z) P smooth hP
    (fun j hj => cb z hz x hx a j hj)

private theorem graph_coordinate_jet_prices {n : ℕ} {κ S V W : Type*}
    [Fintype κ] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U K A : Set (E n)} (op : IsOpen U) (ki : K ⊆ U) (ai : A ⊆ U)
    (ck : IsCompact K) (ca : IsCompact A) (J : ℕ)
    (f : κ → E n → E n → S →L[ℝ] V)
    (reg : ∀ a, ContDiffOn ℝ ∞ (fun p : E n × E n => f a p.1 p.2) (U ×ˢ U))
    (g : E n → S →L[ℝ] W) (rq : ContDiffOn ℝ ∞ g U) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ z∈K, ∀ x∈A, ∀ v : {r : ℝ // 0 < r}, (v:ℝ) ≤ 1 → ∀ t : S,
      (∀ a, ForcingJet J v U {x} (fun y => f a z y t) (‖t‖*P)) ∧
        ForcingJet J v U {x} (fun y => g y t) (‖t‖*Q) := by
  obtain ⟨P,hP,cb⟩ := graph_family_jet_price op ki ai ck ca J f reg
  obtain ⟨Q,hQ,qb⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => A) (fun _ => ca)
    (fun _ => g) (fun _ y hy => rq.contDiffAt (op.mem_nhds (ai hy))) 0 J
  refine ⟨P,Q,hP,hQ,?_⟩
  intro z hz x hx v v1 t
  exact ⟨cb z hz x hx v v1 t,graph_evaluation_jet op (singleton_subset_iff.mpr (ai hx)) v v1 t
    g Q rq hQ (fun a ha => qb () a ha x hx)⟩

variable {n k : ℕ} {S M : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable («D» : NormalMeanChart S k F e σ)
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "Pos" => {r : ℝ // 0<r}
local notation "I₀" => Fin n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

def graphMaterialProjection (x : X₀) : S →L[ℝ] S :=
  ContinuousLinearMap.id ℝ S-(metricRowRightInverse («D».metric x) («D».row x)).comp («D».row x)

def graphRieszProjection (x : X₀) : S →L[ℝ] S :=
  ContinuousLinearMap.id ℝ S-
    (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row x)).comp («D».row x)

theorem graphRieszProjection_smooth : ContDiffOn ℝ ∞ (graphRieszProjection «D») «D».domain := by
  have inv := (contMDiffOn_metricRowRightInverse
    (fun _ : X₀ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) «D».row contMDiffOn_const
    «D».rowSmooth.contMDiffOn (fun _ _ q hq => real_inner_self_pos.mpr hq) «D».onto).contDiffOn
  exact contDiffOn_const.sub (inv.clm_comp «D».rowSmooth)

theorem graphRieszProjection_mem (x : X₀) (hx : x∈«D».domain) (t : S) :
    graphRieszProjection «D» x t∈(«D».row x).ker := by
  let A := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  change «D».row x (t-metricRowRightInverse A («D».row x) («D».row x t))=0
  have right := metricRowRightInverse_rightInverse A (fun a ha => real_inner_self_pos.mpr ha)
    («D».row x) («D».onto x hx) («D».row x t)
  exact (map_sub («D».row x) _ _).trans (sub_eq_zero.mpr right.symm)

section Inverse
variable {o : E n} (c : KernelAtlasChart «D».row («D».row o).ker o)

/-- The square matrix acts on one fixed Hilbert space for both
variables. At a common center it is the identity in the graph chart. -/
def kernelGraphTransfer (c : KernelAtlasChart «D».row («D».row o).ker o) (z x : X₀) :
    («D».row o).ker →L[ℝ] («D».row o).ker :=
  c.coordinates.comp ((graphMaterialProjection «D» x).comp (c.inclusion z))

theorem kernelGraphTransfer_diagonal (z : X₀) (hz : z∈c.domain) :
    kernelGraphTransfer «D» c z z=ContinuousLinearMap.id ℝ («D».row o).ker := by
  apply ContinuousLinearMap.ext
  intro v
  change c.coordinates («D».kernelPart z (c.inclusion z v))=v
  have src := c.inclusion_eq z hz v
  have mem : c.inclusion z v∈(«D».row z).ker := by rw [src]; exact (c.fiberEquiv z hz v).property
  have fix : «D».kernelPart z (c.inclusion z v)=c.inclusion z v := by
    unfold NormalMeanChart.kernelPart
    rw [show «D».row z (c.inclusion z v)=0 from mem,map_zero,sub_zero]
  rw [fix,src,c.coordinates_eq z hz (c.fiberEquiv z hz v),(c.fiberEquiv z hz).symm_apply_apply]

theorem kernelGraphTransfer_joint (sub : c.domain⊆«D».domain) :
    ContDiffOn ℝ ∞ (fun q : X₀ × X₀ => kernelGraphTransfer «D» c q.1 q.2) (c.domain ×ˢ c.domain) := by
  have pr := (nativeKernelProjector_smooth «D»).comp contDiffOn_snd (fun (q : X₀ × X₀) (hq : q ∈ c.domain ×ˢ c.domain) => sub hq.2)
  have inc := c.smooth_inclusion.comp contDiffOn_fst (fun (q : X₀ × X₀) (hq : q ∈ c.domain ×ˢ c.domain) => hq.1)
  exact contDiffOn_const.clm_comp (pr.clm_comp inc)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)

def kernelGraphDual (c : KernelAtlasChart «D».row («D».row o).ker o)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    (a : κ) (z x : X₀) : StrongDual ℝ S :=
  (basis.coord a).toContinuousLinearMap.comp
    ((kernelGraphTransfer «D» c z x).inverse.comp (c.coordinates.comp (graphRieszProjection «D» x)))

private theorem graph_equal_of_coordinates (x : X₀) (hx : x∈c.domain) (a b : S)
    (ha : a∈(«D».row x).ker) (hb : b∈(«D».row x).ker) (same : c.coordinates a=c.coordinates b) : a=b := by
  have coords := (c.coordinates_eq x hx ⟨a,ha⟩).symm.trans (same.trans (c.coordinates_eq x hx ⟨b,hb⟩))
  exact congrArg Subtype.val ((c.fiberEquiv x hx).symm.injective coords)

/-- Expansion in the oblique material rows of the actual selected
transport basis. The tensor being expanded uses the physical Riesz
right inverse, which can differ from the material right inverse. -/
theorem kernelGraphDual_expands (z x : X₀) (hx : x∈c.domain) (dx : x∈«D».domain)
    (unit : (kernelGraphTransfer «D» c z x).IsInvertible) (t : S) :
    graphRieszProjection «D» x t =
      ∑ a,kernelGraphDual «D» c basis a z x t • nativeGraphRows «D» c basis z x a := by
  let A := (graphMaterialProjection «D» x).comp (c.inclusion z)
  let b := graphRieszProjection «D» x t
  let v := (kernelGraphTransfer «D» c z x).inverse (c.coordinates b)
  have eq : A v=b := by
    apply graph_equal_of_coordinates «D» c x hx (A v) b («D».kernelPart_mem dx _) (graphRieszProjection_mem «D» x dx t)
    exact unit.self_apply_inverse (c.coordinates b)
  have exp := congrArg (fun u => A u) (basis.sum_repr v)
  calc
    _=A v := eq.symm
    _=∑ a,basis.repr v a • A (basis a) := by simpa only [map_sum,map_smul] using exp.symm
    _=_ := rfl

/-- One ball works as both center window and observer window. Its
radius is fixed before all grades, sample sites and lattice widths. -/
theorem exists_kernelGraph_transfer_window (sub : c.domain⊆«D».domain) :
    ∃ radius > (0:ℝ),ball o radius⊆c.domain ∧
      (∀ z∈ball o radius,∀ x∈ball o radius,(kernelGraphTransfer «D» c z x).IsInvertible) ∧
      (∀ a : κ,ContDiffOn ℝ ∞ (fun p : X₀ × X₀ => kernelGraphDual «D» c basis a p.1 p.2)
        (ball o radius ×ˢ ball o radius)) ∧
      ∀ z∈ball o radius,∀ x∈ball o radius,∀ t : S,graphRieszProjection «D» x t=
        ∑ a,kernelGraphDual «D» c basis a z x t • nativeGraphRows «D» c basis z x a := by
  let f := fun p : X₀ × X₀ => kernelGraphTransfer «D» c p.1 p.2
  let W := c.domain ×ˢ c.domain
  let O := W ∩ f ⁻¹' {u : («D».row o).ker →L[ℝ] («D».row o).ker | u.IsInvertible}
  have wOpen : IsOpen W := c.isOpen_domain.prod c.isOpen_domain
  have regular := kernelGraphTransfer_joint «D» c sub
  have openO : IsOpen O := regular.continuousOn.isOpen_inter_preimage wOpen ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have oIn : (o,o)∈O := by
    refine ⟨⟨c.center_mem,c.center_mem⟩,?_⟩
    change (kernelGraphTransfer «D» c o o).IsInvertible
    rw [kernelGraphTransfer_diagonal «D» c o c.center_mem]
    exact ⟨ContinuousLinearEquiv.refl ℝ («D».row o).ker,rfl⟩
  obtain ⟨r,hr,«near»⟩ := Metric.isOpen_iff.mp openO (o,o) oIn
  let U := ball o r
  have hit (z x : X₀) (hz : z∈U) (hx : x∈U) : (z,x)∈O := by
    apply «near»
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hz hx
  have uIn : U⊆c.domain := fun z hz => (hit z z hz hz).1.1
  have inv (z x : X₀) (hz : z∈U) (hx : x∈U) : (kernelGraphTransfer «D» c z x).IsInvertible :=
    (hit z x hz hx).2
  have smoothInv : ContDiffOn ℝ ∞ (fun p : X₀ × X₀ => (f p).inverse) (U ×ˢ U) := by
    intro p hp
    exact ((inv p.1 p.2 hp.1 hp.2).contDiffAt_map_inverse.comp p
      (regular.contDiffAt (wOpen.mem_nhds ⟨uIn hp.1,uIn hp.2⟩))).contDiffWithinAt
  have q := (graphRieszProjection_smooth «D»).comp contDiffOn_snd (show MapsTo Prod.snd (U ×ˢ U) «D».domain
    from fun p hp => sub (uIn hp.2))
  refine ⟨r,hr,uIn,fun z hz x hx => inv z x hz hx,?_,?_⟩
  · intro a
    exact contDiffOn_const.clm_comp (smoothInv.clm_comp (contDiffOn_const.clm_comp q))
  · intro z hz x hx t
    exact kernelGraphDual_expands «D» c basis z x (uIn hx) (sub (uIn hx)) (inv z x hz hx) t

end Inverse

section Raw
variable {o : E n} (c : KernelAtlasChart «D».row («D».row o).ker o)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
local notation "MatR" => I₀ → I₀ → ℝ
local notation "Params" => (X₀ × StrongDual ℝ X₀) × MatR
local notation "Tag" => Unit ⊕ (Unit ⊕ I₀)

/-- Apply the real directional matrix to the physical rows before the
last change of observer. This leaves the inverse coframe as one linear
precomposition on each of the three matrix functions. -/
def nativeGraphRawMatrix (G : X₀ → Y₀) (p : Params) (tag : Tag) (y : X₀) : Matrix κ I₀ ℂ :=
  let T := physicalStressArrays «D».stress G (nativeGraphRows «D» c basis p.1.1) p.1.2
  tag.elim (fun _ => Complex.I • T.carrier y)
    (fun q => q.elim (fun _ => T.connection y) (fun i => directionChange p.2 (fun l => T.direction l y) i))

theorem nativeGraphRawMatrix_joint (G : X₀ → Y₀) (regular : ContDiffOn ℝ ∞ G «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ G x)) (tag : Tag) (a : κ) (i : I₀) :
    let U := (c.domain ×ˢ (univ : Set (StrongDual ℝ X₀))) ×ˢ (univ : Set MatR)
    ContDiffOn ℝ ∞ (fun q : Params × X₀ => nativeGraphRawMatrix «D» c basis G q.1 tag q.2 a i) (U ×ˢ «D».domain) := by
  intro U
  let z := fun p : Params => p.1.1
  have center : ContDiffOn ℝ ∞ z U := (contDiff_fst.comp contDiff_fst).contDiffOn
  have hit : MapsTo z U c.domain := fun p hp => hp.1.1
  have freq : ContDiffOn ℝ ∞ (fun p : Params => p.1.2) U :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  cases tag with
  | inl u =>
    exact contDiffOn_const.mul (nativeGraphSymbol_joint «D» c basis U z _ center hit freq a i)
  | inr tag =>
    cases tag with
    | inl u => exact nativeGraphConnection_joint «D» c basis U z center hit G regular imm a i
    | inr l =>
      have entry (j : I₀) : ContDiff ℝ ∞ (fun q : Params × X₀ => (q.1.2 l j:ℂ)) := by
        have h : ContDiff ℝ ∞ (fun q : Params × X₀ => q.1.2 l j) := by fun_prop
        exact Complex.ofRealCLM.contDiff.comp h
      exact ContDiffOn.sum (s := Finset.univ) (fun j _ => (entry j).contDiffOn.mul
        (nativeGraphSymbol_joint «D» c basis U z (fun _ => InnerProductSpace.toDual ℝ X₀ (e₀ j))
          center hit contDiffOn_const a i))

/-- Uniformity over centers includes all finite orders of the carrier,
connection and true transformed directions on the whole physical
segment. The matrix and frequency bodies are early compact material
images. Only the norm of the inverse coframe is used when evaluating
the already differentiated physical functions. -/
theorem exists_native_graph_segment_price (G : X₀ → Y₀) (regular : ContDiffOn ℝ ∞ G «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ G x))
    (K A : Set X₀) (ck : IsCompact K) (ca : IsCompact A) (ki : K⊆c.domain) (ai : A⊆«D».domain)
    (freq : Set (StrongDual ℝ X₀)) (cf : IsCompact freq) (mat : Set MatR) (cm : IsCompact mat)
    (J s : ℕ) (back : ℝ) :
    ∃ C₀ ≥ (0:ℝ),∀ z∈K,∀ ξ∈freq,∀ B∈mat,∀ W : X₀ ≃L[ℝ] X₀,‖W.symm.toContinuousLinearMap‖≤back →
      let T := (physicalStressArrays «D».stress G (nativeGraphRows «D» c basis z) ξ).inCoframe W B
      ∀ (m : ℝ) (z' Y : X₀) (d : ℝ) (b : Pos),(b:ℝ)≤1 →
      (∀ τ∈Icc (0:ℝ) 1,W.symm (z'+(τ*d*(Real.sqrt (2*m))⁻¹) • Y)∈A) →
      T.Segment J s m z' Y d b C₀ := by
  classical
  let U := (c.domain ×ˢ (univ : Set (StrongDual ℝ X₀))) ×ˢ (univ : Set MatR)
  let K₀ := (K ×ˢ freq) ×ˢ mat
  let I := Tag × κ × I₀
  let read (j : I) (q : Params × X₀) := nativeGraphRawMatrix «D» c basis G q.1 j.1 q.2 j.2.1 j.2.2
  have ku : K₀⊆U := fun _ h => ⟨⟨ki h.1.1,mem_univ _⟩,mem_univ _⟩
  let order := s+1+J
  obtain ⟨P,hP,purchased⟩ := exists_compact_observer_price U «D».domain
    ((c.isOpen_domain.prod isOpen_univ).prod isOpen_univ) «D».openDomain K₀ A ku ai ((ck.prod cf).prod cm) ca
    read (fun j => nativeGraphRawMatrix_joint «D» c basis G regular imm j.1 j.2.1 j.2.2) order
  let bound := max 1 back
  have one : 1≤bound := le_max_left _ _
  refine ⟨P*bound^order,mul_nonneg hP (pow_nonneg (zero_le_one.trans one) _),?_⟩
  intro z hz ξ hξ B hB W hBack T m z' Y d b small track
  let p : Params := ((z,ξ),B)
  have hp : p∈K₀ := ⟨⟨hz,hξ⟩,hB⟩
  have entry (slot : Tag) (a : κ) (i : I₀) (h β : ℕ) (limit : h≤order) (τ : ℝ) (hτ : τ∈Icc (0:ℝ) 1) :
      let y := z'+(τ*d*(Real.sqrt (2*m))⁻¹) • Y
      (b:ℝ)^β*‖iteratedFDeriv ℝ h (fun u => sourceCoordinates W (nativeGraphRawMatrix «D» c basis G p slot) u a i) y‖≤
        P*bound^order := by
    intro y
    have geom := track τ hτ
    have physical := purchased p hp (W.symm y) geom (slot,a,i) h limit
    exact graph_segment_entry_bound W (nativeGraphRawMatrix «D» c basis G p slot) a i y β hP hBack
      b.property.le small limit physical
  refine ⟨?_,?_,?_⟩
  · intro j hj a i τ hτ q hq
    exact entry (Sum.inl ()) a i (j+1+q) (j+q) (by dsimp only [order]; omega) τ hτ
  · intro j hj l a i τ hτ q hq
    exact entry (Sum.inr (Sum.inr l)) a i (j+q) (j+q) (by dsimp only [order]; omega) τ hτ
  · intro j hj a i τ hτ q hq
    exact entry (Sum.inr (Sum.inl ())) a i (j-1+q) (max 1 j+q) (by dsimp only [order]; omega) τ hτ

/-- All coefficients of the moving dual frame and the whole Riesz
projection are charged in observer jets. Both estimates hold for
every tangent tensor with a factor of its actual norm. -/
theorem exists_graph_coordinate_prices (U : Set X₀) (openU : IsOpen U) (inD : U⊆«D».domain)
    (reg : ∀ a : κ,ContDiffOn ℝ ∞ (fun p : X₀ × X₀ => kernelGraphDual «D» c basis a p.1 p.2) (U ×ˢ U))
    (K A : Set X₀) (ki : K⊆U) (ai : A⊆U) (ck : IsCompact K) (ca : IsCompact A) (J : ℕ) :
    ∃ P Q : ℝ,0≤P ∧ 0≤Q ∧ ∀ z∈K,∀ x∈A,∀ v : Pos,(v:ℝ)≤1 → ∀ t : S,
      (∀ a,ForcingJet J v U {x} (fun y => kernelGraphDual «D» c basis a z y t) (‖t‖*P)) ∧
        ForcingJet J v U {x} (fun y => graphRieszProjection «D» y t) (‖t‖*Q) :=
  graph_coordinate_jet_prices (κ:=κ) (S:=S) (V:=ℝ) (W:=S) openU ki ai ck ca J
    (kernelGraphDual «D» c basis) reg (graphRieszProjection «D») ((graphRieszProjection_smooth «D»).mono inD)

end Raw

section SinglePacket
variable {o : E n} (c : KernelAtlasChart «D».row («D».row o).ker o)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
local notation "Col" => I₀ → MvPolynomial I₀ ℂ

private theorem kernel_carrier_reorder (r : ℝ) (a b w : ℂ) (eq : b = a) :
    (r:ℂ)^2 * a * w = b * (((r^2:ℝ):ℂ) * w) := by
  rw [eq, Complex.ofReal_pow]
  ac_rfl

/-- In the original coordinates the ray is affine. Reading it at the
whitened center evaluates the very same physical observation. -/
theorem inverse_coframe_ray (W : X₀ ≃L[ℝ] X₀) (z x : X₀) (d : Pos) (τ : ℝ) :
    W.symm (W z+(τ*(d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) • (primaryNormalized 1 (W z) d (W x)))=
      z+τ • (x-z) := by
  have pos := primaryObserver_normalized 1 (W z) d zero_lt_one d.property (W x)
  change W z+((d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) • primaryNormalized 1 (W z) d (W x)=W x at pos
  have eq := eq_sub_of_add_eq' pos
  rw [show τ*(d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹=τ*((d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) by ring,←smul_smul,eq]
  simp only [map_add,map_smul,map_sub,W.symm_apply_apply]

/-- Consume a segment price already paid on the joint material body.
The output is the actual covariant stress of the pulled Gaussian. -/
theorem graph_whitened_stress_of_raw (G : X₀ → Y₀) (hG : ContDiffOn ℝ ∞ G «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ G x)) (U : Set X₀) (op : IsOpen U) (inD : U⊆«D».domain)
    (J s : ℕ) (C : ℝ) (price : PrimaryArrayPrice n J κ C)
    (H : Matrix I₀ I₀ ℂ) (hH : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (hz : z∈c.domain) (hx : x∈U) (v d b : Pos)
    (b1 : (b:ℝ)≤1) (db : (d:ℝ)≤b) (fast : (v:ℝ)≤(d:ℝ)^2)
    (ray : ∀ τ∈Icc (0:ℝ) 1,z+τ • (x-z)∈U) (vs : List Col) (len : vs.length=s+1)
    (C₀ F₀ : ℝ) (h₀ : 0≤C₀) (hF₀ : 0≤F₀) :
    let W := physicalCoframe H hH pos
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let rows := nativeGraphRows «D» c basis z
    let T := (physicalStressArrays «D».stress G rows ξ).inCoframe W (nativeRoot H)
    let Y := primaryNormalized 1 (W z) d (W x)
    CoefficientsVanish (T.operators 1 H' (W z)) vs → T.Segment J s 1 (W z) Y d b C₀ →
    PrimaryColumnJets J 1 H' Y b vs F₀ → ∀ a,
      PhysicalStressRowJets «D».stress G (pulledPrimary H hH pos ξ z d vs) (fun y => rows y a) J v U x
        ((max 1 ‖W.toContinuousLinearMap‖)^J*physicalPrimaryStressPrice J s 1 H' ξ' (W z) (W x) d v b C C₀ F₀) := by
  intro W H' ξ' rows T Y cancel segment amp a
  let O := W.symm ⁻¹' U
  have openO : IsOpen O := op.preimage W.symm.continuous
  have regRows (i) : ContDiffOn ℝ ∞ (fun y => rows y i) U :=
    ((nativeKernelProjector_smooth «D»).clm_apply (g:=fun _ => c.inclusion z (basis i)) contDiffOn_const).mono inD
  have reg : T.Regular O := PrimaryStressArrays.inCoframe_regular _ W (nativeRoot H) U
    (physicalStressArrays_regular «D».stress G rows ξ U op (hG.mono inD) (fun y hy => imm y (inD hy)) regRows)
  have inside (τ : ℝ) (ht : τ∈Icc (0:ℝ) 1) : W z+(τ*(d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) • Y∈O := by
    change W.symm _∈U
    rw [inverse_coframe_ray W z x d τ]
    exact ray τ ht
  have native := price s 1 H' ξ' (W z) (W x) v d b zero_lt_one (whitenedHessian_symm H hH)
    (db.trans b1) db fast O openO T reg C₀ F₀ h₀ hF₀ vs len cancel inside segment amp a
  have pull := coframe_forcing_jet W J v O x _ _ native
  have window : W ⁻¹' O=U := by ext y; simp [O]
  rw [window] at pull
  apply physicalStressRowJets_of_complex _ _ _ _ _ _ _ _ op hx _
  apply ForcingJet.congr op (singleton_subset_iff.mpr hx) pull
  intro y _
  have actual := finite_whitened_original_trace «D».stress G rows H hH pos ξ z y d d.property vs a
  change _=((d:ℝ):ℂ)^2*primaryCarrier H ξ z d y*
    waveValue ((d:ℝ):ℂ) (fun f => observedStress 1 d H' (W z) (primaryNormalized 1 (W z) d (W y))
      T.carrier T.connection T.direction f a) vs at actual
  refine actual.trans ?_
  let wave := waveValue ((d:ℝ):ℂ) (fun f => observedStress 1 d H' (W z) (primaryNormalized 1 (W z) d (W y))
    T.carrier T.connection T.direction f a) vs
  change ((d:ℝ):ℂ)^2 * primaryCarrier H ξ z d y * wave =
    primaryCarrier H' ξ' (W z) d (W y) * ((((d:ℝ)^2:ℝ):ℂ) * wave)
  have ph : primaryCarrier H' ξ' (W z) d (W y) = primaryCarrier H ξ z d y :=
    primaryCarrier_whitened H hH pos ξ z y d
  exact kernel_carrier_reorder d _ _ wave ph

/-- True Re/Im metric variation from the fixed dual frame, including
the actual projected test q=t−R(Bt). This version keeps the prescribed
P across all later centers. -/
theorem graph_uncut_metric_read (U : Set X₀) (op : IsOpen U) (inD : U⊆«D».domain)
    (z x : X₀) (hx : x∈U) (J : ℕ) (v : Pos) (α : ℝ) (nz : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ y∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) y))
    (expand : ∀ y∈U,∀ t : S,graphRieszProjection «D» y t=∑ a,kernelGraphDual «D» c basis a z y t • nativeGraphRows «D» c basis z y a)
    (P : ℝ) (dual : ∀ t : S,∀ a,ForcingJet J v U {x} (fun y => kernelGraphDual «D» c basis a z y t) (‖t‖*P))
    (q : X₀ → I₀ → ℂ) (sq : ∀ i,ContDiff ℝ ∞ (fun y => q y i)) (cost : ℝ) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    (∀ a,PhysicalStressRowJets «D».stress G q (fun y => nativeGraphRows «D» c basis z y a) J v U x cost) →
    ∀ u w : X₀,let t := «D».stress.symm (symmetricSquareProduct X₀ u w)
      let fee := |2*σ| * (∑ _a : κ,(2:ℝ)^J*(‖t‖*P)*cost)
      ∀ im : Bool,ForcingJet J v U {x} (primaryMetricVariation G
        (reconstructedPosition «D».stress σ G (covectorChannel im q) «D».frame str) u w) fee := by
  intro G str stress u w t fee im
  have normal (y : X₀) (hy : y∈«D».domain) (a : E k) := «D».normal y hy a
  have re := (original_primary_metric_projection «D».stress σ α nz G (primaryRealPart q) «D».frame str «D».openDomain phys
    imm (primaryRealPart_smooth q sq).contDiffOn «D».frameSmooth contDiffOn_const normal).2
  have iam := (original_primary_metric_projection «D».stress σ α nz G (primaryImagPart q) «D».frame str «D».openDomain phys
    imm (primaryImagPart_smooth q sq).contDiffOn «D».frameSmooth contDiffOn_const normal).2
  have reading := metricVariation_of_stress_coordinates «D».stress σ G «D».frame str q (nativeGraphRows «D» c basis z)
    (fun a y => kernelGraphDual «D» c basis a z y t) u w x J v U op hx (fun _ => cost)
    (fun _ => ‖t‖*P) (dual t) stress
    (by
      intro y hy
      have eq := normalChart_physical_shape «D» y (inD hy) (phys.regular y (inD hy))
      simpa only [graphRieszProjection,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply,eq] using expand y hy t)
    (by
      intro y hy
      simpa only [primaryMetricVariation,complexCovectorStress_re,complexCovectorStress_im] using
        And.intro (re y (inD hy) u w).2.deriv (iam y (inD hy) u w).2.deriv)
  cases im
  · exact reading.1
  · exact reading.2

end SinglePacket

section Spectral
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem uniform_kernel_compact_norm {A B : Type*} [TopologicalSpace A]
    [NormedAddCommGroup B] {K : Set A} (compact : IsCompact K) (f : A → B)
    (cont : ContinuousOn f K) : ∃ C : ℝ, ∀ p ∈ K, ‖f p‖ ≤ C :=
  compact.exists_bound_of_continuousOn cont

private theorem uniform_kernel_compact_bound {A V : Type*} [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set A} (compact : IsCompact K)
    (f : A → V →L[ℝ] V →L[ℝ] ℂ) (cont : ContinuousOn f K) :
    ∃ B : ℝ, ∀ p ∈ K, ‖f p‖ ≤ B := by
  letI : NormedAddCommGroup (V →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (V →L[ℝ] ℂ) := inferInstance
  let outer : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  exact @uniform_kernel_compact_norm A (V →L[ℝ] V →L[ℝ] ℂ) _ outer K compact f cont

private theorem uniform_kernel_coframe_norms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : V ≃L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℂ) (u : StrongDual ℝ V)
    {T g B b : ℝ} (t1 : 1 ≤ T) (hg : 0 < g) (bound : b ≤ B)
    (price : 1+‖u‖+2*‖A‖ ≤ T)
    (sq : ∀ y, ‖W y‖^2 = 2*((A y y).im/2))
    (lower : ∀ y, g*‖y‖^2 ≤ (A y y).im/2) :
    let back := (Real.sqrt (2*g))⁻¹
    ‖W.symm.toContinuousLinearMap‖ ≤ back ∧ ‖W.toContinuousLinearMap‖ ≤ Real.sqrt T ∧
    1+‖u.comp W.symm.toContinuousLinearMap‖+2*b ≤ 1+T*back+2*|B| := by
  intro back
  have g2 := mul_pos (by norm_num : (0:ℝ)<2) hg
  have scale := Real.sqrt_pos.mpr g2
  have t0 := zero_le_one.trans t1
  have inv : ‖W.symm.toContinuousLinearMap‖ ≤ back := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr scale).le
    intro y
    have eq := sq (W.symm y)
    rw [W.apply_symm_apply] at eq
    have power : (Real.sqrt (2*g)*‖W.symm y‖)^2 ≤ ‖y‖^2 := by
      rw [mul_pow,Real.sq_sqrt g2.le,mul_assoc 2 g]
      exact (mul_le_mul_of_nonneg_left (lower _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq eq.symm
    change ‖W.symm y‖ ≤ (Real.sqrt (2*g))⁻¹ * ‖y‖
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ scale).mpr ((mul_comm _ _).le.trans (le_of_sq_le_sq power (norm_nonneg _)))
  have cap : ‖A‖ ≤ T := by linarith only [price,norm_nonneg u,norm_nonneg A]
  have forward : ‖W.toContinuousLinearMap‖ ≤ Real.sqrt T := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro y
    change ‖W y‖ ≤ Real.sqrt T*‖y‖
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg y))
    rw [sq y,show 2*((A y y).im/2) = (A y y).im by ring,
      mul_pow,Real.sq_sqrt t0,pow_two,←mul_assoc]
    calc
      _ ≤ ‖A y y‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      _ ≤ ‖A y‖*‖y‖ := (A y).le_opNorm y
      _ ≤ T*‖y‖*‖y‖ := mul_le_mul_of_nonneg_right
        ((A.le_opNorm y).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg y))) (norm_nonneg y)
  have nu : ‖u‖ ≤ T := by linarith only [price,norm_nonneg A]
  have comp := (u.opNorm_comp_le W.symm.toContinuousLinearMap).trans
    (mul_le_mul nu inv (norm_nonneg _) t0)
  exact ⟨inv,forward,add_le_add (add_le_add le_rfl comp)
    (mul_le_mul_of_nonneg_left (bound.trans (le_abs_self B)) (by norm_num))⟩

/-- Only the operator norms of the actual forward and inverse coframes
enter this estimate. Both are priced from the original Hessian norm
and its physical damping floor; the whitened entries are the entries
of the actual inverse-root congruence. -/
theorem native_compact_coframe_prices (Ω K : Set Z) (inK : K⊆Ω) (ck : IsCompact K)
    (H : Z → Matrix I₀ I₀ ℂ) (ξ : Z → StrongDual ℝ X₀)
    (sh : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (sξ : ContinuousOn ξ Ω)
    (sym : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) :
    IsCompact (ξ '' K) ∧ IsCompact ((fun p i j => nativeRoot (H p) i j) '' K : Set (I₀ → I₀ → ℝ)) ∧
      ∃ V : ℝ,1≤V ∧ ∃ back fore g : ℝ,0<g ∧ ∀ p (hp : p∈K),
      let W := physicalCoframe (H p) (sym p (inK hp)) (pos p (inK hp))
      ‖W.symm.toContinuousLinearMap‖≤back ∧ ‖W.toContinuousLinearMap‖≤fore ∧
      1+‖(ξ p).comp W.symm.toContinuousLinearMap‖+2*‖primaryHessian (whitenedHessian (H p))‖≤V ∧
      ∀ y : X₀,g*‖y‖^2≤primaryDamping (H p) y := by
  have roots := (nativeRoot_material_entries H Ω sh sym pos).1
  have rootMap : ContDiffOn ℝ ∞ (fun p (i j : I₀) => nativeRoot (H p) i j) Ω :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (roots i)
  refine ⟨ck.image_of_continuousOn (sξ.mono inK),ck.image_of_continuousOn (rootMap.continuousOn.mono inK),?_⟩
  obtain ⟨T,hT,g,hg,whole⟩ := exists_primary_carrier_material_prices K ck H ξ (fun i j => (sh i j).continuousOn.mono inK)
    (sξ.mono inK) (fun p hp => sym p (inK hp)) (fun p hp => pos p (inK hp))
  have H' := whitenedHessian_material_entries H Ω sh sym pos
  have smoothH' := primaryHessian_continuousOn K (fun p => whitenedHessian (H p))
    (fun i j => (H' i j).continuousOn.mono inK)
  obtain ⟨B,hB⟩ := uniform_kernel_compact_bound (V := X₀) ck
    (fun p => primaryHessian (whitenedHessian (H p))) smoothH'
  let back := (Real.sqrt (2*g))⁻¹
  have Vone : 1 ≤ 1+T*back+2*|B| := by
    have T0 := zero_le_one.trans hT
    have back0 : 0 ≤ back := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact (le_add_of_nonneg_right (mul_nonneg T0 back0)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _)))
  refine ⟨_,Vone,back,Real.sqrt T,g,hg,?_⟩
  intro p hp W
  obtain ⟨budget,lower⟩ := whole p hp
  have norms := uniform_kernel_coframe_norms (V := X₀) W (primaryHessian (H p)) (ξ p)
    hT hg (hB p hp) budget (physicalCoframe_damping (H p) (sym p (inK hp)) (pos p (inK hp))) lower
  exact ⟨norms.1,norms.2.1,norms.2.2,lower⟩

end Spectral

private theorem graphJetOnWindow {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {J : ℕ} {v : Pos} {x : E n} {U : Set (E n)} {f : E n → T} {B : ℝ}
    (jet : ForcingJet J v univ {x} f B) : ForcingJet J v U {x} f B :=
  ⟨jet.smooth.mono (subset_univ _),jet.budget.1.mono (subset_univ _),jet.budget.2⟩

private theorem graphBasisJetPrice {κ : Type*} [Fintype κ] {J : ℕ} {v : Pos} {x : E n}
    {U : Set (E n)} {f : E n → ℝ} {a price : ℝ}
    (jet : ForcingJet J v U {x} f (a * (∑ _i : κ, price))) :
    ForcingJet J v U {x} f (a * (Fintype.card κ : ℝ) * price) := by
  rw [mul_assoc a]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using jet

private theorem graphProjectionJet {J : ℕ} {v : Pos} {x : E n} {U : Set (E n)}
    (op : IsOpen U) (inside : U ⊆ «D».domain) (hx : x ∈ U)
    (regular : ∀ y∈«D».domain, ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) y)
    (t : S) {B : ℝ} (jet : ForcingJet J v U {x} (fun y => graphRieszProjection «D» y t) B) :
    let row := physicalMaterialShapeRow «D».stress σ (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k))
    let right := fun y => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row y)
    ForcingJet J v U {x} (fun y => t - right y (row y t)) B := by
  intro row right
  apply ForcingJet.congr op (singleton_subset_iff.mpr hx) jet
  intro y hy
  have shape : «D».row y = row y :=
    normalChart_physical_shape «D» y (inside hy) (regular y (inside hy))
  change t - right y (row y t) =
    t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t)
  rw [shape]
  <;> rfl

section Metric
variable {o : E n} (c : KernelAtlasChart «D».row («D».row o).ker o) (inC : c.domain⊆«D».domain)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Col" => I₀ → MvPolynomial I₀ ℂ

include inC in
/-- Select one common graph and make every numerical purchase on its
compact center/observer bodies and the original material body. The
three coordinate costs are generated before a center or width appears
in a finite wave. Its price retains the two distinct width gains. -/
theorem exists_uniform_graph_metric_price (α : ℝ) (nz : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (Ω K : Set Z) (ki : K⊆Ω) (ck : IsCompact K)
    (H : Z → Matrix I₀ I₀ ℂ) (ξ : Z → StrongDual ℝ X₀)
    (sh : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (sξ : ContinuousOn ξ Ω)
    (sym : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X₀ → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    ∃ radius > (0:ℝ),let U := ball o radius
      U⊆c.domain ∧ ∀ Z₀ K₀ : Set X₀,Z₀⊆U → K₀⊆U → IsCompact Z₀ → IsCompact K₀ →
      ∀ (J s L : ℕ) (A : ℝ),0≤A → ∃ rate > (0:ℝ),∃ fee > (0:ℝ),
      ∀ p (hp : p∈K),∀ z∈Z₀,∀ x∈K₀,∀ v d b : Pos,(b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
      ∀ ρ∈Icc (0:ℝ) 1,∀ vs : List Col,
      let W := physicalCoframe (H p) (sym p (ki hp)) (pos p (ki hp))
      let H' := whitenedHessian (H p)
      let rows := nativeGraphRows «D» c basis z
      let T := (physicalStressArrays «D».stress G rows (ξ p)).inCoframe W (nativeRoot (H p))
      let Y := primaryNormalized 1 (W z) d (W x)
      (ρ • primaryOffset z d x∈tsupport χ → (∀ τ∈Icc (0:ℝ) 1,z+τ • (x-z)∈K₀) ∧
        vs.length=s+1 ∧ CoefficientsVanish (T.operators 1 H' (W z)) vs ∧
        PrimaryColumnJets J 1 H' Y b vs (A*(1+‖Y‖)^(3*s+1))) →
      ∀ im : Bool,∀ u w : X₀,
      let q := physicalCutChannel χ (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d ρ vs im
      ForcingJet J v U {x} (primaryMetricVariation G (reconstructedPosition «D».stress σ G q «D».frame str) u w)
        ((fee*‖«D».stress.symm (symmetricSquareProduct X₀ u w)‖*((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1))))*
          Real.exp (-rate*‖siteOffset d x z‖^2)) := by
  classical
  intro G str
  obtain ⟨radius,hr,uc,_,joint,expands⟩ := exists_kernelGraph_transfer_window «D» c basis inC
  let U := ball o radius
  have uD : U⊆«D».domain := uc.trans inC
  obtain ⟨cf,cm,V,hV,back,fore,g,hg,material⟩ := native_compact_coframe_prices Ω K ki ck H ξ sh sξ sym pos
  have hG : ContDiffOn ℝ ∞ G «D».domain := fun x hx => (phys.regular x hx).contDiffWithinAt
  have localPhys : PhysicalShapeRowSource σ α G «D».frame str U :=
    ⟨phys.positive,fun x hx => phys.regular x (uD hx),fun x hx => phys.floor x (uD hx)⟩
  have normal (x : X₀) (hx : x∈U) (v : E k) := «D».normal x (uD hx) v
  refine ⟨radius,hr,uc,?_⟩
  intro Z₀ K₀ zi ki₀ cz ck₀ J s L A hA
  obtain ⟨P,Q,hP,hQ,coordinate⟩ := exists_graph_coordinate_prices «D» c basis U isOpen_ball uD joint
    Z₀ K₀ zi ki₀ cz ck₀ J
  obtain ⟨C₀,h₀,segment⟩ := exists_native_graph_segment_price «D» c basis G hG imm Z₀ K₀ cz ck₀
    (zi.trans uc) (ki₀.trans uD) (ξ '' K) cf
    ((fun p (i j : I₀) => nativeRoot (H p) i j) '' K) cm J s back
  obtain ⟨C,hC,array⟩ := exists_primary_array_price n J κ
  obtain ⟨c0,hc,B,hB,cut,hcut,tail⟩ := exists_whitened_cut_stress K ck H ξ
    (fun i j => (sh i j).continuousOn.mono ki) (sξ.mono ki) (fun p hp => sym p (ki hp))
    (fun p hp => pos p (ki hp)) «D».stress χ cχ sχ oneχ J L (3*s+1)
  obtain ⟨fee,hFee,upper⟩ := exists_uniform_cutSiteMetricFee_gaussian J s L «D».stress σ g C B c0 cut C₀ P Q A V fore
    hg hC.le hB.le hc hcut h₀ hP hQ hA hV (Fintype.card κ)
  let rate := min (g/2) c0
  refine ⟨rate,lt_min (half_pos hg) hc,fee,hFee,?_⟩
  intro p hp z hz x hx v d b b1 db fast ρ hρ vs W H' rows T Y paper im u w q
  let t := «D».stress.symm (symmetricSquareProduct X₀ u w)
  let f := pulledPrimary (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d vs
  let θ := observationCut χ z d ρ
  have hd := d.property
  have hb := b.property
  have hr₀ := hρ.1
  by_cases live : ρ • primaryOffset z d x∈tsupport χ
  · obtain ⟨ray,len,cancel,amp⟩ := paper live
    obtain ⟨backPaid,forePaid,symbolPaid,damp⟩ := material p hp
    have tested := segment z hz (ξ p) ⟨p,hp,rfl⟩ (nativeRoot (H p)) ⟨p,hp,rfl⟩ W backPaid
      1 (W z) Y d b b1 (fun τ hτ =>
        Eq.mpr (congrArg (fun y => y ∈ K₀) (inverse_coframe_ray W z x d τ)) (ray τ hτ))
    let F₀ := A*(1+‖Y‖)^(3*s+1)
    have hF₀ : 0≤F₀ := by dsimp only [F₀]; positivity
    have physical := graph_whitened_stress_of_raw «D» c basis G hG imm U isOpen_ball uD J s C array
      (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z x (uc (zi hz)) (ki₀ hx) v d b b1 db fast
      (fun τ hτ => ki₀ (ray τ hτ)) vs len C₀ F₀ h₀ hF₀ cancel tested amp
    have v1 := fast.trans (pow_le_one₀ d.property.le (db.trans b1))
    have source (s₀ : S) := coordinate z hz x hx v v1 s₀
    have coords := graph_uncut_metric_read «D» c basis U isOpen_ball uD z x (ki₀ hx) J v α nz phys imm
      (expands z (zi hz)) P (fun t => (source t).1) f
      (pulledPrimary_smooth (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d vs) _ physical u w im
    obtain ⟨cutJet,annular⟩ := tail p hp z x v d b (db.trans b1) db fast ρ hρ vs A hA
      (fun f hf j => (amp f hf j).1)
    have geom := graphProjectionJet «D» isOpen_ball uD (ki₀ hx) phys.regular t (source t).2
    have uncut := graphBasisJetPrice (κ := κ) coords
    have cutMetric := cut_primary_metric_jet «D».stress σ α nz G «D».frame str θ (covectorChannel im f) U isOpen_ball
      localPhys (fun y hy => imm y (uD hy)) (covectorChannel_smooth im f
        (pulledPrimary_smooth (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d vs)).contDiffOn
      («D».frameSmooth.mono uD) contDiffOn_const normal u w x (ki₀ hx) v J _ _ _ _
      (graphJetOnWindow cutJet) uncut (graphJetOnWindow (annular im)) geom
    have exactFee : ForcingJet J v U {x} (primaryMetricVariation G (reconstructedPosition «D».stress σ G q «D».frame str) u w)
        (cutSiteMetricFee J s L (3*s+1) (s+1) «D».stress σ W H' ((ξ p).comp W.symm.toContinuousLinearMap)
          z x v d b ρ C B c0 cut C₀ P Q A im u w (Fintype.card κ)) := by
      rw [len] at cutMetric
      exact cutMetric
    exact exactFee.increase (upper (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) damp symbolPaid forePaid
      z x v d b (db.trans b1) fast ρ hρ im u w)
  · have raw := inactive_cut_metric_jet «D».stress σ α nz G «D».frame str U isOpen_ball localPhys
      (fun y hy => imm y (uD hy)) («D».frameSmooth.mono uD) contDiffOn_const normal χ sχ (H p)
      (sym p (ki hp)) (pos p (ki hp)) (ξ p) z x (ki₀ hx) v d ρ vs im u w J live
    exact raw.increase (by positivity)

end Metric

section Lattice
open PhysicalSiteSampling
private theorem graphLatticeJetPrice {Θ V : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {sites : Finset (Fin n → ℤ)} {N J : ℕ} (R : PhysicalSiteSampling Θ V sites N)
    (r d : Pos) (θ : E n → ℝ) (t : E n → ℝ≥0) (x : E n)
    (rate cap fee tensor gain mass : ℝ) (hCap : 0 ≤ cap) (hFee : 0 ≤ fee)
    (hTensor : 0 ≤ tensor) (hGain : 0 ≤ gain)
    (cut : ∀ i, R.centerPrice r θ t i ≤ cap)
    (grid : ((r:ℝ)/(d:ℝ))^n *
      (∑ i ∈ sites, Real.exp (-rate*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2)) ≤ mass)
    {v : Pos} {U : Set (E n)} {f : E n → ℝ}
    (jet : ForcingJet J v U {x} f
      (∑ i : ↥sites, ∑ a, |R.amplitude r d θ t i a| *
        (fee*tensor*gain*Real.exp (-rate*‖siteOffset d x (center r i)‖^2)))) :
    ForcingJet J v U {x} f
      (cap*Real.sqrt N*(fee*mass)*tensor*gain*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  have total := R.gaussian_sum_price r d θ t x rate cap (fee*tensor*gain) mass hCap
    (mul_nonneg (mul_nonneg hFee hTensor) hGain) cut grid
    (fun i _ => fee*tensor*gain*Real.exp (-rate*‖siteOffset d x (center r i)‖^2))
    (fun _ _ => le_rfl)
  exact jet.increase (total.trans_eq (by ring))

private theorem graphBallRay {o z x : E n} {r : ℝ} (hz : z ∈ closedBall o r)
    (hx : x ∈ closedBall o r) (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
    z + τ • (x - z) ∈ closedBall o r :=
  (convex_closedBall o r).add_smul_sub_mem hz hx hτ

variable {o : E n} (c : KernelAtlasChart «D».row («D».row o).ker o) (inC : c.domain⊆«D».domain)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
variable {Z Θ V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Col" => I₀ → MvPolynomial I₀ ℂ
local notation "Ix" => Fin n → ℤ

include inC in
/-- All basis, derivative, coframe, cutoff and spatial-summation prices
are fixed before selecting the physical lattice and its corrected angular
nodes. The remaining coefficient equations use the original material
rows at the transported basis of each actual center. -/
theorem exists_uniform_graph_lattice_metric (α : ℝ) (nz : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (Ω K : Set Z) (ki : K⊆Ω) (ck : IsCompact K)
    (H : Z → Matrix I₀ I₀ ℂ) (ξ : Z → StrongDual ℝ X₀)
    (sh : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (sξ : ContinuousOn ξ Ω)
    (sym : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X₀ → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    ∃ radius > (0:ℝ),let U := ball o radius
      ∃ uc : U⊆c.domain,∀ Z₀ K₀ : Set X₀,∀ zi : Z₀⊆U,K₀⊆U → IsCompact Z₀ → IsCompact K₀ →
      ∀ (J s L : ℕ) (A : ℝ),0≤A → ∃ C > (0:ℝ),
      ∀ (r d v b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ sites : Finset Ix,∀ hit : ∀ i∈sites,physicalLatticeSite (r:ℝ) i∈Z₀,
      ∀ (N : ℕ) (R : PhysicalSiteSampling Θ V sites N) (key : ↥sites → Θ → Z),
      let z := fun l : Slot sites N => center r l.1
      let p := fun l : Slot sites N => key l.1 ((R.rule l.1).node l.2)
      ∀ hp : ∀ l,p l∈K,∀ (θ : X₀ → ℝ) (t : X₀ → ℝ≥0) (cap : ℝ),0≤cap →
      (∀ i,R.centerPrice r θ t i≤cap) → ∀ x∈K₀,∀ ρ∈Icc (0:ℝ) 1,∀ vs : Slot sites N → List Col,
      (∀ l,let W := physicalCoframe (H (p l)) (sym _ (ki (hp l))) (pos _ (ki (hp l)))
        let H' := whitenedHessian (H (p l))
        let rows := materialKernelRows «D» (z l) (nativeGraphFrame «D» c basis (z l) (uc (zi (hit l.1.val l.1.property))))
        let T := (physicalStressArrays «D».stress G rows (ξ (p l))).inCoframe W (nativeRoot (H (p l)))
        let Y := primaryNormalized 1 (W (z l)) d (W x)
        ρ • primaryOffset (z l) d x∈tsupport χ → (∀ τ∈Icc (0:ℝ) 1,z l+τ • (x-z l)∈K₀) ∧
          (vs l).length=s+1 ∧ CoefficientsVanish (T.operators 1 H' (W (z l))) (vs l) ∧
          PrimaryColumnJets J 1 H' Y b (vs l) (A*(1+‖Y‖)^(3*s+1))) →
      ∀ im : Bool,∀ u w : X₀,
      let q := fun l => physicalCutChannel χ (H (p l)) (sym _ (ki (hp l))) (pos _ (ki (hp l))) (ξ (p l)) (z l) d ρ (vs l) im
      let field := R.field r d θ t (fun i a => q (i,a))
      let V₀ := reconstructedPosition «D».stress σ G field «D».frame str
      ForcingJet J v U {x} (primaryMetricVariation G V₀ u w)
        (cap*Real.sqrt N*C*‖«D».stress.symm (symmetricSquareProduct X₀ u w)‖*
          ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  classical
  intro G str
  obtain ⟨radius,hr,uc,prepaid⟩ := exists_uniform_graph_metric_price «D» c inC basis α nz phys imm
    Ω K ki ck H ξ sh sξ sym pos χ cχ sχ oneχ
  let U := ball o radius
  have uD : U⊆«D».domain := uc.trans inC
  have localPhys : PhysicalShapeRowSource σ α G «D».frame str U :=
    ⟨phys.positive,fun x hx => phys.regular x (uD hx),fun x hx => phys.floor x (uD hx)⟩
  have normal (x : X₀) (hx : x∈U) (v : E k) := «D».normal x (uD hx) v
  refine ⟨radius,hr,uc,?_⟩
  intro Z₀ K₀ zi ai cz ca J s L A hA
  obtain ⟨rate,hRate,fee,hE,one⟩ := prepaid Z₀ K₀ zi ai cz ca J s L A hA
  obtain ⟨M₀,hM,mass⟩ := exists_compact_physical_gaussian_mass Z₀ cz rate hRate
  refine ⟨fee*M₀,mul_pos hE hM,?_⟩
  intro r d v b rd db b1 fast sites hit N R key z p hp θ t cap hCap cut x hx ρ hρ vs packets im u w q field V₀
  let tensor := «D».stress.symm (symmetricSquareProduct X₀ u w)
  let gain := (d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1))
  have hd := d.property
  have hb := b.property
  have hρ₀ := hρ.1
  have hGain : 0≤gain := by dsimp only [gain]; positivity
  let bound := fee*‖tensor‖*gain
  let price := fun l : Slot sites N => bound*Real.exp (-rate*‖siteOffset d x (z l)‖^2)
  have sf (l : Slot sites N) : ContDiff ℝ ∞ (q l) :=
    physicalCutChannel_smooth χ sχ (H (p l)) (sym _ (ki (hp l))) (pos _ (ki (hp l)))
      (ξ (p l)) (z l) d ρ (vs l) im
  have leaf (l : Slot sites N) : ForcingJet J v U {x}
      (primaryMetricVariation G (reconstructedPosition «D».stress σ G (q l) «D».frame str) u w) (price l) := by
    have hz := hit l.1.val l.1.property
    refine one (p l) (hp l) (z l) hz x hx v d b b1 db fast ρ hρ (vs l) ?_ im u w
    rw [nativeGraphRows_same «D» c basis (z l) (uc (zi hz))]
    exact packets l
  have actual := R.same_patch_metric_jet «D».stress σ α nz G «D».frame str U isOpen_ball localPhys
    (fun y hy => imm y (uD hy)) («D».frameSmooth.mono uD) contDiffOn_const normal r d v θ t q
    (fun l => (sf l).contDiffOn) u w x (ai hx) J (fun _ => U) price leaf
  exact graphLatticeJetPrice R r d θ t x rate cap fee ‖tensor‖ gain M₀
    hCap hE.le (norm_nonneg _) hGain cut (mass r d rd (db.trans b1) x sites hit) actual

include inC in
/-- On the half-radius closed ball the whole physical Taylor segment
stays in the already priced body. Even the ray condition is removed
from the local solver input. Both the radius and the material prices
precede the actual finite selected sites. -/
theorem exists_uniform_ball_lattice_metric (α : ℝ) (nz : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (Ω K : Set Z) (ki : K⊆Ω) (ck : IsCompact K)
    (H : Z → Matrix I₀ I₀ ℂ) (ξ : Z → StrongDual ℝ X₀)
    (sh : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (sξ : ContinuousOn ξ Ω)
    (sym : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X₀ → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    ∃ radius > (0:ℝ),let U := ball o radius
      let K₀ := closedBall o (radius/2)
      ∃ centerWindow : K₀⊆c.domain,
      ∀ (J s L : ℕ) (A : ℝ),0≤A → ∃ C > (0:ℝ),
      ∀ (r d v b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ sites : Finset Ix,∀ hit : ∀ i∈sites,physicalLatticeSite (r:ℝ) i∈K₀,
      ∀ (N : ℕ) (R : PhysicalSiteSampling Θ V sites N) (key : ↥sites → Θ → Z),
      let z := fun l : Slot sites N => center r l.1
      let p := fun l : Slot sites N => key l.1 ((R.rule l.1).node l.2)
      ∀ hp : ∀ l,p l∈K,∀ (θ : X₀ → ℝ) (t : X₀ → ℝ≥0) (cap : ℝ),0≤cap →
      (∀ i,R.centerPrice r θ t i≤cap) → ∀ x∈K₀,∀ ρ∈Icc (0:ℝ) 1,∀ vs : Slot sites N → List Col,
      (∀ l,let W := physicalCoframe (H (p l)) (sym _ (ki (hp l))) (pos _ (ki (hp l)))
        let H' := whitenedHessian (H (p l))
        let rows := materialKernelRows «D» (z l) (nativeGraphFrame «D» c basis (z l) (centerWindow (hit l.1.val l.1.property)))
        let T := (physicalStressArrays «D».stress G rows (ξ (p l))).inCoframe W (nativeRoot (H (p l)))
        let Y := primaryNormalized 1 (W (z l)) d (W x)
        ρ • primaryOffset (z l) d x∈tsupport χ →
          (vs l).length=s+1 ∧ CoefficientsVanish (T.operators 1 H' (W (z l))) (vs l) ∧
          PrimaryColumnJets J 1 H' Y b (vs l) (A*(1+‖Y‖)^(3*s+1))) →
      ∀ im : Bool,∀ u w : X₀,
      let q := fun l => physicalCutChannel χ (H (p l)) (sym _ (ki (hp l))) (pos _ (ki (hp l))) (ξ (p l)) (z l) d ρ (vs l) im
      let field := R.field r d θ t (fun i a => q (i,a))
      let V₀ := reconstructedPosition «D».stress σ G field «D».frame str
      ForcingJet J v U {x} (primaryMetricVariation G V₀ u w)
        (cap*Real.sqrt N*C*‖«D».stress.symm (symmetricSquareProduct X₀ u w)‖*
          ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  intro G str
  obtain ⟨r₀,hr,uc,body⟩ := exists_uniform_graph_lattice_metric (Θ:=Θ) (V:=V) «D» c inC basis α nz phys imm Ω K ki ck
    H ξ sh sξ sym pos χ cχ sχ oneχ
  let B := closedBall o (r₀/2)
  have small : B⊆ball o r₀ := closedBall_subset_ball (half_lt_self hr)
  have compact : IsCompact B := isCompact_closedBall _ _
  refine ⟨r₀,hr,small.trans uc,?_⟩
  intro J s L A hA
  obtain ⟨C,hC,all⟩ := body B B small small compact compact J s L A hA
  refine ⟨C,hC,?_⟩
  intro r d v b rd db b1 fast sites hit N R key z p hp θ t cap hc centers x hx ρ hρ vs components im u w
  refine all r d v b rd db b1 fast sites hit N R key hp θ t cap hc centers x hx ρ hρ vs ?_ im u w
  intro l W H' rows T Y live
  exact ⟨graphBallRay (z := z l) (hit l.1.val l.1.property) hx,components l live⟩

end Lattice
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
