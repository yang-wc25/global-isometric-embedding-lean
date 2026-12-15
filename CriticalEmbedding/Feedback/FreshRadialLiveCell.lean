import CriticalEmbedding.Feedback.FreshRadialNativeBook

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing Endpoint.PrimaryGaussianTransport CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

section LiveCell
variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  (N : NormalMeanChart Fibre h F e σ) {o : CriticalEmbedding.E n}
  (c : KernelAtlasChart N.row (N.row o).ker o) (a : CriticalEmbedding.E n → A)
  (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)}
  {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))

local notation "Axes" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "Laws" => NativeMarkSource r cell.d
local notation "Param" => (JRaw × Laws)
local notation "Addr" => (Model × Laws)

def freshRadialRaw (z : Model) : JRaw := (a z,N.row z,fderiv ℝ N.row z)

def freshRadialPut (p : Addr) : Param :=
  freshRadialPlace cell (freshRadialRaw N a p.1) p.2

theorem freshRadialRaw_smooth (U : Set Model) (sub : U ⊆ N.domain) (ac : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (freshRadialRaw N a) U :=
  ac.prodMk ((N.rowSmooth.mono sub).prodMk
    ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m := ∞) (by simp)).mono sub))

variable {L₀ : Set (NativeMarkSource r cell.d)} {μ : Measure (NativeMarkSource r cell.d)}
    (oe : IsOpen cell.guard) (rg : cell.smoothOnGuard) (eq : N.stress=tensor)
    (em : N.metric=(fun _ => metric)) (U : Set (CriticalEmbedding.E n))
    (op : IsOpen U) (sub : U ⊆ N.domain) (ac : ContDiffOn ℝ ∞ a U)
    (work : ∀ z∈U,cell.works tensor metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis src μ L₀
      (freshRadialRaw N a z))

/-- Keep a single angular origin: the input is the increment, and
the mark is measured at the actual section plus that increment. -/
def freshRadial_live_cell : OrdinaryRecursionMaterial N c Addr := by
  let B := (Prod.fst : Addr → Model) ⁻¹' (U ∩ c.domain)
  let inc := freshRadialPut N a cell
  let G := B ∩ inc ⁻¹' cell.guard
  have ob : IsOpen B := (op.inter c.isOpen_domain).preimage continuous_fst
  have input := freshRadialRaw_smooth N a U sub ac
  have sec : ContDiffOn ℝ ∞ (fun z => cell.sectionPoint (freshRadialRaw N a z)) U := by
    intro z hz
    exact ((work z hz).2.1.comp z (input.contDiffAt (op.mem_nhds hz))).contDiffWithinAt
  have inside : MapsTo (Prod.fst : Addr → Model) B U := fun _ h => h.1
  have reg : ContDiffOn ℝ ∞ inc B := (input.comp contDiffOn_fst inside).prodMk
    ((sec.comp contDiffOn_fst inside).add contDiffOn_snd)
  have og : IsOpen G := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (ob.mem_nhds hp.1) ((reg.contDiffAt (ob.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (oe.mem_nhds hp.2))
  have track := reg.mono (show G ⊆ B from inter_subset_left)
  have inGuard : MapsTo inc G cell.guard := fun _ h => h.2
  have angle : ContDiffOn ℝ ∞ (fun p => src.chart (1,cell.angle (inc p))) G :=
    src.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (rg.2.2.2.comp track inGuard))
  have hs : ContDiffOn ℝ ∞ (fun p => cell.hessian (inc p)) G := rg.2.2.1.comp track inGuard
  refine ⟨G,og,Prod.fst,fun p => src.chart (1,cell.angle (inc p)),fun p => cell.right (inc p),
    fun p => cell.left (inc p),fun p => cell.hessian (inc p),fun _ h => h.1.2,
    contDiffOn_fst,angle,fun i => (rg.1 i).comp track inGuard,
    fun i => (rg.2.1 i).comp track inGuard,
    fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp hs i) j,?_,?_⟩
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,samples,_⟩ := work p.1 hp.1.1
    rw [eq,em]
    exact (samples (inc p) hp.2).1
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dom,_⟩ := work p.1 hp.1.1
    obtain ⟨mem,_,rank⟩ := dom (inc p) hp.2
    rw [eq]
    exact ((rank _ mem).mpr rfl).1

theorem freshRadial_live_read (b : Module.Basis (Fin n) ℝ (N.row o).ker) (p : Addr)
    (subc : c.domain ⊆ N.domain) (hz : p.1 ∈ U) (hc : p.1 ∈ c.domain)
    (hp : freshRadialPut N a cell p ∈ cell.guard) :
    let T := freshRadial_live_cell N c a tensor metric src cell oe rg eq em U op sub ac work
    let q := freshRadialPut N a cell p
    p ∈ T.domain ∧ T.center p=p.1 ∧
    (T.hessian p,T.frequency p)=freshRadialMark tensor metric src cell q ∧
    T.rightMark p=cell.right q ∧ T.leftMark p=cell.left q ∧
    T.projected b p=freshRadialColumns tensor metric src cell q := by
  intro T q
  have live : p∈T.domain := ⟨⟨hz,hc⟩,hp⟩
  refine ⟨live,rfl,rfl,rfl,rfl,?_⟩
  have read : T.projected b p =
      FreshRoom.rawColumns N.stress (N.metric (T.center p)) (N.row (T.center p))
        (fderiv ℝ N.row (T.center p)) (T.frequency p) (T.rightMark p) (T.leftMark p) (T.hessian p) :=
    (nativeGraph_projected_pair N c b subc (T.center p) (T.center_inside live)
      (T.frequency p) (T.rightMark p) (T.leftMark p) (T.hessian p) (T.sample p live)).1
  rw [read,eq,em]
  rfl

end LiveCell
#print axioms freshRadialRaw_smooth
#print axioms freshRadial_live_cell
#print axioms freshRadial_live_read
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
