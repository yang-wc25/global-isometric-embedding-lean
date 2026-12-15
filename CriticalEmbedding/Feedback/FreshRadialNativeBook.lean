import CriticalEmbedding.Feedback.FreshSurdAnchor
import CriticalEmbedding.Feedback.FreshRadialAnchorMarked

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

section NativeBook
variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))


local notation "Axes" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Pair" => Matrix (Fin n) (Fin 2) ℂ
local notation "Block" => ((Fin n → Fin n → ℂ) × (Fin n → Fin 2 → ℂ))
local notation "Mark" => (Matrix (Fin n) (Fin n) ℂ × StrongDual ℝ Model)
local notation "Laws" => NativeMarkSource r cell.d
local notation "Param" => (JRaw × Laws)
open FreshTable

/-- An address contains an angle *relative* to the original section. -/
def freshRadialPlace (w : JRaw) (u : Laws) : Param := (w,cell.sectionPoint w + u)

def freshRadialMark (p : Param) : Mark :=
  (cell.hessian p,src.chart (1,cell.angle p))

def freshRadialColumns (p : Param) : Pair :=
  FreshRoom.rawColumns tensor metric p.1.2.1 p.1.2.2
    (src.chart (1,cell.angle p)) (cell.right p) (cell.left p) (cell.hessian p)

private theorem freshRadial_opened (f : Fin 2 → Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) (a : Fin 2) :
    openedRightTable f i a = (f 0 i a:ℂ)+(f 1 i a:ℂ)*Complex.I := by
  simp only [openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul]
  exact (Complex.re_add_im _).symm

/-- The first matrix is bilinear in the true marked pair; it does not
read the row right inverse that is needed for the second matrix. -/
theorem freshRadial_columns_continuous (K₀ : Set Param) (rg : cell.smoothOnGuard)
    (sub : K₀ ⊆ cell.guard)
    (sym : ∀ p ∈ K₀,(cell.hessian p).transpose=cell.hessian p)
    (pos : ∀ p ∈ K₀,(phaseImaginaryWeight (cell.hessian p)).PosDef) :
    ∀ i a, ContinuousOn (fun p => freshRadialColumns tensor metric src cell p i a) K₀ := by
  have sh (i j : Fin n) : ContDiffOn ℝ ∞ (fun p => cell.hessian p i j) K₀ :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (rg.2.2.1.mono sub) i) j)
  have root := (nativeRoot_material_entries cell.hessian K₀ sh sym pos).1
  let A := fun p : Param => (nativePhysicalPair tensor metric Axes p.1.2.1 p.1.2.2
    (src.chart (1,cell.angle p)) (cell.right p) (cell.left p)).1
  let f := fun (p : Param) (l : Fin 2) =>
    (fullShapeJetTable tensor metric Axes (p.1.2.1,p.1.2.2)
      (src.chart (1,cell.angle p)) (cell.right p l) (cell.left p)).1
  have cont (l : Fin 2) (i : Fin n) (a : Fin 2) :
      ContinuousOn (fun p => f p l i a) K₀ := by
    have col := (contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn
      ((rg.1 l).mono sub)
    exact ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord i).toContinuousLinearMap.continuous.comp_continuousOn
      (col.clm_apply ((rg.2.1 a).mono sub)).continuousOn
  have first (i : Fin n) (a : Fin 2) : ContinuousOn (fun p => A p i a) K₀ := by
    have eq : (fun p => A p i a) = fun p => (f p 0 i a:ℂ) + (f p 1 i a:ℂ)*Complex.I :=
      funext (fun p => freshRadial_opened (f p) i a)
    rw [eq]
    exact (Complex.continuous_ofReal.comp_continuousOn (cont 0 i a)).add
      ((Complex.continuous_ofReal.comp_continuousOn (cont 1 i a)).mul continuousOn_const)
  intro i a
  change ContinuousOn (fun p => (realMatrixC (nativeRoot (cell.hessian p))*A p) i a) K₀
  simp only [Matrix.mul_apply]
  apply continuousOn_finsetSum
  intro l _
  exact (Complex.continuous_ofReal.comp_continuousOn (root i l).continuousOn).mul (first l a)

theorem freshRadial_tube (L₀ : Set Laws) (μ : Measure Laws)
    (I : Set JRaw) (ci : IsCompact I)
    (paid : ∀ w ∈ I, cell.works tensor metric Axes src μ L₀ w)
    (cap : ℝ) (cp : 0 < cap) (scale : cap ≤ cell.scale) (cl : IsCompact L₀)
    (s : ℕ) :
    ∃ t > (0:ℝ), t ≤ cap ∧ ∃ K₀ : Set Param, IsCompact K₀ ∧ K₀ ⊆ cell.guard ∧
    (∀ w∈I,∀ u∈Icc (0:ℝ) t,∀ θ∈L₀, freshRadialPlace cell w (u • θ) ∈ K₀) ∧
    ∀ p∈K₀, NativePhysicalSampleAt tensor metric Axes p.1.2.1 p.1.2.2
        (src.chart (1,cell.angle p)) (cell.right p) (cell.left p) (cell.hessian p) ∧
      PoleSafe s (freshRadialColumns tensor metric src cell p) := by
  have gate (w) (hw : w ∈ I) (u : ℝ) (hu : u ∈ Icc (0:ℝ) cap) (θ) (hθ : θ ∈ L₀) :
      (w,cell.sectionPoint w + u • θ) ∈ cell.guard := by
    by_cases hz : u = 0
    · simpa only [hz,zero_smul,add_zero] using (paid w hw).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := paid w hw
    exact (fiber u (lt_of_le_of_ne hu.1 (Ne.symm hz)) (hu.2.trans scale)).1 hθ
  obtain ⟨h₀,hp,δ,dp,safe⟩ :=
    freshCellRate_stage tensor metric Axes src cell L₀ μ I ci paid cap cp cl gate s 1 1 one_pos one_pos
  let t := min h₀ cap
  let U := I ×ˢ (Icc (0:ℝ) t ×ˢ L₀)
  let pick := fun p : JRaw × (ℝ × Laws) => freshRadialPlace cell p.1 (p.2.1 • p.2.2)
  have con : ContinuousOn pick U := by
    intro p hp₀
    exact (continuousAt_fst.prodMk
      (((paid p.1 hp₀.1).2.1.continuousAt.comp continuousAt_fst).add
        ((continuousAt_fst.comp continuousAt_snd).smul
          (continuousAt_snd.comp continuousAt_snd)))).continuousWithinAt
  have cover : pick '' U ⊆ cell.guard := by
    rintro _ ⟨p,h,rfl⟩
    exact gate p.1 h.1 p.2.1 ⟨h.2.1.1,h.2.1.2.trans (min_le_right _ _)⟩ p.2.2 h.2.2
  refine ⟨t,lt_min hp cp,min_le_right _ _,pick '' U,
    (ci.prod (isCompact_Icc.prod cl)).image_of_continuousOn con,cover,?_,?_⟩
  · intro w hw u hu θ hθ
    exact ⟨(w,u,θ),⟨hw,hu,hθ⟩,rfl⟩
  rintro _ ⟨⟨w,u,θ⟩,⟨hw,hu,hθ⟩,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sample,_⟩ := paid w hw
  have hr := (sample _ (cover ⟨(w,u,θ),⟨hw,hu,hθ⟩,rfl⟩)).1
  have hstep : u ∈ Icc (0:ℝ) (1*h₀^(1:ℝ)) := by
    rw [Real.rpow_one,one_mul]
    exact ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have floor₀ := ((safe h₀ ⟨hp,le_rfl⟩ u hstep).2 w hw θ hθ).2
  exact ⟨hr,FreshRoom.rawColumns_paid tensor metric _ _ _ _ _ _ hr s dp floor₀⟩

/-- All prices below refer to the same cell, and in particular include
the actual zero-offset center in the angular set. -/
theorem freshRadial_native_book (L₀ : Set Laws) (μ : Measure Laws)
    (I : Set JRaw) (ci : IsCompact I)
    (paid : ∀ w ∈ I, cell.works tensor metric Axes src μ L₀ w)
    (cap : ℝ) (cp : 0 < cap) (scale : cap ≤ cell.scale) (cl : IsCompact L₀)
    (rg : cell.smoothOnGuard) (s : ℕ) :
    ∃ t > (0:ℝ), t ≤ cap ∧
    ∃ K₀ : Set Param, IsCompact K₀ ∧ K₀ ⊆ cell.guard ∧
      (∀ w∈I,∀ u∈Icc (0:ℝ) t,∀ θ∈L₀, freshRadialPlace cell w (u • θ) ∈ K₀) ∧
    ∃ marks : Set Mark, IsCompact marks ∧
      (∀ y ∈ marks, y.1.transpose = y.1) ∧
      (∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef) ∧
    ∃ mat : Set Block, IsCompact mat ∧ (∀ y∈mat, PoleSafe s (Matrix.of y.2)) ∧
    ∃ fee ≥ (0:ℝ), ∀ p∈K₀,
      freshRadialMark tensor metric src cell p ∈ marks ∧
      (fun i l => whitenedHessian (cell.hessian p) i l,
       fun i l => freshRadialColumns tensor metric src cell p i l) ∈ mat ∧
      (∀ a, ‖cell.left p a‖ ≤ fee) ∧ ‖nativeRightColumn (cell.right p)‖ ≤ fee := by
  obtain ⟨t,tp,tc,K₀,ck,sub,live,read⟩ := freshRadial_tube tensor metric src cell
    L₀ μ I ci paid cap cp scale cl s
  have sym (p) (hp:p∈K₀) := (read p hp).1.2.2.1
  have pos (p) (hp:p∈K₀) := (read p hp).1.2.2.2.2.1
  have sh (i j : Fin n) : ContDiffOn ℝ ∞ (fun p => cell.hessian p i j) K₀ :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (rg.2.2.1.mono sub) i) j
  have cmark : ContinuousOn (freshRadialMark tensor metric src cell) K₀ :=
    (rg.2.2.1.mono sub).continuousOn.prodMk
      (src.chart.continuous.comp_continuousOn
        (continuousOn_const.prodMk (rg.2.2.2.mono sub).continuousOn))
  have cont := freshRadial_columns_continuous tensor metric src cell K₀ rg sub sym pos
  obtain ⟨mat,cm,mem,guard⟩ := FreshRoom.marked s K₀ ck cell.hessian
    (freshRadialColumns tensor metric src cell) sh sym pos cont (fun p hp => (read p hp).2)
  have lc : ContinuousOn cell.left K₀ :=
    continuousOn_pi.mpr (fun i => ((rg.2.1 i).mono sub).continuousOn)
  have rc : ContinuousOn (fun p => nativeRightColumn (cell.right p)) K₀ := by
    apply continuousOn_pi.mpr
    intro i
    have read₀ (a : Fin 2) : ContinuousOn
        (fun p => (cell.right p a (EuclideanSpace.basisFun (Fin n) ℝ i) : ℂ)) K₀ :=
      Complex.continuous_ofReal.comp_continuousOn
        (((rg.1 a).mono sub).continuousOn.clm_apply continuousOn_const)
    exact (read₀ 0).add ((read₀ 1).mul continuousOn_const)
  obtain ⟨l,hl⟩ := ck.exists_bound_of_continuousOn lc
  obtain ⟨r₁,hr⟩ := ck.exists_bound_of_continuousOn rc
  refine ⟨t,tp,tc,K₀,ck,sub,live,_,ck.image_of_continuousOn cmark,?_,?_,
    mat,cm,guard,max 0 (max l r₁),le_max_left _ _,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact sym p hp
  · rintro _ ⟨p,hp,rfl⟩
    exact pos p hp
  intro p hp
  exact ⟨⟨p,hp,rfl⟩,mem p hp,
    fun a => (norm_le_pi_norm (cell.left p) a).trans
      ((hl p hp).trans ((le_max_left _ _).trans (le_max_right _ _))),
    (hr p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end NativeBook
#print axioms freshRadial_columns_continuous
#print axioms freshRadial_tube
#print axioms freshRadial_native_book
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
