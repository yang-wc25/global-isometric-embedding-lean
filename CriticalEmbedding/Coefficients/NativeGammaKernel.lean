import CriticalEmbedding.Coefficients.CoupledMasterRank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The solved measurement rows act on the original symmetric stress by
contraction. Testing this action on the images of all tangent products
recovers the full intrinsic tensors. Their independence gives a right
inverse to the genuine held operator and fixes its kernel dimension. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Matrix Set Function Manifold Filter MeasureTheory GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline
  Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline
  Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section Algebra

variable {X V : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V] {n q : ℕ}

/-- Coordinate expansion in the finite target of the actual reading map. -/
private theorem dual_value_on_fin (f : (Fin q → ℝ) →ₗ[ℝ] ℝ) (y : Fin q → ℝ) :
    f y = ∑ i, f (Pi.single i (1 : ℝ)) * y i := by
  classical
  have hy : ∑ i, y i • Pi.single i (1 : ℝ) = y := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  calc
    f y = f (∑ i, y i • Pi.single i (1 : ℝ)) := congrArg f hy.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem independent_bilinear_tests (row : Fin q → X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (li : LinearIndependent ℝ row) (c : Fin q → ℝ)
    (tests : ∀ u v, ∑ i, c i * row i u v = 0) : ∀ i, c i = 0 := by
  have h : ∑ i, c i • row i = 0 := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,smul_eq_mul] using tests u v
  have eq : c = 0 := li.fintypeLinearCombination_injective (by
    rw [map_zero,Fintype.linearCombination_apply]
    exact h)
  intro i
  exact congrFun eq i

private theorem surjective_fin_of_annihilators (L : V →ₗ[ℝ] (Fin q → ℝ))
    (ann : ∀ f : (Fin q → ℝ) →ₗ[ℝ] ℝ, (∀ v, f (L v) = 0) → ∀ i, f (Pi.single i 1) = 0) :
    Surjective L := by
  have inj : Injective L.dualMap := by
    intro f g same
    let a := f-g
    have zero (v : V) : a (L v) = 0 := by
      apply sub_eq_zero.mpr
      exact DFunLike.congr_fun same v
    have single := ann a zero
    apply LinearMap.ext
    intro y
    apply sub_eq_zero.mp
    change a y = 0
    rw [dual_value_on_fin a y]
    simp only [single,zero_mul,Finset.sum_const_zero]
  exact (LinearMap.dualMap_injective_iff (f := L)).mp inj

/-- Pure tangent products distinguish the complete finite row stack.
Only their individual readings are needed. -/
theorem surjective_of_product_readings (L : V →ₗ[ℝ] (Fin q → ℝ))
    (row : Fin q → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (probe : X → X → V)
    (read : ∀ u v i, L (probe u v) i = row i u v) (li : LinearIndependent ℝ row) :
    Surjective L := by
  apply surjective_fin_of_annihilators L
  intro f killed
  apply independent_bilinear_tests row li (fun i => f (Pi.single i 1))
  intro u v
  have eq := (dual_value_on_fin f (L (probe u v))).symm.trans (killed (probe u v))
  simpa only [read] using eq

/-- The right inverse and the dimension of the actual linear kernel
are retained together for later perturbations. -/
def ExactHeldMap (n : ℕ) (L : V →ₗ[ℝ] (Fin q → ℝ)) : Prop :=
  Surjective L ∧ Module.finrank ℝ L.ker = 2*n-1 ∧
  ∃ R : (Fin q → ℝ) →ₗ[ℝ] V, L.comp R = LinearMap.id

theorem exactHeldMap_of_surjective [FiniteDimensional ℝ V] (hn : 0<n)
    (hq : q = (n-1).choose 2) (hd : Module.finrank ℝ V = (n+1).choose 2)
    (L : V →ₗ[ℝ] (Fin q → ℝ)) (hs : Surjective L) : ExactHeldMap n L := by
  have htop := LinearMap.range_eq_top.mpr hs
  have hdim := L.finrank_range_add_finrank_ker
  rw [htop,finrank_top,Module.finrank_fin_fun,hd] at hdim
  have hcount := stressHeldCount hn
  exact ⟨hs,by omega,L.exists_rightInverse_of_surjective htop⟩

/-- The two elementary characters and their sum act on the tangent
product with the full Hessian, including both mixed entries. -/
theorem groupTensor_on_product (ξ : Fin 2 → X →ₗ[ℝ] ℝ) (t s : Real.Angle) (u v : X) :
    groupTensor ξ t.toReal s.toReal u v =
      -t.cos * (ξ 0 u * ξ 0 v) + -s.cos * (ξ 1 u * ξ 1 v) +
      -(t+s).cos * ((ξ 0 u + ξ 1 u) * (ξ 0 v + ξ 1 v)) := by
  have h : Real.cos (t.toReal+s.toReal) = (t+s).cos := by
    rw [← Real.Angle.cos_coe,Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  simp only [groupTensor,Fin.sum_univ_two,primaryHessian,h,Real.Angle.cos_toReal,
    if_true,if_false,Fin.zero_ne_one,(by decide : (1 : Fin 2) ≠ 0),sub_zero,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]
  ring

end Algebra

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  {n q k m : ℕ}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)

private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance originalFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

/-- Actual elements of the original stress fiber testing both
arguments of a material measurement row. -/
def stressProductProbe (x : M) (u v : TangentSpace I x) : Old x :=
  (stressFiberEquiv I M x).symm (symmetricSquareProduct (TangentSpace I x) u v)

theorem originalSquare_product (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (u v : TangentSpace I x) :
    NativeStress.originalSquare (I := I) x ξ (stressProductProbe x u v) = ξ u * ξ v := by
  rw [NativeStress.originalSquare_apply,stressProductProbe,LinearEquiv.apply_symm_apply,
    supportedRankCovectorSquare_product] <;> rfl

section Physical

variable {Mark Site Color : Type*} [TopologicalSpace Mark] [CompactSpace Mark] [Fintype Site]
  (foot : Mark → M)
  (angles : Fin 2 → Fin (count n) → Fin 2 → Mark → Real.Angle)
  (fields : Fin 2 → Fin (count n) → Fin 2 → M → ℝ)

/-- Public cosines read the squares of the actual two public
differentials and of the differential of their sum. -/
def originalPublicHarmonic (z : ℝ × Mark) (a : Fin 2) (l : Fin (count n)) :
    Old (foot z.2) →L[ℝ] ℝ :=
  let square (F : M → ℝ) := NativeStress.originalSquare (I := I) (foot z.2) (mvfderiv I F (foot z.2))
  let u := angles a l 0 z.2
  let v := angles a l 1 z.2
  (-u.cos) • square (fields a l 0) + (-v.cos) • square (fields a l 1) +
    (-(u+v).cos) • square (fields a l 0 + fields a l 1)

theorem originalPublicHarmonic_product (z : ℝ × Mark) (a : Fin 2) (l : Fin (count n))
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (fields a l i) (foot z.2))
    (u v : TangentSpace I (foot z.2)) :
    originalPublicHarmonic (I := I) foot angles fields z a l (stressProductProbe _ u v) =
      groupTensor (fun i => intrinsicScalarFirst (I := I) (fields a l i) (foot z.2))
        (angles a l 0 z.2).toReal (angles a l 1 z.2).toReal u v := by
  rw [groupTensor_on_product]
  simp only [originalPublicHarmonic,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,originalSquare_product,mvfderiv_add (hf 0) (hf 1),intrinsicScalarFirst,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_coe]

variable (A : MeasuringLayout Site Color (Fin q)) (sw donor : Site → M → ℝ)
  (base : M → Fin q → ℝ) (recv : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
  (δ : ℝ) (C : Matrix (Fin (count n)) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)

/-- The complete original operator, evaluated on a tangent product,
returns the corresponding solved intrinsic tensor at the same mark. -/
theorem originalHeld_product (z : ℝ × Mark)
    (hf : ∀ a l i, MDifferentiableAt I 𝓘(ℝ,ℝ) (fields a l i) (foot z.2))
    (u v : TangentSpace I (foot z.2)) (j : Fin q) :
    NativeStress.originalHeld foot A sw donor base recv diag δ C code
      (originalPublicHarmonic (I := I) foot angles fields) z (stressProductProbe _ u v) j =
    intrinsicMasterRows (I := I) (fun i y => solvedScalarFamily A sw base z.1 y i)
      fields recv (diag z) (fun i => siteAmplitude A.target donor i (foot z.2)) δ C code
      (fun a l => (angles a l 0 z.2).toReal) (fun a l => (angles a l 1 z.2).toReal)
      (foot z.2) j u v := by
  have hr (a l) := originalPublicHarmonic_product foot angles fields z a l (hf a l) u v
  simp only [NativeStress.originalHeld,ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,originalSquare_product,
    hr,intrinsicMasterRows,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,intrinsicScalarSquare,
    LinearMap.smulRight_apply,intrinsicScalarFirst,smul_eq_mul,ContinuousLinearMap.coe_coe]

variable (b : Module.Basis (Fin n) ℝ E) (hfoot : Continuous foot)
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

local notation "New" => VectorBundleCore.Fiber (NativeStress.core (I := I) b foot hfoot)

private abbrev newMetric : RiemannianBundle New :=
  ⟨(NativeStress.continuousMetric g b foot hfoot).toRiemannianMetric⟩

private local instance newFinite (z : ℝ × Mark) : FiniteDimensional ℝ (New z) :=
  VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) New z

theorem publicHarmonic_is_pullback (z : ℝ × Mark) (a : Fin 2) (l : Fin (count n)) :
    letI : RiemannianBundle New := newMetric (foot:=foot) (b:=b) (hfoot:=hfoot) (g:=g)
    publicHarmonic (I := I) (n := n) (V := New) foot (NativeStress.reading (I := I) b foot hfoot) angles fields z a l =
      NativeStress.pullbackHarmonics b foot hfoot (originalPublicHarmonic (I := I) foot angles fields) z a l := by
  letI : RiemannianBundle New := newMetric (foot:=foot) (b:=b) (hfoot:=hfoot) (g:=g)
  ext Q
  rfl

/-- Conjugacy for the specific three-character harmonic in the paid
stack, including the mixed term associated with its sum character. -/
theorem actualHeld_is_pullback (z : ℝ × Mark) :
    letI : RiemannianBundle New := newMetric (foot:=foot) (b:=b) (hfoot:=hfoot) (g:=g)
    coupledPhysicalHeld (I := I) (n := n) (V := New) foot (NativeStress.reading (I := I) b foot hfoot)
      A sw donor base recv diag δ C code
      (publicHarmonic (I := I) (n := n) (V := New) foot (NativeStress.reading (I := I) b foot hfoot) angles fields) z =
    (NativeStress.originalHeld foot A sw donor base recv diag δ C code
      (originalPublicHarmonic (I := I) foot angles fields) z).comp
      (NativeStress.fiberEquiv (I := I) b foot hfoot z).toContinuousLinearMap := by
  letI : RiemannianBundle New := newMetric (foot:=foot) (b:=b) (hfoot:=hfoot) (g:=g)
  have hH : publicHarmonic (I := I) (n := n) (V := New) foot (NativeStress.reading (I := I) b foot hfoot) angles fields =
      NativeStress.pullbackHarmonics b foot hfoot (originalPublicHarmonic (I := I) foot angles fields) :=
    funext fun y => funext fun a => funext fun l => publicHarmonic_is_pullback foot angles fields b hfoot g y a l
  rw [hH]
  exact NativeStress.nativeHeld_eq_original g b foot hfoot A sw donor base recv diag δ C code _ z

theorem exactHeld_of_independent (z : ℝ × Mark) (hn : 0<n) (hq : q=(n-1).choose 2)
    (hf : ∀ a l i, MDifferentiableAt I 𝓘(ℝ,ℝ) (fields a l i) (foot z.2))
    (li : LinearIndependent ℝ (intrinsicMasterRows (I := I)
      (fun i y => solvedScalarFamily A sw base z.1 y i) fields recv (diag z)
      (fun i => siteAmplitude A.target donor i (foot z.2)) δ C code
      (fun a l => (angles a l 0 z.2).toReal) (fun a l => (angles a l 1 z.2).toReal) (foot z.2))) :
    letI : RiemannianBundle New := newMetric (foot:=foot) (b:=b) (hfoot:=hfoot) (g:=g)
    let H := originalPublicHarmonic (I := I) foot angles fields
    let old := NativeStress.originalHeld foot A sw donor base recv diag δ C code H z
    let σ := NativeStress.reading (I := I) b foot hfoot
    let new := coupledPhysicalHeld (I := I) (n := n) (V := New) foot σ A sw donor base recv diag δ C code
      (publicHarmonic (I := I) (n := n) (V := New) foot σ angles fields) z
    ExactHeldMap n old.toLinearMap ∧ ExactHeldMap n new.toLinearMap := by
  letI : RiemannianBundle New := newMetric (foot:=foot) (b:=b) (hfoot:=hfoot) (g:=g)
  let H := originalPublicHarmonic (I := I) foot angles fields
  let old := NativeStress.originalHeld foot A sw donor base recv diag δ C code H z
  let σ := NativeStress.reading (I := I) b foot hfoot
  let new := coupledPhysicalHeld (I := I) (n := n) (V := New) foot σ A sw donor base recv diag δ C code
    (publicHarmonic (I := I) (n := n) (V := New) foot σ angles fields) z
  change ExactHeldMap n old.toLinearMap ∧ ExactHeldMap n new.toLinearMap
  have hs : Surjective old.toLinearMap := surjective_of_product_readings _ _
    (stressProductProbe (I := I) (foot z.2))
    (originalHeld_product foot angles fields A sw donor base recv diag δ C code z hf) li
  let e := NativeStress.fiberEquiv (I := I) b foot hfoot z
  have iden : new = old.comp e.toContinuousLinearMap :=
    actualHeld_is_pullback foot angles fields A sw donor base recv diag δ C code b hfoot g z
  have hs' : Surjective new.toLinearMap := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨e.symm x,by simpa [iden] using hx⟩
  have ambient : Module.finrank ℝ (New z) = (n+1).choose 2 := by
    change Module.finrank ℝ (StressCoordinateModel n) = _
    exact finrank_euclideanSpace_fin
  have oldDim : Module.finrank ℝ (Old (foot z.2)) = (n+1).choose 2 :=
    e.toLinearEquiv.finrank_eq.symm.trans ambient
  exact ⟨exactHeldMap_of_surjective hn hq oldDim _ hs,exactHeldMap_of_surjective hn hq ambient _ hs'⟩

end Physical

section Native

variable {pos : 0<n} (D : NativeInventory I M n pos)

private local instance nativeGammaKernelCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- Two coordinate descriptions of the very same positive-coupling
operator, both mapping onto all the held slots including the pulse. -/
def NativeExactHeldAt {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) {lo hi : ℝ} (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (mark : PaidMark n M lo hi) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : PaidMark n M lo hi) := publicAngle axis z.elementary a l i y.2.1
  let pub := publicScalar axis z raw
  let diag := paidPulse (Fin.last D.beforePulse) (lo := lo) (hi := hi) (M := M)
  let old := NativeStress.originalHeld foot A ds d base recv diag δ C detector
    (originalPublicHarmonic (I := I) foot angles pub) (ε,mark)
  let new := coupledPhysicalHeld (n := n) foot σ A ds d base recv diag δ C detector
    (publicHarmonic (n := n) foot σ angles pub) (ε,mark)
  ExactHeldMap n old.toLinearMap ∧ ExactHeldMap n new.toLinearMap

theorem nativeExactHeldAt_of_rows {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) (mark : PaidMark n M lo hi)
    (li : LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) :
    NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark := by
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let axis := fundedTorusAxis n
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : PaidMark n M lo hi) := publicAngle axis z.elementary a l i y.2.1
  let pub := publicScalar axis z raw
  have smooth (a l i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a l i) :=
    linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  exact exactHeld_of_independent foot angles pub A ds d base (fundedReceiver D.name)
    (paidPulse (Fin.last D.beforePulse)) δ C (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code))
    b continuous_fst g (ε,mark) pos D.heldCount
    (fun a l i => (smooth a l i).mdifferentiableAt (by simp)) li

/-- The same paid interval with exact original and native kernel dimensions at every mark. -/
def NativeExactHeldWindow {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let ren := D.name.trans expandName
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm
  PaidPhysicalWindow (I := I)
    (fun ε => CoupledQuint.Returns (I := I) pos D.name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ (∀ mark : PaidMark n M lo hi,
        LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      HeldStressInertia foot σ B (n/8) ε ∧
      ∀ mark : PaidMark n M lo hi, NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark)
    A ds base B
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

theorem NativeCoupledKernelWindow.exact_held {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (hw : NativeCoupledKernelWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code := by
  obtain ⟨s,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hworks,hpay⟩ := hw
  refine ⟨s,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hworks,?_⟩
  intro ε hε
  obtain ⟨ret,rows,inertia⟩ := hpay ε hε
  exact ⟨ret,rows,inertia,fun mark => nativeExactHeldAt_of_rows D raw hraw z m ρ θ d ds b g δ C code ε mark (rows mark)⟩

/-- Fixed flags, cutoffs, detector and elected integers preceding the
full positive-coupling statement for the original stress kernel. -/
def NativeExactHeldFiber (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code

theorem NativeCoupledKernelFiber.exact_held (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeCoupledKernelFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C) :
    NativeExactHeldFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeExactHeldFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,hw⟩ := choose δ hδ J hJ hbase
  exact ⟨z,m,hm,cand,NativeCoupledKernelWindow.exact_held D raw
    (fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i))
    z m ρ sf θ d ds b g lo hi δ C code hw⟩

theorem NativeInventory.elect_exact_kernel (Cdrop : ℕ)
    (hn : max (nativeCoefficientThreshold Cdrop) (fundedInertiaThreshold 35) ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeExactHeldFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  obtain ⟨C,hC,h13,old,ho,bank,hb,lib,w,hw',t,full⟩ :=
    D.elect_coupled_kernel Cdrop hn hd g f₀ hf Nmin lo hi hl W hW hw
  exact ⟨C,hC,h13,old,ho,bank,hb,lib,w,hw',t,fun region hreg =>
    NativeCoupledKernelFiber.exact_held D Cdrop Nmin f₀ hf t b g old bank w region lo hi C (full region hreg)⟩

end Native

#print axioms originalHeld_product
#print axioms exactHeld_of_independent
#print axioms NativeInventory.elect_exact_kernel

end CriticalEmbedding.Coefficients.FlagStarRows
