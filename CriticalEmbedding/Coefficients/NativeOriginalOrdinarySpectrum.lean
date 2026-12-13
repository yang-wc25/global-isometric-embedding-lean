import CriticalEmbedding.Coefficients.NativeOriginalOpenedReserve
import CriticalEmbedding.Coefficients.NativeOrdinaryGaussianReadings
import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativeGaussianCenterDerivative
import CriticalEmbedding.Coefficients.NativeMaterialSignedNeighborhood
import CriticalEmbedding.Coefficients.NativeElectedPencilLifts

/-! Ordinary Gaussian spectra at an elected physical high group. The two
position and velocity matrices are evaluated in the original tangent
basis at this mark. Their ordinary rows are transported along a single
angular chart of the original compression. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section OpeningTables

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

variable {I K A Y : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem ordinary_table_basis (B : I → A →L[ℝ] Y →L[ℝ] ℝ)
    (r : Fin 2 → A) (l : K → Y) (ν : Fin 2) (M : Matrix I K ℝ)
    (entries : ∀ i k,B i (r ν) (l k)=M i k) :
    openingReadTable B r l (Pi.single ν 1)=M := by
  let w : Fin 2 → Matrix I K ℝ := fun j => Matrix.of (fun i k => B i (r j) (l k))
  change physicalPairMap w (Pi.single ν 1)=M
  rw [physicalPairMap_single]
  exact Matrix.ext entries

private theorem ordinary_table_eq (B : I → A →L[ℝ] Y →L[ℝ] ℝ)
    (r : Fin 2 → A) (l : K → Y) (M : Fin 2 → Matrix I K ℝ)
    (entries : ∀ ν i k,B i (r ν) (l k)=M ν i k) :
    openingReadTable B r l=physicalPairMap M := by
  apply (Pi.basisFun ℝ (Fin 2)).ext
  intro ν
  rw [Pi.basisFun_apply,physicalPairMap_single]
  exact ordinary_table_basis B r l ν (M ν) (entries ν)

private theorem reserve_of_opened_frames
    (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (F : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ)
    (u : ℝ×ℝ → A) (r : ℝ×ℝ → Fin 2 → A) (l : ℝ×ℝ → Fin 2 → Y)
    (u₀ : A) (r₀ : Fin 2 → A) (v : K → Y) (a c₀ c₁ : K → ℝ)
    (ind : LinearIndependent ℝ ![a,c₀])
    (atCenter : ∀ t,u (0,t)=u₀ ∧ r (0,t)=r₀ ∧
      l (0,t)=![∑ i,a i • v i,∑ i,(c₀+t • c₁) i • v i])
    (smooth : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ u y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ ∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y)
    (b : Fin 2 → Fin 2 → ℝ)
    (certificate :
      let P₀ := openingReadTable X r₀ v
      let V₀ := openingReadTable (fun i => F i u₀) r₀ v
      let U := columnsOfRealImag (P₀ (b 0)) (P₀ (b 1))
      let W := columnsOfRealImag (V₀ (b 0)) (V₀ (b 1))
      0<physicalRealForm U W a a ∧ 0<physicalRealForm U W c₀ c₀ ∧ physicalRealForm U W a c₀=0 ∧
      ∀ t : ℝ,physicalCompatibilityRealForm U W a (c₀+t • c₁)=0 ∧
        physicalCompatibilityImagForm U W a (c₀+t • c₁)=0 ∧ physicalImagForm U W a (c₀+t • c₁)=t)
    {frames : ℝ×ℝ → Prop} (hf : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),frames y) :
    ∃ radius gain : ℝ,0<radius ∧ 0<gain ∧
      (∀ t : ℝ,|t|≤radius → ∀ z : Fin 2 → ℝ,‖z‖=1 → gain≤‖∑ i,z i • ![a,c₀+t • c₁] i‖) ∧
      (∀ y∈Metric.ball ((0,0):ℝ×ℝ) radius,frames y) ∧
      ∀ good : ℝ×ℝ → Prop,(∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),y.1≠0 → good y) → ∀ α : ℝ,0<α →
        OriginalOpeningReserve (fun y => openingReadTable X (r y) (l y))
          (fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)) b good (min α radius) := by
  obtain ⟨pSmooth,vSmooth,matched⟩ := opening_gaussian_germs X F u r l u₀ r₀ v a c₀ c₁ atCenter smooth b
  obtain ⟨ρ,gain,pr,pg,low⟩ := crossing_coefficient_gain a c₀ c₁ ind
  have hframes : {y | frames y} ∈ 𝓝 ((0,0):ℝ×ℝ) := hf
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp hframes
  have pos : 0<min ρ δ := lt_min pr hδ
  refine ⟨min ρ δ,gain,pos,pg,fun t ht => low t (ht.trans (min_le_left _ _)),
    fun _ hy => ball (Metric.ball_subset_ball (min_le_right _ _) hy),?_⟩
  intro good hg α hα
  let P₀ := openingReadTable X r₀ v
  let V₀ := openingReadTable (fun i => F i u₀) r₀ v
  exact buy_original_opening_reserve (fun y => openingReadTable X (r y) (l y))
    (fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)) b
    (columnsOfRealImag (P₀ (b 0)) (P₀ (b 1))) (columnsOfRealImag (V₀ (b 0)) (V₀ (b 1)))
    a c₀ c₁ (min α (min ρ δ)) (lt_min hα pos) good hg certificate pSmooth vSmooth (.of_forall matched)

end OpeningTables

section OpeningTransport
open scoped Matrix

/-- Recover the two coefficient sums in the chosen frame from their
actual images in the physical kernel. -/
private theorem center_pair_of_actual_stress
    {I U V Y Z : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid Y] [Module ℝ Y]
    (base : Module.Basis I ℝ U) (incl : U →ₗ[ℝ] V) (R : V ≃ₗ[ℝ] Y)
    (N : V → Z) (inj : Injective N) (a c : I → ℝ) (l : Fin 2 → Y)
    (line : (fun i => N (R.symm (l i))) =
      ![N (incl (base.equivFun.symm a)), N (incl (base.equivFun.symm c))]) :
    l = ![∑ i, a i • R (incl (base i)), ∑ i, c i • R (incl (base i))] := by
  let S := R.toLinearMap.comp incl
  have recover (v : Y) (d : I → ℝ)
      (h : N (R.symm v) = N (incl (base.equivFun.symm d))) :
      v = ∑ i, d i • R (incl (base i)) := by
    have eq : v = S (base.equivFun.symm d) :=
      (R.apply_symm_apply v).symm.trans (congrArg R (inj h))
    refine eq.trans ?_
    change S (base.equivFun.symm d) = ∑ i, d i • S (base i)
    rw [base.equivFun_symm_apply]
    simp only [map_sum, map_smul]
  funext i
  fin_cases i
  · exact recover (l 0) a (congrFun line 0)
  · exact recover (l 1) c (congrFun line 1)

/-- Continuity of the angular slice pulls the prescribed test back
through the very opening whose central direction is fixed. -/
private theorem opening_test_near_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Submodule ℝ X} (u : X) (ψ : ℝ×ℝ → U)
    (center : u + (ψ (0,0) : X) = u) (hc : ContinuousAt ψ (0,0))
    (test : U → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:U), ∀ g : Prop, g → test v g) :
    ∀ᶠ y in 𝓝 ((0,0) : ℝ×ℝ), ∀ g : Prop, g → test (ψ y) g := by
  have zero : ψ (0,0) = 0 := by
    apply Subtype.ext
    exact add_left_cancel (center.trans (add_zero u).symm)
  have h : ∀ᶠ v in 𝓝 (ψ (0,0)), ∀ g : Prop, g → test v g := by
    rw [zero]
    exact keep
  exact hc.tendsto.eventually h

/-- Replace both tables by their physical readings while
leaving the purchased radius, direction and geometric test unchanged. -/
private theorem reserve_of_table_identity {n : ℕ}
    (T V : ℝ×ℝ → (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ)
    (tab : ℝ×ℝ → ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ) ×
      ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ))
    (b : Fin 2 → Fin 2 → ℝ) (rr : ℝ)
    (same : ∀ y, T y = (tab y).1 ∧ V y = (tab y).2)
    (buy : ∀ g : ℝ×ℝ → Prop, (∀ᶠ y in 𝓝 ((0,0) : ℝ×ℝ), y.1 ≠ 0 → g y) →
      ∀ α : ℝ, 0 < α → OriginalOpeningReserve T V b g (min α rr))
    {good : ℝ×ℝ → Prop} (hg : ∀ᶠ y in 𝓝 ((0,0) : ℝ×ℝ), y.1 ≠ 0 → good y) :
    ∀ α : ℝ, 0 < α → OriginalOpeningReserve
      (fun y => (tab y).1) (fun y => (tab y).2) b good (min α rr) := by
  have he : T = fun y => (tab y).1 := funext fun y => (same y).1
  have hf : V = fun y => (tab y).2 := funext fun y => (same y).2
  intro α hα
  rw [← he, ← hf]
  exact buy good hg α hα

end OpeningTransport

private theorem injective_of_two_independent_images
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (x : Fin 2 → X)
    (dim : finrank ℝ X=2) (ind : LinearIndependent ℝ (fun i => T (x i))) :
    Injective T := by
  classical
  let y : Fin 2 → LinearMap.range T := fun i => ⟨T (x i),x i,rfl⟩
  have yi : LinearIndependent ℝ y := LinearIndependent.of_comp (LinearMap.range T).subtype ind
  have bound : 2 ≤ finrank ℝ (LinearMap.range T) := by simpa using yi.fintype_card_le_finrank
  have total := T.finrank_range_add_finrank_ker
  have zero : finrank ℝ (LinearMap.ker T)=0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)

/-- Keep the original interval and every spectral and divisor receipt
while applying a condition proved on its ambient ball. -/
private theorem reserve_map_in_ball {k : ℕ}
    {R S : ℝ×ℝ → (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin 2) ℝ} {v : Fin 2 → (Fin 2 → ℝ)}
    {condition result : ℝ×ℝ → Prop} {δ₀ : ℝ} (res : OriginalOpeningReserve R S v condition δ₀)
    (keep : ∀ y∈Metric.ball ((0,0):ℝ×ℝ) δ₀,condition y → result y) :
    OriginalOpeningReserve R S v result δ₀ := by
  obtain ⟨p,l,t,r,slope,gap,c,cap,price,rat,root,H,hp,pb,hl,lt',tr,rb,ps,pg,pc,cc,pp,
    low,high,hit,irr,unique,inverse,«on»,tail⟩ := res
  refine ⟨p,l,t,r,slope,gap,c,cap,price,rat,root,H,hp,pb,hl,lt',tr,rb,ps,pg,pc,cc,pp,
    low,high,hit,irr,unique,inverse,?_,tail⟩
  intro t' ht'
  have pos' := hl.trans_le ht'.1
  have «near» : (p,t')∈Metric.ball ((0,0):ℝ×ℝ) δ₀ := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos pos'] using
      max_lt pb (ht'.2.trans_lt rb)
  exact ⟨keep (p,t') «near» («on» t' ht').1,(«on» t' ht').2⟩

/-- A pair of independent coordinate readings in a two-dimensional space
already detects equality after pullback by a surjective normal chart. -/
private theorem injective_normal_pullback
    {X A B Y : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup Y] [Module ℝ Y]
    (T : X →ₗ[ℝ] Y) (x : Fin 2 → X) (dim : finrank ℝ X = 2)
    (ind : LinearIndependent ℝ (fun i => T (x i)))
    (R : X → Module.Dual ℝ A) (e : B →ₗ[ℝ] A) (onto : Surjective e)
    (probe : Module.Dual ℝ A →ₗ[ℝ] Y) (read : ∀ v, probe (R v) = T v) :
    Injective (fun v => (R v).comp e) := by
  intro v w h
  have eq : R v = R w := by
    apply LinearMap.ext
    intro a
    obtain ⟨z,rfl⟩ := onto a
    exact DFunLike.congr_fun h z
  apply injective_of_two_independent_images T x dim ind
  exact (read v).symm.trans ((congrArg probe eq).trans (read w))

/-- Taking the fixed pair of indices before applying openness avoids
any identification of the moving kernels with the central kernel. -/
private theorem independent_opening_pair_near
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
    (B : I → X →L[ℝ] X →L[ℝ] ℝ) (ξ : ℝ×ℝ → X) (r : ℝ×ℝ → Fin 2 → X)
    (su : ContinuousAt ξ (0,0)) (sr : ∀ i, ContinuousAt (fun y => r y i) (0,0))
    (table : J × Fin 2 → I → ℝ) (j : J) (ind : LinearIndependent ℝ table)
    (base : ∀ i h, B h (ξ (0,0)) (r (0,0) i) = table (j,i) h) :
    ∀ᶠ y in 𝓝 ((0,0) : ℝ×ℝ), LinearIndependent ℝ
      (fun i : Fin 2 => fun h : I => B h (ξ y) (r y i)) := by
  classical
  let read (y : ℝ×ℝ) (i : Fin 2) (h : I) := B h (ξ y) (r y i)
  have hc : ContinuousAt read (0,0) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro h
    have c : ContinuousAt (fun y => B h (ξ y)) (0,0) :=
      (B h).continuous.continuousAt.comp su
    exact c.clm_apply (sr i)
  have init : LinearIndependent ℝ (read (0,0)) := by
    have eq : read (0,0) = table ∘ (fun i : Fin 2 => (j,i)) :=
      funext fun i => funext (base i)
    rw [eq]
    exact ind.comp (fun i : Fin 2 => (j,i)) (fun _ _ h => congrArg Prod.snd h)
  have op : IsOpen {t : Fin 2 → I → ℝ | LinearIndependent ℝ t} :=
    isOpen_setOfPred_linearIndependent
  have hit : read (0,0) ∈ {t : Fin 2 → I → ℝ | LinearIndependent ℝ t} := init
  exact hc.tendsto (op.mem_nhds hit)

/-- First bound the requested opening by a radius for the germ.
The witness for this smaller request keeps its entire interval,
its original root and every quantitative bound at the larger radius. -/
private theorem reserve_map_germ {k : ℕ}
    {R S : ℝ×ℝ → (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin 2) ℝ} {v : Fin 2 → (Fin 2 → ℝ)}
    {condition result : ℝ×ℝ → Prop} {ρ : ℝ}
    (buy : ∀ α : ℝ, 0 < α → OriginalOpeningReserve R S v condition (min α ρ))
    (keep : ∀ᶠ y in 𝓝 ((0,0) : ℝ×ℝ), condition y → result y) :
    ∀ α : ℝ, 0 < α → OriginalOpeningReserve R S v result (min α ρ) := by
  have h : {y | condition y → result y} ∈ 𝓝 ((0,0) : ℝ×ℝ) := keep
  obtain ⟨δ,hδ,inc⟩ := Metric.mem_nhds_iff.mp h
  intro α hα
  let β := min α δ
  have bound : min β ρ ≤ min α ρ :=
    le_min ((min_le_left β ρ).trans (min_le_left α δ)) (min_le_right β ρ)
  refine OriginalOpeningReserve.mono_radius ?_ bound
  refine reserve_map_in_ball (buy β (lt_min hα hδ)) ?_
  intro y hy
  exact inc (Metric.ball_subset_ball ((min_le_left β ρ).trans (min_le_right α δ)) hy)

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Angles" => Torus (n/20)

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The physical tensor selected by the compression is determined by its
polarized readings. The coordinate change ranges over all cotangent pairs. -/
theorem MaterialKernelPatch.ordinary_native_tensor (p : Parameter) (x : ChartSpace)
    (hx : (p,x) ∈ P.rawSource) (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (Q : (AtCompression p x hx imm).ker) :
    (P.nativeStressAtMark b p x hx imm Q).val =
      P.heldTensor b (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) Q.val := by
  let s := MarkAt p x
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let cot := P.cotangentReindex s hs
  let form := Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1
  have mono := HeldPencil.bilinear_injective form
    (Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) (μ x).1.1).1
  have read := (P.compression_pencil_reads b p s hx imm).choose_spec.1 Q
  apply mono
  apply LinearMap.ext
  intro η
  apply LinearMap.ext
  intro ξ
  obtain ⟨u,rfl⟩ := cot.surjective η
  obtain ⟨v,rfl⟩ := cot.surjective ξ
  exact (read u v).symm.trans (P.heldTensor_read b s hs Q.val u v)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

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
local notation:max "Native" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation "Two" => (Fin 2 → ℝ)
local notation:max "ordinaryMark" T:arg p:arg x:arg => (x,((T).rawRead (p,x)).2)
local notation:max "ordinaryCompression" T:arg B₀:arg p:arg x:arg hx:arg inj:arg =>
  (T).cubicCompression B₀ p (ordinaryMark T p x)
    ((T).within_support (materialRawDecode (n := n) p,x) hx) inj

/-- Read the actual two ordinary tensors against the physical directions.
The two matrices use the same material tangent and normal frames. -/
def MaterialKernelPatch.openedReadTables (P : Patch ord radius B μ) (b : Module.Basis (Fin n) ℝ Model)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (u : Cov) (r : Fin 2 → Cov)
    (l : Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (ordinaryCompression P b p x hx imm).ker)) :
    (Two →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ) × (Two →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ) :=
  let k := μ x
  let co := P.cotangentReindex (ordinaryMark P p x) (P.within_support (materialRawDecode (n := n) p,x) hx)
  let T := fun i => (P.nativeStressAtMark b p x hx imm
    ((originalOpeningRiesz (Forms b P (ordinaryMark P p x)) (ordinaryCompression P b p x hx imm)).symm (l i))).val
  let col := materialMarkColumn (n := n) (f := f) ord radius B k p
  (physicalPairMap fun ν => positionColumns basis (fun i => originalStressTangent k.1.1 (T i) (co (r ν))),
   physicalPairMap fun ν => covectorColumns basis (fun i => physicalFastCovector «D» raw z sf d ds δ C code
     k.1.1 (T i) k.2 col names normal (P.gaussianNormalRead p x hx names normal u (r ν))))

/-- The sign and all the kinetic quantities refer to the original
covectors and the actual material stress at the nominated mark. -/
def MaterialKernelPatch.RawSignedProgram.ordinarySpectrumWhere (L : P.RawSignedProgram b q a ha imm F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) (test : Tang → Prop → Prop) : Prop :=
  let u := L.u j w
  let τ' := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let nat := Native w hx
  let cot := Cot w hx
  let k := k₀ w
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ (ψ : ℝ×ℝ → Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx)
    (d₂ : Two), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
      let ξ (v : ℝ×ℝ) := u+(ψ v:Cov)
      let right (v : ℝ×ℝ) := (rightAt (W_at w) (C_at w hx) (ξ v)).map cot.toLinearMap
      let left (v : ℝ×ℝ) (i : Fin 2) := nat ((RieszAt w hx).symm (l v i))
      let tab (v : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis (ξ v) (r v) (l v)
      (∀ t,ξ (0,t)=u ∧ r (0,t)=L.right j w) ∧
      ∀ α : ℝ,0<α → OriginalOpeningSpectrum (fun y => (tab y).1) (fun y => (tab y).2)
        ![Pi.single 0 (1:ℝ),d₂] (fun y => test (ψ y) (ξ y∈plane ∧ pivot.read (ξ y)=1 ∧
        0<sign*originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧ finrank ℝ (right y)=2 ∧
        (∀ i,cot (r y i)∈right y) ∧ (∀ η,η∈right y ↔ ∀ Q : K,originalPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η Q.val=0) ∧
        (∀ i η,originalPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0) ∧
        Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (ξ y)))) α

/-- The original high left coefficient injections and their gain are
retained together with the arithmetic reserve over the full interval. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere (L : P.RawSignedProgram b q a ha imm F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) (test : Tang → Prop → Prop) : Prop :=
  let u := L.u j w
  let τ' := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let nat := Native w hx
  let cot := Cot w hx
  let k := k₀ w
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ (ψ : ℝ×ℝ → Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx)
    (d₂ : Two), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
      let ξ (v : ℝ×ℝ) := u+(ψ v:Cov)
      let right (v : ℝ×ℝ) := (rightAt (W_at w) (C_at w hx) (ξ v)).map cot.toLinearMap
      let left (v : ℝ×ℝ) (i : Fin 2) := nat ((RieszAt w hx).symm (l v i))
      let tab (v : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis (ξ v) (r v) (l v)
      (∀ t,ξ (0,t)=u ∧ r (0,t)=L.right j w) ∧
      ∃ (a₀ c₀ c₁ : Fin 96 → ℝ) (gainRadius gain : ℝ),
        LinearIndependent ℝ ![a₀,c₀] ∧ 0<gainRadius ∧ 0<gain ∧
        (∀ t : ℝ,|t|≤gainRadius → ∀ v : Fin 2 → ℝ,‖v‖=1 → gain≤‖∑ i,v i • ![a₀,c₀+t • c₁] i‖) ∧
        ((∀ t : ℝ,
          let ref := fun i : Fin 96 => (RieszAt w hx)
            ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
          l (0,t)=![∑ i,a₀ i • ref i,∑ i,(c₀+t • c₁) i • ref i]) ∧
         (∀ y ∈ Metric.ball ((0,0):ℝ×ℝ) gainRadius,
           ContDiffAt ℝ ∞ ψ y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
             (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
             (∀ i,cot (r y i)∈right y) ∧
             ∀ i η,originalPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0)) ∧
        ∀ α : ℝ,0<α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
        ![Pi.single 0 (1:ℝ),d₂] (fun y => test (ψ y) (ξ y∈plane ∧ pivot.read (ξ y)=1 ∧
        0<sign*originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧ finrank ℝ (right y)=2 ∧
        (∀ i,cot (r y i)∈right y) ∧ (∀ η,η∈right y ↔ ∀ Q : K,originalPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η Q.val=0) ∧
        (∀ i η,originalPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0) ∧
        Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (ξ y)))) (min α gainRadius)

def MaterialKernelPatch.RawSignedProgram.ordinarySpectrumAt (L : P.RawSignedProgram b q a ha imm F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) : Prop :=
  L.ordinarySpectrumWhere w hx j names normal basis (fun _ good => good)

/-- Forget the interval while retaining its selected physical point. -/
theorem MaterialKernelPatch.RawSignedProgram.reserve_to_spectrum
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) (test : Tang → Prop → Prop)
    (paid : L.ordinaryReserveWhere w hx j names normal basis test) :
    L.ordinarySpectrumWhere w hx j names normal basis test := by
  obtain ⟨ψ,r,l,d₂,dir,cent,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,buy⟩ := paid
  exact ⟨ψ,r,l,d₂,dir,cent,fun α hα => ((buy α hα).mono_radius (min_le_left _ _)).to_spectrum⟩

set_option maxHeartbeats 4800000 in
private theorem MaterialKernelPatch.RawSignedProgram.ordinary_reserve_from_germ
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (test : Tang → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:Tang),∀ g : Prop,g → test v g)
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  classical
  let nat := Native w hx
  let cot := Cot w hx
  let riesz := RieszAt w hx
  let k := μ w.1.2
  let u := L.u j w
  let v₀ := L.right j w
  obtain ⟨base,identified,openRows⟩ := L.ordinary_opening_of_schur w hw hx j schur
  let ref : Fin 96 → Y_at w hx := fun i => riesz (base i).val
  obtain ⟨X,V,entries⟩ := P.opening_gaussian_entries b hf w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)
  let T₀ := openingReadTable X v₀ ref
  let V₀ := openingReadTable (fun i => V i u) v₀ ref
  let pair := L.gaussianMatrices b P names normal basis w j
  have original (i : Fin 96) : (nat (riesz.symm (ref i))).val=
      P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hx (L.left j w i) := by
    rw [show riesz.symm (ref i)=(base i).val from riesz.symm_apply_apply _]
    have nativeRead := P.ordinary_native_tensor b w.1.1 w.1.2 hx imm (base i).val
    let held := fun t : (C_at w hx).ker => P.heldTensor b (mark₀ w)
      (P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx) t.val
    exact nativeRead.trans ((congrArg held (identified i)).trans
      (P.gaussianLeftTensor_eq_heldTensor b q a ha imm w.1.1 w.1.2 hx (L.left j w i)).symm)
  have pairEq : pair=P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx u v₀ (L.left j w) := by
    simp only [pair,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,dif_pos hx,u,v₀]
  have basisRead (ν : Fin 2) : T₀ (Pi.single ν 1)=pair.1 ν ∧ V₀ (Pi.single ν 1)=pair.2 ν := by
    rw [pairEq]
    constructor
    · refine ordinary_table_basis X v₀ ref ν _ ?_
      intro i t
      exact (entries i u (v₀ ν) (ref t)).1.trans (congrArg
        (fun Q => (basis w.1.2).coord i (originalStressTangent k.1.1 Q (cot (v₀ ν)))) (original t))
    · refine ordinary_table_basis (fun i => V i u) v₀ ref ν _ ?_
      intro i t
      exact (entries i u (v₀ ν) (ref t)).2.trans (congrArg
        (fun Q => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2
          (materialMarkColumn (n := n) (f := f) ord radius B k w.1.1) names (normal w.1.2)
          (P.gaussianNormalRead w.1.1 w.1.2 hx names (normal w.1.2) u (v₀ ν)) (basis w.1.2 i)) (original t))
  let e₂ : Fin 2 → Two := fun ν => Pi.single ν (1:ℝ)
  have high : (let T := columnsOfRealImag (T₀ (e₂ 0)) (T₀ (e₂ 1))
                let A := columnsOfRealImag (V₀ (e₂ 0)) (V₀ (e₂ 1))
                9≤((phaseRowGram T A).map Complex.re).rank ∧
                  ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms T A i v)) := by
    simpa only [e₂,(basisRead 0).1,(basisRead 1).1,(basisRead 0).2,(basisRead 1).2] using good
  obtain ⟨d₂,hd₂,a₀,c₀,c₁,ind,cross⟩ := elect_original_crossing_rows T₀ V₀ high
  let oriented : Fin 2 → Two := ![Pi.single 0 (1:ℝ),d₂]
  obtain ⟨ψ,r,l,center,centralL,opened⟩ := openRows a₀ c₀ c₁ ind
  let ξ (v : ℝ×ℝ) := u+(ψ v : Cov)
  let T (v : ℝ×ℝ) := openingReadTable X (r v) (l v)
  let Vel (v : ℝ×ℝ) := openingReadTable (fun i => V i (ξ v)) (r v) (l v)
  let rawTables (v : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2) (ξ v) (r v) (l v)
  have matrices (v : ℝ×ℝ) : T v=(rawTables v).1 ∧ Vel v=(rawTables v).2 := by
    constructor
    · refine ordinary_table_eq X (r v) (l v) _ ?_
      intro ν i t
      exact (entries i (ξ v) (r v ν) (l v t)).1
    · refine ordinary_table_eq (fun i => V i (ξ v)) (r v) (l v) _ ?_
      intro ν i t
      exact (entries i (ξ v) (r v ν) (l v t)).2
  have cent (t : ℝ) : ξ (0,t)=u ∧ r (0,t)=v₀ ∧
      l (0,t)=![∑ i,a₀ i • ref i,∑ i,(c₀+t • c₁) i • ref i] := by
    refine ⟨(center t).1,(center t).2,?_⟩
    exact center_pair_of_actual_stress base
      (leftAt (W_at w) (C_at w hx) u).subtype riesz nat nat.injective
      a₀ (c₀+t • c₁) (l (0,t)) (centralL t)
  have sm : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ ξ y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ ∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y := by
    filter_upwards [opened] with y hy
    exact ⟨contDiffAt_const.add ((Tang).subtypeL.contDiff.contDiffAt.comp y hy.1),hy.2.1,hy.2.2.1⟩

  let right (y : ℝ×ℝ) := (rightAt (W_at w) (C_at w hx) (ξ y)).map cot.toLinearMap
  let left (y : ℝ×ℝ) (i : Fin 2) := nat (riesz.symm (l y i))
  have smoothFrames : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ ψ y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
        (∀ i,cot (r y i)∈right y) ∧
          ∀ i η,originalPolarRow (n := n) (M := M) (sprayMark ord k).1 (cot (ξ y)) η (left y i).val=0 := by
    filter_upwards [opened] with y hy
    obtain ⟨sψ,sr,sl,_,_,_,hr,_,hl,_⟩ := hy
    exact ⟨sψ,sr,sl,hr,hl⟩
  obtain ⟨rr,gain,hrr,pg,low,frameBall,buy⟩ :=
    reserve_of_opened_frames X V ξ r l u v₀ ref a₀ c₀ c₁ ind cent sm oriented cross smoothFrames
  refine ⟨ψ,r,l,d₂,hd₂,center,a₀,c₀,c₁,rr,gain,ind,hrr,pg,low,⟨?_,frameBall⟩,?_⟩
  · intro t
    have eRef : ref = fun i => riesz ((AtStress w hx)
        ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))) :=
      funext fun i => congrArg riesz (identified i)
    exact (cent t).2.2.trans (congrArg (fun col : Fin 96 → Y_at w hx =>
      ![∑ i, a₀ i • col i, ∑ i, (c₀+t • c₁) i • col i]) eRef)
  refine reserve_of_table_identity T Vel rawTables oriented rr matrices buy ?_
  have remain := opening_test_near_zero u ψ (center 0).1
    opened.self_of_nhds.1.continuousAt test keep
  filter_upwards [opened,remain] with y hy hyTest
  intro nz
  obtain ⟨_,_,_,plane,gauge,positive,rights,rightAll,leftAll,sur,rank⟩ := hy
  exact hyTest _ ⟨plane,gauge,positive,rank nz,rights,rightAll,leftAll,sur⟩

private theorem MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_from_germ
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (test : Tang → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:Tang),∀ g : Prop,g → test v g)
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinarySpectrumWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  exact L.reserve_to_spectrum w hx j names (normal w.1.2) (basis w.1.2) test
    (L.ordinary_reserve_from_germ w hw hx j hf names normal basis schur test keep good)

theorem MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_of_winning_group
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinarySpectrumAt w hx j names (normal w.1.2) (basis w.1.2) := by
  exact L.ordinary_spectrum_from_germ w hw hx j hf names normal basis schur (fun _ g => g)
    (.of_forall fun _ _ h => h) good

/-- The same physical branch can be opened inside any specified neighborhood
of zero in its true angular slice. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_inside
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (U : Set Tang) (hU : U ∈ 𝓝 (0:Tang))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinarySpectrumWhere w hx j names (normal w.1.2) (basis w.1.2) (fun v g => v∈U ∧ g) := by
  exact L.ordinary_spectrum_from_germ w hw hx j hf names normal basis schur (fun v g => v∈U ∧ g)
    (by filter_upwards [hU] with v hv; exact fun _ hg => ⟨hv,hg⟩) good

theorem MaterialKernelPatch.RawSignedProgram.ordinary_reserve_inside
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (U : Set Tang) (hU : U ∈ 𝓝 (0:Tang))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) (fun v g => v∈U ∧ g) := by
  exact L.ordinary_reserve_from_germ w hw hx j hf names normal basis schur (fun v g => v∈U ∧ g)
    (by filter_upwards [hU] with v hv; exact fun _ hg => ⟨hv,hg⟩) good

/-- The actual weak component of the complete packet separates the whole
ordinary right space at this direction. -/
def MaterialKernelPatch.weakRightSeparated (P : Patch ord radius B μ) (b : Module.Basis (Fin n) ℝ Model)
    (p : Parameter) (x : ChartSpace)
    (hx : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (u : Cov) : Prop :=
  let s := ordinaryMark P p x
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  ∃ sur : Surjective (ordinaryCompression P b p x hx imm),
    Injective (fun v : rightAt (Forms b P s) (ordinaryCompression P b p x hx imm) u =>
      P.physicalWeakReading b p s hs imm sur u v)

private theorem MaterialKernelPatch.weakRightSeparated_of_basis
    (P : Patch ord radius B μ) (b : Module.Basis (Fin n) ℝ Model) (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (sur : Surjective (ordinaryCompression P b p x hx imm))
    (u : Cov) (r : Fin 2 → Cov)
    (rank : finrank ℝ (rightAt (Forms b P (ordinaryMark P p x)) (ordinaryCompression P b p x hx imm) u)=2)
    (right : ∀ i,r i∈rightAt (Forms b P (ordinaryMark P p x)) (ordinaryCompression P b p x hx imm) u)
    (ind : LinearIndependent ℝ (fun i => P.weakBasisValues b p x u (r i))) :
    P.weakRightSeparated b p x hx imm u := by
  classical
  let s := ordinaryMark P p x
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let cmp := ordinaryCompression P b p x hx imm
  let K := rightAt (Forms b P s) cmp u
  let evaluate : K →ₗ[ℝ] (Fin (finrank ℝ P.domain) → ℝ) := LinearMap.pi fun h =>
    ((P.cubicOperator b s (finBasis ℝ P.domain h) u).toLinearMap).comp K.subtype
  let pair : Fin 2 → K := fun i => ⟨r i,right i⟩
  let probe := weakBasisRead (finBasis ℝ P.domain) (cmp.comp (P.formEquiv b s hs).toLinearMap)
  refine ⟨sur,?_⟩
  exact injective_normal_pullback evaluate pair rank ind (weakReading (Forms b P s) cmp sur u)
    (P.normalCoord s imm).toLinearMap (P.normalCoord s imm).surjective probe
    (fun v => P.weakBasisValues_read b p x hx imm sur u v)

private theorem MaterialKernelPatch.RawSignedProgram.opened_weak_basis_germ
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (j : G)
    (ξ : ℝ×ℝ → Cov) (r : ℝ×ℝ → Fin 2 → Cov)
    (u₀ : ξ (0,0)=L.u j w) (r₀ : r (0,0)=L.right j w)
    (su : ContinuousAt ξ (0,0)) (sr : ∀ i,ContinuousAt (fun y => r y i) (0,0)) :
    ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),LinearIndependent ℝ
      (fun i : Fin 2 => P.weakBasisValues b w.1.1 w.1.2 (ξ y) (r y i)) := by
  have rows := (L.physical w hw).choose_spec
  refine independent_opening_pair_near
    (fun h : Fin (finrank ℝ P.domain) => P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h)) ξ r su sr
    (L.weakValues w) j rows.2.1 ?_
  intro i h
  rw [u₀,r₀]
  exact congrFun (rows.2.2.1 (j,i)).symm h

/-- At the first choice of ordinary centers the two weak readings of the
winning group separate the complete physical right space all along the
closed spectral interval. The mark, angular slice, and opened tensors
are those of the selected group. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_weak_reserve_inside
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (U : Set Tang) (hU : U ∈ 𝓝 (0:Tang))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) (fun v g =>
      v∈U ∧ g ∧ P.weakRightSeparated b w.1.1 w.1.2 hx imm (L.u j w+(v:Cov))) := by
  classical
  obtain ⟨ψ,r,l,d₂,dir,center,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,buy⟩ :=
    L.ordinary_reserve_inside w hw hx j hf names normal basis schur U hU good
  let ξ := fun v : ℝ×ℝ => L.u j w+(ψ v:Cov)
  have at₀ := rows.2 (0,0) (Metric.mem_ball_self pr)
  have su : ContinuousAt ξ (0,0) :=
    continuousAt_const.add ((Tang).subtypeL.continuous.continuousAt.comp at₀.1.continuousAt)
  have germ := L.opened_weak_basis_germ w hw j ξ r (center 0).1 (center 0).2 su
    (fun i => (at₀.2.1 i).continuousAt)
  have sur : Surjective (C_at w hx) := (L.physical w hw).choose_spec.2.2.2.2.choose
  refine ⟨ψ,r,l,d₂,dir,center,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,?_⟩
  refine reserve_map_germ buy ?_
  filter_upwards [germ] with y separated
  intro geom
  let cot := Cot w hx
  let K := rightAt (W_at w) (C_at w hx) (ξ y)
  have rank : finrank ℝ K=2 :=
    (K.equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.trans geom.2.2.2.2.1
  have right (i : Fin 2) : r y i∈K := by
    obtain ⟨v,hv,eq⟩ := geom.2.2.2.2.2.1 i
    exact (cot.injective eq) ▸ hv
  exact ⟨geom.1,geom.2,P.weakRightSeparated_of_basis b w.1.1 w.1.2 hx imm sur
    (ξ y) (r y) rank right separated⟩

end Program
end MaterialPatchProofs

section PhysicalMarks

private theorem ordinaryKeepWitness {I : Sort _} {test result : I → Prop}
    (picked : ∃ i, test i) (build : ∀ i, test i → result i) : ∃ i, result i := by
  obtain ⟨i,hi⟩ := picked
  exact ⟨i,build i hi⟩

private theorem ordinaryWinningMark {W J : Type*}
    {inside atMark : W → Prop} {wins result : W → J → Prop}
    (picked : ∃ w, inside w ∧ atMark w ∧ ∃ j, wins w j)
    (build : ∀ w, inside w → ∀ j, wins w j → result w j) :
    ∃ w j, inside w ∧ atMark w ∧ result w j := by
  obtain ⟨w,hw,hit,j,good⟩ := picked
  exact ⟨w,j,hw,hit,build w hw j good⟩

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {base : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {sign : ℝ}
local notation "At" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "Pick" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "OpAt" P:arg p:arg a:arg ha:arg => (P).cubicCompression b p (Pick P p a)
  ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance ordinaryMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- At a winning original unit mark, retain the physical chart and
stress identification when buying the ordinary spectrum. All Gaussian
rows and their angular continuation use the candidate that reached
this mark. -/
theorem OriginalGaussianUnitAt.ordinary_spectrum (y : At)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm base sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
      let s := Pick P base a
      let cmp := OpAt P base a ha
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane
            (Submodule.span ℝ (range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) piv) (P.cubicBeta s) (P.cubicMask s) n)
          (L : P.RawSignedProgram b base a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
          (w.1.val,w.2)∈L.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧
          L.ordinarySpectrumAt (w.1.val,w.2) w.1.property j Names
            (originalGaussianBasis (f := f) imm (μ w.1.val.2).1.1) (originalGaussianTangent b (μ w.1.val.2).1.1) := by
  refine ordinaryKeepWitness success (fun μ hμ => ?_)
  refine ordinaryKeepWitness hμ (fun P hP => ?_)
  refine ordinaryKeepWitness hP (fun a ha₀ => ?_)
  refine ordinaryKeepWitness ha₀ (fun ha h₁ => ?_)
  refine ordinaryKeepWitness h₁ (fun onto h₂ => ?_)
  refine ordinaryKeepWitness h₂ (fun τ h₃ => ?_)
  refine ordinaryKeepWitness h₃ (fun plane h₄ => ?_)
  refine ordinaryKeepWitness h₄ (fun piv h₅ => ?_)
  refine ⟨h₅.1,?_⟩
  refine ordinaryKeepWitness h₅.2 (fun F hF => ?_)
  refine ordinaryKeepWitness hF (fun L hL => ?_)
  refine ordinaryWinningMark hL ?_
  intro w mem j chosen
  let normal := fun x : ChartSpace => originalGaussianBasis (f := f) imm (μ x).1.1
  let coords := fun x : ChartSpace => originalGaussianTangent b (μ x).1.1
  exact L.ordinary_spectrum_of_winning_group (w.1.val,w.2) mem w.1.property j hf Names
    normal coords chosen.1 ⟨chosen.2.2.1,chosen.2.2.2.1⟩

end PhysicalMarks

#print axioms MaterialKernelPatch.ordinary_native_tensor
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_of_winning_group
#print axioms OriginalGaussianUnitAt.ordinary_spectrum
#print axioms MaterialKernelPatch.RawSignedProgram.reserve_to_spectrum
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_inside
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_reserve_inside
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_weak_reserve_inside

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
