import CriticalEmbedding.Coefficients.NativeMovingDirectionCorank

/-! # Two independent radial readings on one moving material kernel

The two projective directions vary together with their material point.
The original rotations vary only the kernel graph when differentiating the
two diagonal evaluations. At a zero, its full derivative onto two rows on
the original kernel supplies exactly twice the kernel dimension.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section TwoDirections
open Submodule

variable {K H Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- At a zero, subtract the graph component of a lift through the full
evaluation. The remaining vertical variation realizes the same reading. -/
theorem materialGraphVertical_surjective_at_zero (F : (K×H) →L[ℝ] Y) (g : K →L[ℝ] H)
    (full : Surjective F) (zero : materialGraphEvaluation F g=0) :
    Surjective (materialGraphVertical F) := by
  obtain ⟨s,rs⟩ := F.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr full)
  intro A
  let R := ((ContinuousLinearMap.fst ℝ K H).comp s.toContinuousLinearMap).comp A
  let V := ((ContinuousLinearMap.snd ℝ K H).comp s.toContinuousLinearMap).comp A - g.comp R
  refine ⟨V,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have split : (0,V x) + (R x,g (R x)) = s (A x) := by
    apply Prod.ext
    · change 0 + (s (A x)).1 = (s (A x)).1
      exact zero_add _
    · change ((s (A x)).2 - g (R x)) + g (R x) = (s (A x)).2
      exact sub_add_cancel _ _
  have vanish : F (R x,g (R x)) = 0 := DFunLike.congr_fun zero (R x)
  change F (0,V x) = A x
  calc
    F (0,V x) = F (0,V x) + F (R x,g (R x)) := by rw [vanish,add_zero]
    _ = F ((0,V x) + (R x,g (R x))) := (map_add F _ _).symm
    _ = F (s (A x)) := congrArg F split
    _ = A x := LinearMap.congr_fun rs (A x)

private theorem radialGraphSmooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set A) (F : A → (K × H) →L[ℝ] Y) (g : A → K →L[ℝ] H)
    (sF : ContDiffOn ℝ ∞ F U) (sg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun t => materialGraphEvaluation (F t) (g t)) U := by
  let i₁ := ContinuousLinearMap.inl ℝ K H
  let i₂ := ContinuousLinearMap.inr ℝ K H
  have graph : (fun t => (ContinuousLinearMap.id ℝ K).prod (g t)) =
      (fun t => i₁ + i₂.comp (g t)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have smooth : ContDiffOn ℝ ∞ (fun t => (ContinuousLinearMap.id ℝ K).prod (g t)) U := by
    rw [graph]
    exact contDiffOn_const.add (contDiffOn_const.clm_comp sg)
  exact sF.clm_comp smooth

/-- Restrict the differential to the raw variables. All material data
then remain fixed, so the derivative factors through the vertical map. -/
private theorem radialGraphDerivativeOnto {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : B → (K × H) →L[ℝ] Y) (g : A × B → K →L[ℝ] H) (z : A × B)
    (sg : DifferentiableAt ℝ g z)
    (smooth : DifferentiableAt ℝ (fun t => materialGraphEvaluation (F t.2) (g t)) z)
    (epi : Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (full : Surjective (F z.2)) (zero : materialGraphEvaluation (F z.2) (g z) = 0) :
    Surjective (fderiv ℝ (fun t => materialGraphEvaluation (F t.2) (g t)) z) := by
  let read (t : A × B) := materialGraphEvaluation (F t.2) (g t)
  let embed : A → A × B := fun q => (q,z.2)
  let insert : A →L[ℝ] (A × B) := (ContinuousLinearMap.id ℝ A).prod 0
  let slope := g ∘ embed
  let L := fderiv ℝ slope z.1
  let V := materialGraphVertical (F z.2)
  have di : HasFDerivAt embed insert z.1 :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have dg : HasFDerivAt g (fderiv ℝ g z) (embed z.1) := sg.hasFDerivAt
  have dSlope : HasFDerivAt (g ∘ embed) ((fderiv ℝ g z).comp insert) z.1 :=
    dg.comp z.1 di
  have ds : HasFDerivAt slope L z.1 := dSlope.differentiableAt.hasFDerivAt
  have dv : HasFDerivAt (V ∘ slope) (V.comp L) z.1 := V.hasFDerivAt.comp z.1 ds
  have affine : read ∘ embed =
      (fun q => materialGraphEvaluation (F z.2) 0 + V (slope q)) := by
    funext q
    apply ContinuousLinearMap.ext
    intro k
    change F z.2 (k,slope q k) = F z.2 (k,0) + F z.2 (0,slope q k)
    rw [← map_add]
    simp
  have dr : HasFDerivAt (read ∘ embed) (V.comp L) z.1 := by
    rw [affine]
    exact dv.const_add (materialGraphEvaluation (F z.2) 0)
  have dRead : HasFDerivAt read (fderiv ℝ read z) (embed z.1) := smooth.hasFDerivAt
  have restricted : HasFDerivAt (read ∘ embed) ((fderiv ℝ read z).comp insert) z.1 :=
    dRead.comp z.1 di
  have eq : (fderiv ℝ read z).comp insert = V.comp L :=
    restricted.fderiv.symm.trans dr.fderiv
  have onto : Surjective (V.comp L) :=
    (materialGraphVertical_surjective_at_zero (F z.2) (g z) full zero).comp epi
  intro T
  obtain ⟨q,hq⟩ := onto T
  exact ⟨insert q,(DFunLike.congr_fun eq q).trans hq⟩

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {p d : ℕ}

local notation "Q" => RealChartSpace p
local notation "Dirs" => (Fin 2 → X)
local notation "Src" => Q × (Z × Dirs)

theorem ae_radial_pair_fiber (U : Set Src) (oU : IsOpen U)
    (F : Z × Dirs → (K×H) →L[ℝ] Y) (sF : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U)
    (g : Src → K →L[ℝ] H) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (fee : finrank ℝ Z+2*finrank ℝ X<finrank ℝ K*finrank ℝ Y+2*d) :
    ∀ᵐ q : Q,∀ (V : Set (Fin 2 → RealChartSpace d)) (φ : (Fin 2 → RealChartSpace d) → Dirs)
      (z : Fin 2 → RealChartSpace d),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ s : Z,(q,s,φ w)∈U → Surjective (F (s,φ w)) →
        materialGraphEvaluation (F (s,φ w)) (g (q,s,φ w))≠0 := by
  let read (z : Src) := materialGraphEvaluation (F z.2) (g z)
  let bad := {z∈U | read z=0 ∧ Surjective (F z.2)}
  let project (z : Src) := (z.1,z.2.2)
  have smoothProject : ContDiff ℝ ∞ project := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have smooth : ContDiffOn ℝ ∞ read U := radialGraphSmooth U (fun z : Src => F z.2) g sF sg
  have rank (z : Src) (hz : z∈bad) :
      finrank ℝ (K →L[ℝ] Y) ≤ finrank ℝ (fderiv ℝ read z).range := by
    have sur : Surjective (fderiv ℝ read z) :=
      radialGraphDerivativeOnto F g z
        ((sg.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp))
        ((smooth.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp))
        (epi z hz.1) hz.2.2 hz.2.1
    rw [LinearMap.range_eq_top.mpr sur,finrank_top]
  obtain ⟨I,m,O,γ,cI,charts,cover⟩ := projected_zero_set_rank_countable_charts U oU read smooth bad
    (fun _ hz => ⟨hz.1,hz.2.1⟩) (finrank ℝ (K →L[ℝ] Y)) rank project smoothProject.contDiffOn
  letI : Countable I := cI.to_subtype
  have dimRows : finrank ℝ (K →L[ℝ] Y)=finrank ℝ K*finrank ℝ Y := by
    let e : (K →ₗ[ℝ] Y) ≃ₗ[ℝ] (K →L[ℝ] Y) := LinearMap.toContinuousLinearMap
    rw [←e.finrank_eq,Module.finrank_linearMap]
  have dimSrc : finrank ℝ Src=p+(finrank ℝ Z+2*finrank ℝ X) := by
    simp [RealChartSpace,Module.finrank_prod,Module.finrank_pi_fintype,two_mul]
  have dimPair : finrank ℝ (Fin 2 → RealChartSpace d) = 2*d := by
    simp [RealChartSpace,Module.finrank_pi_fintype,two_mul]
  have price (i : I) : m i < p + finrank ℝ (Fin 2 → RealChartSpace d) := by
    have budget : m i + finrank ℝ (K →L[ℝ] Y) ≤ finrank ℝ Src := (charts i).2.2
    rw [dimRows,dimSrc] at budget
    rw [dimPair]
    omega
  have election := ae_joint_fibers_avoid_immersed_patches (p := p) (T := Fin 2 → RealChartSpace d) m O
    (fun i t => (γ i t).1) (fun i t => (γ i t).2) price
    (fun i => (charts i).2.1.fst.differentiableOn (by simp)) (fun i => (charts i).2.1.snd.differentiableOn (by simp))
  filter_upwards [election] with q keep
  intro V φ z hV hz ana imm
  obtain ⟨w,hw,out⟩ := keep V φ z hV hz ana imm
  refine ⟨w,hw,?_⟩
  intro s hu ontoF zero
  have inside : project (q,s,φ w)∈project '' bad := ⟨(q,s,φ w),⟨hu,zero,ontoF⟩,rfl⟩
  obtain ⟨i,t,ht,eq⟩ := mem_iUnion.mp (cover inside)
  exact out i t ht (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end TwoDirections

private theorem radialFirstDerivative {A B C E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : A × B → C × E) (q : A) (z : B) (sm : ContDiffAt ℝ ∞ F (q,z))
    (onto : Surjective (fderiv ℝ (fun u => F (u,z)) q)) :
    Surjective (fderiv ℝ (fun u => (F (u,z)).1) q) := by
  let read := fun u : A => F (u,z)
  have hd : DifferentiableAt ℝ read q := (sm.differentiableAt (by simp)).comp q
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q z).differentiableAt
  let fst := ContinuousLinearMap.fst ℝ C E
  change Surjective (fderiv ℝ (fst ∘ read) q)
  rw [(fst.hasFDerivAt.comp q hd.hasFDerivAt).fderiv]
  exact (show Surjective fst from fun x => ⟨(x,0),rfl⟩).comp onto

private def packRadialValues {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] :
    (Fin 2 → T →L[ℝ] ℝ) →L[ℝ] (T →L[ℝ] (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.pi
      map_add' := fun x y => by ext t i; rfl
      map_smul' := fun a x => by ext t i; rfl }

set_option synthInstance.maxSize 4096 in
/-- Evaluate a single slot with an arbitrary normed codomain. -/
private theorem smoothRadialSlot {A T X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set A) (coeff : A → T →L[ℝ] (X →L[ℝ] Y)) (dir : A → X)
    (hf : ContDiffOn ℝ ∞ coeff U) (hd : ContDiffOn ℝ ∞ dir U) :
    ContDiffOn ℝ ∞ (fun z => (ContinuousLinearMap.apply ℝ Y (dir z)).comp (coeff z)) U := by
  let ev : X →L[ℝ] ((X →L[ℝ] Y) →L[ℝ] Y) := ContinuousLinearMap.apply ℝ Y
  exact (ev.contDiff.comp_contDiffOn hd).clm_comp hf

set_option synthInstance.maxSize 4096 in
/-- Evaluate the two diagonal readings before specializing to the
material chart and its chosen graph splitting. -/
private def radialFrameEval {T W X Y : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (frame : W →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) (dir : Fin 2 → X)
    (split : T →L[ℝ] W) (pack : (Fin 2 → ℝ) →L[ℝ] Y) : T →L[ℝ] Y :=
  pack.comp (ContinuousLinearMap.pi (fun i : Fin 2 =>
    (ContinuousLinearMap.apply ℝ ℝ (dir i)).comp
      ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (dir i)).comp
        (frame.comp split))))

set_option synthInstance.maxSize 4096 in
/-- Assemble the two diagonal evaluations using a fixed splitting of
the source. Only the frame and the two directions move. -/
private theorem radialFrameSmooth {A T W X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set A) (frame : A → W →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) (dir : A → Fin 2 → X)
    (split : T →L[ℝ] W) (pack : (Fin 2 → ℝ) →L[ℝ] Y)
    (hf : ContDiffOn ℝ ∞ frame U) (hd : ContDiffOn ℝ ∞ dir U) :
    ContDiffOn ℝ ∞ (fun z => radialFrameEval (T := T) (W := W) (X := X) (Y := Y)
      (frame z) (dir z) split pack) U := by
  let first (z : A) (i : Fin 2) :=
    (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (dir z i)).comp ((frame z).comp split)
  let rows (z : A) (i : Fin 2) :=
    (ContinuousLinearMap.apply ℝ ℝ (dir z i)).comp (first z i)
  have hs : ContDiffOn ℝ ∞ (fun _ : A => split) U := contDiffOn_const
  have hp : ContDiffOn ℝ ∞ (fun _ : A => pack) U := contDiffOn_const
  have sm : ContDiffOn ℝ ∞ rows U := by
    apply contDiffOn_pi.mpr
    intro i
    have d : ContDiffOn ℝ ∞ (fun z => dir z i) U :=
      (ContinuousLinearMap.proj i : (Fin 2 → X) →L[ℝ] X).contDiff.comp_contDiffOn hd
    have h₁ : ContDiffOn ℝ ∞ (fun z => first z i) U :=
      smoothRadialSlot (Y := X →L[ℝ] ℝ) U (fun z => (frame z).comp split)
        (fun z => dir z i) (hf.clm_comp hs) d
    exact smoothRadialSlot (Y := ℝ) U (fun z => first z i) (fun z => dir z i) h₁ d
  exact hp.clm_comp ((packRadialValues (T := T)).contDiff.comp_contDiffOn sm)

private theorem independent_radial_values {T : Type*} [AddCommGroup T] [Module ℝ T]
    (α : Fin 2 → Module.Dual ℝ T) (hi : LinearIndependent ℝ α) (y : Fin 2 → ℝ) :
    ∃ w : T,∀ i,α i w=y i := by
  have hf : LinearIndependent ℝ (fun i t => α i t) :=
    hi.map' (LinearMap.ltoFun ℝ T ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf
  change Submodule.span ℝ ((LinearMap.pi α).range : Set (Fin 2 → ℝ)) = ⊤ at h
  have onto : Surjective (LinearMap.pi α) :=
    LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using h)
  obtain ⟨w,hw⟩ := onto y
  exact ⟨w,fun i => congrFun hw i⟩

private theorem radialValuesOnGraph {K H Y T : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup T] [Module ℝ T]
    (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) (e : (Fin 2 → ℝ) ≃L[ℝ] Y)
    (v : K × H → T) (onto : Surjective v) (α : Fin 2 → Module.Dual ℝ T)
    (hi : LinearIndependent ℝ α) (rows : ∀ x i, e.symm (F x) i = α i (v x))
    (zero : ∀ k i, α i (v (k,g k)) = 0) :
    Surjective F ∧ materialGraphEvaluation F g = 0 := by
  constructor
  · intro y
    obtain ⟨t,ht⟩ := independent_radial_values α hi (e.symm y)
    obtain ⟨x,hx⟩ := onto t
    refine ⟨x,e.symm.injective (funext fun i => ?_)⟩
    exact (rows x i).trans ((congrArg (α i) hx).trans (ht i))
  · apply ContinuousLinearMap.ext
    intro k
    apply e.symm.injective
    funext i
    exact (rows (k,g k) i).trans ((zero k i).trans (congrFun e.symm.map_zero i).symm)

private theorem radialDimensionPrice {n d m k r l : ℕ}
    (fee : n+1+n/20 < 2*d) (cov : m = n) (ker : k = n) (mark : r = n+1+n/20) (out : l = 2) :
    r+2*m < k*l+2*d := by
  rw [cov,ker,mark,out]
  omega

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle Manifold


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => MaterialKernelPatch.compression P (MaterialKernelPatch.center P)
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "PairOut" => EuclideanSpace ℝ (Fin 2)
local notation "Host" => (ChartSpace × (Fin 2 → Cov))
private def radialPairEquiv : (Fin 2 → ℝ) ≃L[ℝ] PairOut :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance radialFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance radialFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance radialOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance radialOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option synthInstance.maxSize 4096 in
def MaterialKernelPatch.radialFull (s : Host) : (ModelKer P × (ModelKer P)ᗮ) →L[ℝ] PairOut :=
  radialFrameEval (T := ModelKer P × (ModelKer P)ᗮ) (W := ↥P.domain) (X := Cov) (Y := PairOut)
    (P.cubicOperator b (s.1,0)) s.2 (Split P).toContinuousLinearMap radialPairEquiv.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option synthInstance.maxSize 4096 in
private theorem MaterialKernelPatch.radial_incidence_at (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (u : Fin 2 → Cov) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    LinearIndependent ℝ (fun i => materialDirectionReading W (u i) (u i)) →
      (∀ i,u i∈rightAt W C₀ (u i)) →
      Surjective (P.radialFull b (s.1,u)) ∧
        materialGraphEvaluation (P.radialFull b (s.1,u)) (P.rawRead (q,s.1)).1=0 := by
  intro W hs C₀ li radial
  let split := Split P
  let forms := P.formEquiv b s hs
  let read := P.radialFull b (s.1,u)
  let scores := fun i => materialDirectionReading W (u i) (u i)
  let slope := (P.rawRead (q,s.1)).1
  have rows (k : ModelKer P × (ModelKer P)ᗮ) (i : Fin 2) :
      radialPairEquiv.symm (read k) i = scores i (forms (split k)) := by
    let values := fun j => scores j (forms (split k))
    have encoded : read k = radialPairEquiv values := rfl
    exact congrFun ((congrArg radialPairEquiv.symm encoded).trans
      (radialPairEquiv.symm_apply_apply values)) i
  refine radialValuesOnGraph (T := ↥W) read slope radialPairEquiv (fun x => forms (split x))
    (forms.surjective.comp split.surjective) scores li rows ?_
  intro k i
  let G := supportedKernelParametrization (BaseOp P) P.center_onto
    (P.compression (materialRawDecode (n := n) q,s.1))
  have graph : G.range.map forms.toLinearMap = C₀.ker :=
    (P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2).trans
      (P.cubicCompression_ker b q s hs imm).symm
  have member : forms (split (k,slope k)) ∈ G.range.map forms.toLinearMap :=
    ⟨G k,⟨k,rfl⟩,rfl⟩
  let Q : C₀.ker := ⟨forms (split (k,slope k)),graph.le member⟩
  have hz : pencilAt W C₀ (u i) (u i) = 0 := radial i
  exact DFunLike.congr_fun hz Q

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- Two independently detected diagonal readings cannot both vanish
on every point of a post-elected immersed two-direction patch. Every
material point is tested over the same selected raw parameter. -/
theorem MaterialKernelPatch.ae_original_radial_pairs (d₀ : ℕ) (fee : n+1+n/20<2*d₀)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (V : Set (Fin 2 → RealChartSpace d₀)) (φ : (Fin 2 → RealChartSpace d₀) → Fin 2 → Cov)
      (z : Fin 2 → RealChartSpace d₀),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource),
        let W := Forms b P s
        let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
        let C₀ := P.cubicCompression b q s hs imm
        LinearIndependent ℝ (fun i => materialDirectionReading W (φ w i) (φ w i)) →
          ¬∀ i,φ w i∈rightAt W C₀ (φ w i) := by
  let proj (z : Parameter × Host) := (z.1,z.2.1)
  let U := proj ⁻¹' P.rawSource
  let sl (z : Parameter × Host) := (P.rawRead (proj z)).1
  have pr : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have op := P.raw_submersion.1
  have sRead := P.raw_submersion.2.1
  have epi := P.raw_submersion.2.2
  have slSm : ContDiffOn ℝ ∞ sl U := (sRead.comp pr.contDiffOn (fun _ h => h)).fst
  have slEpi (z : Parameter × Host) (hz : z∈U) :
      Surjective (fderiv ℝ (fun q => sl (q,z.2)) z.1) := by
    exact radialFirstDerivative P.rawRead z.1 z.2.1
      (sRead.contDiffAt (op.mem_nhds hz)) (epi (proj z) hz)
  let toPoint (z : Parameter×Host) : Point P := (z.2.1,0)
  have into : MapsTo toPoint U (P.support ×ˢ univ) := fun z hz =>
    ⟨P.within_support (materialRawDecode (n := n) z.1,z.2.1) hz,mem_univ _⟩
  have smPoint : ContDiff ℝ ∞ toPoint := (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have frame := (P.cubic_inputs b hf hflag hsite).2.1.comp smPoint.contDiffOn into
  have fullSm : ContDiffOn ℝ ∞ (fun z : Parameter × Host => P.radialFull b z.2) U :=
    radialFrameSmooth (A := Parameter × Host) (T := ModelKer P × (ModelKer P)ᗮ)
      (W := ↥P.domain) (X := Cov) (Y := PairOut)
      U (fun z => P.cubicOperator b (toPoint z)) (fun z => z.2.2)
      (Split P).toContinuousLinearMap radialPairEquiv.toContinuousLinearMap frame
      (contDiff_snd.comp contDiff_snd).contDiffOn
  have dims := P.cubic_dimensions b g geom (P.center.2,0)
    (P.within_support P.center P.mem_source) (imm _)
  have dimY : finrank ℝ PairOut=2 := by simp
  have cost : finrank ℝ ChartSpace+2*finrank ℝ Cov<finrank ℝ (ModelKer P)*finrank ℝ PairOut+2*d₀ :=
    radialDimensionPrice fee dims.1 dims.2.2.2.1 dims.2.2.2.2.2 dimY
  have event := ae_radial_pair_fiber (p := Module.finrank ℝ Raw) (d := d₀) U
    (op.preimage pr.continuous) (P.radialFull b) fullSm sl slSm slEpi cost
  filter_upwards [event] with q good
  intro V φ z hopen hz sm hi
  refine Exists.elim (good V φ z hopen hz sm hi) ?_
  intro w hw
  refine ⟨w,hw.1,?_⟩
  intro s hq W hs C₀ independent all
  have hit := P.radial_incidence_at b q s hq imm (φ w) independent all
  exact hw.2 s.1 hq hit.1 hit.2

end MaterialPatchProofs

#print axioms materialGraphVertical_surjective_at_zero
#print axioms ae_radial_pair_fiber
#print axioms MaterialKernelPatch.radialFull
#print axioms MaterialKernelPatch.ae_original_radial_pairs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
