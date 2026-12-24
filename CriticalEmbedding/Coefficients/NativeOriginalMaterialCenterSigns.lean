import CriticalEmbedding.Coefficients.NativeMovingSchurFiber

/-! Center evaluation and nearby strict sign preservation for moving ordinary
angular coordinates, aligned with the exact `NativeMovingSchurFiber` instances. -/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff BigOperators InnerProductSpace Topology
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup
attribute [local instance] NewBatch05.realAngleChartedSpace

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

private theorem center_of_eventually_prod3 {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {a : A} {b : B} {c : C} {Q : (A × B) × C → Prop}
    (h : ∀ᶠ y in 𝓝 ((a, b), c), Q y)
    {G : Prop} (hG : ∀ y : (A × B) × C, y = ((a, b), c) → Q y → G) :
    G :=
  hG ((a, b), c) rfl h.self_of_nhds

private theorem continuousAt_finset_sum_real {V Idx : Type*} [TopologicalSpace V] {x : V}
    (s : Finset Idx) (g : Idx → V → ℝ) (hg : ∀ i ∈ s, ContinuousAt (g i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | insert a s ha ih =>
      have h1 : ContinuousAt (g a) x := hg a (Finset.mem_insert_self a s)
      have h2 : ContinuousAt (fun y => ∑ i ∈ s, g i y) x :=
        ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hsum : (fun y => ∑ i ∈ insert a s, g i y) = (g a + fun y => ∑ i ∈ s, g i y) :=
        funext fun y => Finset.sum_insert ha
      rw [hsum]
      exact h1.add h2

private theorem bilin_eval_basis_sum {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (β : Module.Basis (Fin d) ℝ X) (BF : LinearMap.BilinForm ℝ X) (v : X) :
    ∑ i, ∑ j, β.coord i v * β.coord j v * BF (β i) (β j) = BF v v := by
  have hv : ∑ i, β.coord i v • β i = v := by
    simpa only [Module.Basis.coord_apply] using β.sum_repr v
  calc ∑ i, ∑ j, β.coord i v * β.coord j v * BF (β i) (β j)
      = ∑ i, β.coord i v * BF (β i) (∑ j, β.coord j v • β j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_assoc]
    _ = BF (∑ i, β.coord i v • β i) (∑ j, β.coord j v • β j) := by
          have hB : BF (∑ i, β.coord i v • β i) = ∑ i, BF (β.coord i v • β i) :=
            map_sum BF (fun i => β.coord i v • β i) Finset.univ
          rw [hB, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = BF v v := by rw [hv]

private theorem scalar_quad_continuousAt {V Z X Y : Type*}
    [TopologicalSpace V] [TopologicalSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {d k : ℕ} (β : Module.Basis (Fin d) ℝ X) (cγ : Fin k → Y →ₗ[ℝ] ℝ)
    {U : Set Z} (hU : IsOpen U) (F : Z → Fin d → Fin d → Fin k → ℝ)
    (hF : ∀ i j r, ContinuousOn (fun w => F w i j r) U)
    (proj : V → Z) (ξ : V → X) (σ : V → Y) (x : V)
    (hx : proj x ∈ U) (sproj : ContinuousAt proj x) (sξ : ContinuousAt ξ x) (sσ : ContinuousAt σ x)
    (sign : ℝ) :
    ContinuousAt (fun y => sign * ∑ r, cγ r (σ y) *
      ∑ i, ∑ j, β.coord i (ξ y) * β.coord j (ξ y) * F (proj y) i j r) x := by
  have hβ : ∀ i, ContinuousAt (fun y => β.coord i (ξ y)) x := fun i =>
    ((β.coord i).continuous_of_finiteDimensional.continuousAt).comp sξ
  have hγ : ∀ r, ContinuousAt (fun y => cγ r (σ y)) x := fun r =>
    ((cγ r).continuous_of_finiteDimensional.continuousAt).comp sσ
  have hF_cont : ∀ i j r, ContinuousAt (fun y => F (proj y) i j r) x := fun i j r =>
    ((hF i j r).continuousAt (hU.mem_nhds hx)).comp sproj
  exact continuousAt_const.mul (continuousAt_finset_sum_real Finset.univ _ fun r _ =>
    (hγ r).mul (continuousAt_finset_sum_real Finset.univ _ fun i _ =>
      continuousAt_finset_sum_real Finset.univ _ fun j _ =>
        ((hβ i).mul (hβ j)).mul (hF_cont i j r)))

section PatchCenterSigns
attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex
  cubicKernelCoordinatesEquiv materialRawDecode
  originalSquare Stress.referenceNormalSprayStressQuadratic
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "ChartParam" => (Parameter × ChartSpace)
local notation "MarkCmp" c:arg hc:arg im:arg => AtCompression c.1 c.2 hc im
local notation "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b c.1 c.2 hc im
local notation "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt c.1 c.2) (P.within_support (materialRawDecode (n := n) c.1,c.2) hc)
local notation "MarkForms" c:arg => Forms b P (MarkAt c.1 c.2)
local notation "Enc" c:arg h:arg im:arg => cubicKernelCoordinatesEquiv (MarkCmp c h im).ker
local notation "Sig" c:arg h:arg im:arg => CubicKernelCoordinates (MarkCmp c h im).ker

private theorem MaterialKernelPatch.nativeStressAtMark_sign_iff
    (p : ChartParam) (hp : p∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (Q : (MarkCmp p hp imm).ker) (v : Cov) (sign : ℝ) :
    0<sign*kernelForm (MarkForms p) (MarkCmp p hp imm) Q v v ↔
      0<sign*originalSquare (I := IM) (μ p.2).1.1 ((MarkCot p hp) v) ((MarkTensor p hp imm) Q).val := by
  let e := (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) hp imm).choose
  have hspec := (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) hp imm).choose_spec.2.2 (e Q) v sign
  have hsym : e.symm (e Q) = Q := e.symm_apply_apply Q
  exact (congrArg (fun q => 0 < sign * kernelForm (MarkForms p) (MarkCmp p hp imm) q v v) hsym).symm.to_iff.trans hspec

attribute [local irreducible] MaterialKernelPatch.nativeStressAtMark

theorem MaterialKernelPatch.original_moving_ordinary_center_values
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCmp c hc imm).ker) (sign : ℝ)
    (moving : P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign) :
    piv.read ξ=1 ∧ 0<sign*originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) ξ)
      ((MarkTensor c hc imm) σ).val := by
  refine Exists.elim moving fun θ hθ => ?_
  have f₀ : θ (c,0) = 0 := hθ.1.self_of_nhds
  refine center_of_eventually_prod3 hθ.2 fun y hy hAt => ?_
  rcases y with ⟨⟨p, k⟩, e⟩
  have hp : p = c := congrArg (fun z => z.1.1) hy
  have hk : k = 0 := congrArg (fun z => z.1.2) hy
  have he : e = (Enc c hc imm) σ := congrArg Prod.snd hy
  subst p
  subst k
  refine Exists.elim hAt fun h hx => ?_
  rcases hx with ⟨_, _, h1', _, h2'⟩
  have hξ : ξ + (θ (c,0) : Cov) = ξ :=
    (congrArg (fun z : piv.read.ker => ξ + (z : Cov)) f₀).trans (by rw [Submodule.coe_zero, add_zero])
  have hQ : P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 h imm ((Enc c hc imm).symm e) = σ :=
    (congrArg (fun t => P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 h imm ((Enc c hc imm).symm t)) he).trans
      ((congrArg (P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 h imm) ((Enc c hc imm).symm_apply_apply σ)).trans
        (P.varyingStressEquiv_self b c.1 c.2 hc imm σ))
  have h1 : piv.read ξ = 1 :=
    (congrArg piv.read hξ).symm.trans h1'
  dsimp only at h2'
  let q0 : (MarkCmp c h imm).ker :=
    P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 h imm ((Enc c hc imm).symm e)
  have hEq1 := congrArg (fun u : Cov =>
    0 < sign * originalSquare (I := IM) (sprayMark ord (μ c.2)).1 ((MarkCot c h) u) ((MarkTensor c h imm) q0).val) hξ
  have hEq2 := congrArg (fun q : (MarkCmp c h imm).ker =>
    0 < sign * originalSquare (I := IM) (sprayMark ord (μ c.2)).1 ((MarkCot c h) ξ) ((MarkTensor c h imm) q).val) hQ
  set_option backward.isDefEq.respectTransparency true in
  have h2_clean : 0 < sign * originalSquare (I := IM) (sprayMark ord (μ c.2)).1
      ((MarkCot c h) (ξ + (θ (c,0) : Cov))) ((MarkTensor c h imm) q0).val := h2'
  have h2_fin : 0 < sign * originalSquare (I := IM) (sprayMark ord (μ c.2)).1
      ((MarkCot c h) ξ) ((MarkTensor c h imm) σ).val :=
    Eq.mp hEq2 (Eq.mp hEq1 h2_clean)
  exact ⟨h1, h2_fin⟩

/-- Preserve the strict signed inequality for the actual stress represented
by arbitrary nearby coordinates in its own moving kernel. -/
theorem MaterialKernelPatch.ordinary_signed_square_near
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    {V : Type*} [TopologicalSpace V] (proj : V → ChartParam) (ξ : V → Cov) (σ : V → Sig c hc imm)
    (x : V) (hproj : proj x=c) (sproj : ContinuousAt proj x) (sξ : ContinuousAt ξ x) (sσ : ContinuousAt σ x)
    (sign : ℝ) (positive : 0<sign*originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) (ξ x))
      ((MarkTensor c hc imm) ((Enc c hc imm).symm (σ x))).val) :
    ∀ᶠ y : V in 𝓝 x,∃ h : proj y∈P.rawSource,
      let Q := P.varyingStressEquiv b c.1 c.2 hc (proj y).1 (proj y).2 h imm ((Enc c hc imm).symm (σ y))
      0<sign*originalSquare (I := IM) (μ (proj y).2).1.1 ((MarkCot (proj y) h) (ξ y))
        ((MarkTensor (proj y) h imm) Q).val := by
  let C₀ := MarkCmp c hc imm
  let β := normedFinBasis Cov
  let γ := normedKerFinBasis (MarkForms c) C₀
  have hdir := P.fixed_value_direction_eval_scalar b width spray c.1 c.2 hc imm hf hflag hsite
    (fun i => β i) (fun r => γ r)
  refine Exists.elim hdir fun F hF => ?_
  have hF_sm := hF.1
  have hF_read := hF.2.1
  let cγ (r : Fin _) : Sig c hc imm →ₗ[ℝ] ℝ := (γ.coord r).comp (Enc c hc imm).symm.toLinearMap
  let score (y : V) : ℝ :=
    sign * ∑ r, cγ r (σ y) *
      ∑ i, ∑ j, β.coord i (ξ y) * β.coord j (ξ y) * F (proj y) i j r
  have hval (p : ChartParam) (hp : p∈P.rawSource) (v : Cov) (σ' : Sig c hc imm) :
      (∑ r, cγ r σ' *
        ∑ i, ∑ j, β.coord i v * β.coord j v * F p i j r) =
      kernelForm (MarkForms p) (MarkCmp p hp imm)
        (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm ((Enc c hc imm).symm σ')) v v := by
    have hbil (r : Fin _) :
        ∑ i, ∑ j, β.coord i v * β.coord j v * F p i j r =
          (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm (γ r)).val.val v v := by
      have h1 : ∑ i, ∑ j, β.coord i v * β.coord j v * F p i j r =
          ∑ i, ∑ j, β.coord i v * β.coord j v *
            (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm (γ r)).val.val (β i) (β j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg (fun t => β.coord i v * β.coord j v * t) (hF_read p.1 p.2 hp i j r)
      exact h1.trans (bilin_eval_basis_sum β
        (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm (γ r)).val.val v)
    have hsum :
        ∑ r, cγ r σ' *
          ∑ i, ∑ j, β.coord i v * β.coord j v * F p i j r =
        ∑ r, γ.coord r ((Enc c hc imm).symm σ') *
          (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm (γ r)).val.val v v :=
      Finset.sum_congr rfl fun r _ => congrArg _ (hbil r)
    exact hsum.trans (P.varyingStressEquiv_eval_repr b c.1 c.2 hc p.1 p.2 hp imm γ v v ((Enc c hc imm).symm σ')).symm
  have spec (p : ChartParam) (hp : p∈P.rawSource) (v : Cov) (σ' : Sig c hc imm) :
      0 < sign * (∑ r, cγ r σ' *
        ∑ i, ∑ j, β.coord i v * β.coord j v * F p i j r) ↔
      0 < sign * originalSquare (I := IM) (μ p.2).1.1 ((MarkCot p hp) v)
        ((MarkTensor p hp imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
          ((Enc c hc imm).symm σ'))).val := by
    let Q := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm ((Enc c hc imm).symm σ')
    exact (congrArg (fun r : ℝ => 0 < sign * r) (hval p hp v σ')).to_iff.trans
      (P.nativeStressAtMark_sign_iff b p hp imm Q v sign)
  have inside : proj x∈P.rawSource :=
    Eq.mpr (congrArg (fun p : ChartParam => p∈P.rawSource) hproj) hc
  have atX : 0 < score x := by
    have hpos : 0 < sign * originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) (ξ x))
        ((MarkTensor c hc imm) (P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 hc imm ((Enc c hc imm).symm (σ x)))).val :=
      Eq.mpr (congrArg (fun q => 0 < sign * originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) (ξ x)) ((MarkTensor c hc imm) q).val)
        (P.varyingStressEquiv_self b c.1 c.2 hc imm ((Enc c hc imm).symm (σ x)))) positive
    have hscore : score x = sign * (∑ r, cγ r (σ x) *
        ∑ i, ∑ j, β.coord i (ξ x) * β.coord j (ξ x) * F c i j r) :=
      congrArg (fun p : ChartParam => sign * (∑ r, cγ r (σ x) *
        ∑ i, ∑ j, β.coord i (ξ x) * β.coord j (ξ x) * F p i j r)) hproj
    exact Eq.mpr (congrArg (fun r : ℝ => 0 < r) hscore) ((spec c hc (ξ x) (σ x)).mpr hpos)
  have sc : ContinuousAt score x :=
    scalar_quad_continuousAt β cγ P.raw_submersion.1 F
      (fun i j r => (hF_sm i j r).continuousOn) proj ξ σ x inside sproj sξ sσ sign
  exact ((sproj.eventually (P.raw_submersion.1.mem_nhds inside)).and
    (sc.eventually (Ioi_mem_nhds atX))).mono fun y hy =>
      ⟨hy.1, (spec (proj y) hy.1 (ξ y) (σ y)).mp hy.2⟩

end PatchCenterSigns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
