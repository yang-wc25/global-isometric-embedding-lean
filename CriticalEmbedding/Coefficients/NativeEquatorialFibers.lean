import CriticalEmbedding.Coefficients.ProjectiveEquatorialIncidence
import CriticalEmbedding.Coefficients.NativePolynomialEndpoint

/-! # The projective root deformation for the original paid stress fiber

At a fixed material point and pulse the physical coefficient space is the
entire product of four-column spheres in the reference normal. The polynomial
space is finite in angle and has coefficients in the same normal and stress
spaces. The promoted incidence equation is the evaluation of these original
operators on the original kernel.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section Rank

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The coefficient operator of the height direction has range in
the nominated left line. Its four columns all lie on that same line. -/
theorem energyOperator_riesz (l : F) (r v : FourEnergy) :
    energyColumnOperator (heightRieszColumns l r) v=(inner ℝ r v) • l := by
  let B := (innerSL ℝ r).toLinearMap.smulRight l
  have hB : fourEnergyColumns B=heightRieszColumns l r := by
    apply PiLp.ext
    intro i
    change inner ℝ r (EuclideanSpace.basisFun (Fin 4) ℝ i) • l =
      inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) r • l
    rw [real_inner_comm]
  exact (congrArg (fun U : EnergyColumnSpace F => energyColumnOperator U v) hB.symm).trans (energyColumnOperator_apply B v)

/-- Physical rank at least three gives the required nonpolar condition
on every real angular and projective left mark. -/
theorem nonpolar_of_rank (l : F) (hl : l≠0) (r : FourEnergy) (B : FourEnergy →ₗ[ℝ] F)
    (rank : 3≤Module.finrank ℝ B.range) :
    fourEnergyColumns B-physicalAxis l r (fourEnergyColumns B)≠0 := by
  intro h
  have eq : fourEnergyColumns B=physicalAxis l r (fourEnergyColumns B) := sub_eq_zero.mp h
  let c := inner ℝ (heightRieszColumns l r) (fourEnergyColumns B)/inner ℝ (heightRieszColumns l r) (heightRieszColumns l r)
  have ray : fourEnergyColumns B=c • heightRieszColumns l r := eq.trans (lineMap_apply _ _)
  have sub : B.range≤Submodule.span ℝ {l} := by
    rintro _ ⟨v,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c*inner ℝ r v,?_⟩
    conv_rhs => rw [← energyColumnOperator_apply B v,ray]
    rw [map_smul,ContinuousLinearMap.smul_apply,energyOperator_riesz,smul_smul]
  have cap := Submodule.finrank_mono sub
  rw [finrank_span_singleton hl] at cap
  omega

end Rank

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)
local notation "Inc" => NonpolarIncidence (n := n) (E := Nrm x) (V := Old x) (J := J) z.oldRows K Rows c (fun _ => 1)

theorem original_sectionValue (a : Angles) (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x)
    (u : J → Old x →L[ℝ] Nrm x) (Q : Old x) :
    sectionValue z.oldRows Rows c a (fun i => fourEnergyColumns (B i)) u Q =
      originalFourierResidual D raw z sf ds x B a Q+angularPolynomialValue c u a Q := by
  simp only [sectionValue,energyColumnOperator_apply,originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply] <;> rfl

/-- A root with energy-one, rank-three physical coefficients lies on the
nonpolar incidence used by the deformation. No chart on the coefficient
sphere and no time-dependent matrix rank restriction is needed. -/
theorem original_root_admissible (a : Angles) (l : UnitLeft (Nrm x))
    (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x) (u : J → Old x →L[ℝ] Nrm x)
    (energy : ∀ i, columnEnergy (fun j : Fin 4 => B i (EuclideanSpace.single j 1))=1)
    (rank : ∀ i, 3≤Module.finrank ℝ (B i).range)
    (root : ∀ Q∈(Hold (x,a,s)).ker,
      inner ℝ (l:Nrm x) (originalFourierResidual D raw z sf ds x B a Q+angularPolynomialValue c u a Q)=0) :
    admissible z.oldRows K Rows c (fun _ => 1) (markOf z.oldRows a l,(fun i => fourEnergyColumns (B i)),u) := by
  constructor
  · intro i
    have he := energyColumn_norm_sq (B i)
    rw [energy i] at he
    exact ⟨by nlinarith [norm_nonneg (fourEnergyColumns (B i))],
      nonpolar_of_rank (l:Nrm x) (left_ne_zero l) _ (B i) (rank i)⟩
  · intro Q hQ
    apply (root_lift_iff z.oldRows Rows c a l _ u Q).mpr
    rw [original_sectionValue D raw z sf ds x c]
    exact root Q hQ

/-- The actual kernel, original four harmonics, unmodified masked
squares, and all finite angular coefficients furnish the equivalence. -/
def original_small_inclusion :
    ContinuousMap.HomotopyEquiv {j : Inc // Small z.oldRows K Rows c (fun _ => 1) j} Inc :=
  small_inclusion_equiv (n := n) (E := Nrm x) (V := Old x) (J := J) z.oldRows K Rows c (fun _ => 1)

theorem original_small_inclusion_over_mark (j : Inc) (τ : unitInterval) :
    (homotopy z.oldRows K Rows c (fun _ => 1) τ j).val.1=j.val.1 := rfl

/-- Materializing the larger endpoint's finite sample as genuine
coefficients on this one stress-normal fiber introduces no angular
dependence into any slow coefficient. -/
def sampledCoefficients (F : ∀ k : PaidMark n M lo hi, Old k.1 →L[ℝ] Nrm k.1)
    (t : Finset Angles) (i : t) : Old x →L[ℝ] Nrm x := F (x,i.val,s)

theorem sampledPolynomial_on_original (F : ∀ k : PaidMark n M lo hi, Old k.1 →L[ℝ] Nrm k.1)
    (t : Finset Angles) (c₁ : t → Freq →₀ ℂ) (a : Angles) (Q : (Hold (x,a,s)).ker) :
    angularPolynomialValue c₁ (sampledCoefficients x s F t) a Q =
      trial D raw z m ρ θ d ds δ C code ε f (polynomial D F t c₁) (x,a,s) Q := by
  change (∑ i : t,realPolynomial (c₁ i) a • sampledCoefficients x s F t i) Q.val =
    (Nrm x).orthogonalProjectionOnto (polynomial D F t c₁ (x,a,s) (originalProbes D.atlas x Q.val))
  simp only [polynomial,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  change realPolynomial (c₁ i) a • F (x,i.val,s) Q.val =
    realPolynomial (c₁ i) a • (Nrm x).orthogonalProjectionOnto
      (shadow D f F (x,i.val,s) (originalProbes D.atlas x Q.val))
  have shadowValue : shadow D f F (x,i.val,s) (originalProbes D.atlas x Q.val) =
      (F (x,i.val,s) Q.val : Amb) :=
    shadow_probes (I := I₀) D f F (x,i.val,s) Q.val
  rw [shadowValue,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem uniform_root_free_of_installed (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (endpoint : Installed b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)) :
    ∃ (t : Finset Angles) (c₁ : t → Freq →₀ ℂ) (u : ∀ x : M, Icc lo hi → t → Old x →L[ℝ] Nrm x),
      ∀ (x : M) (s : Icc lo hi) (a : Angles) (l : UnitLeft (Nrm x)), ∃ Q∈(Hold (x,a,s)).ker,
        inner ℝ (l:Nrm x) (originalFourierResidual D raw z sf ds x (fun _ => (seed.normalColumn x).toLinearMap) a Q+
          angularPolynomialValue c₁ (u x s) a Q)≠0 := by
  obtain ⟨F,_,t,c₁,«λ₀»,_,_,_,_,onto⟩ := endpoint
  let P := polynomial D F t c₁
  let u (x : M) (s : Icc lo hi) := sampledCoefficients x s F t
  refine ⟨t,c₁,(fun x s => «λ₀» • u x s),?_⟩
  intro x s a l
  let k : PaidMark n M lo hi := (x,a,s)
  obtain ⟨Q,hit⟩ := onto «λ₀» le_rfl k l.val
  have poly : angularPolynomialValue c₁ («λ₀» • u x s) a Q =
      «λ₀» • trial D raw z m ρ θ d ds δ C code ε f P k Q := by
    rw [← sampledPolynomial_on_original D raw z m ρ θ d ds δ C code ε x s F t c₁ a Q]
    simp only [angularPolynomialValue,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  refine ⟨Q.val,Q.property,?_⟩
  rw [poly]
  change inner ℝ l.val ((residual D raw z sf ds seed k).comp (Hold k).ker.subtypeL Q+
    «λ₀» • trial D raw z m ρ θ d ds δ C code ε f P k Q)≠0
  change residual D raw z sf ds seed k Q+«λ₀» • trial D raw z m ρ θ d ds δ C code ε f P k Q=l.val at hit
  rw [show (residual D raw z sf ds seed k).comp (Hold k).ker.subtypeL Q+
    «λ₀» • trial D raw z m ρ θ d ds δ C code ε f P k Q=l.val from hit]
  exact (real_inner_self_pos.mpr (left_ne_zero l)).ne'

/-- The actual enlarged endpoint has no marked root even in the entire
finite polynomial coefficient space used by the small inclusion.
The compression identities are proved on the same held stresses. -/
theorem installed_endpoint_root_free (b : Module.Basis (Fin n) ℝ E₀) (seed : UnitReferenceSeed (E := E₀) f)
    (endpoint : Installed b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)) :
    ∃ (t : Finset Angles) (c₁ : t → Freq →₀ ℂ) (u : t → Old x →L[ℝ] Nrm x),
      ∀ (a : Angles) (l : UnitLeft (Nrm x)), ∃ Q∈(Hold (x,a,s)).ker,
        inner ℝ (l:Nrm x) (originalFourierResidual D raw z sf ds x (fun _ => (seed.normalColumn x).toLinearMap) a Q+
          angularPolynomialValue c₁ u a Q)≠0 := by
  obtain ⟨t,c₁,u,works⟩ := uniform_root_free_of_installed D raw z m ρ sf θ d ds δ C code ε b seed endpoint
  exact ⟨t,c₁,u x s,works x s⟩

/-- One mainline coupling installs the endpoint and supplies a common finite
angular polynomial on every material and pulse fiber of the original held kernel. -/
theorem choose_mixed_endpoint_root_free (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 11≤n) (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf j)) (hsite : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds j))
    (hcut : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d j))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv I₀ 𝓘(ℝ,ReferenceAmbient n) f x))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code) (upper : ℝ) (hu : 0<upper) :
    ∃ e ∈ Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b g δ C code e mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code e mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code e mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code e mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed e ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) e ∧
      Installed b D raw z sf ds seed m ρ θ d δ C code e (lo := lo) (hi := hi) ∧
      ∃ (t : Finset Angles) (c₁ : t → Freq →₀ ℂ) (u : ∀ x : M, Icc lo hi → t → Old x →L[ℝ] Nrm x),
        ∀ (x : M) (s : Icc lo hi) (a : Angles) (l : UnitLeft (Nrm x)),
          ∃ Q∈(originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C e (x,a,s)).ker,
            inner ℝ (l:Nrm x) (originalFourierResidual D raw z sf ds x (fun _ => (seed.normalColumn x).toLinearMap) a Q+
              angularPolynomialValue c₁ (u x s) a Q)≠0 := by
  obtain ⟨e,he,κ,hκ,geometry,marks,mixed,kernel,endpoint⟩ := PolynomialEndpoint.choose_mixed_endpoint
    b D raw z sf ds seed m ρ θ d δ C code g hn hf hflag hsite hcut hfRef inj full upper hu
  exact ⟨e,he,κ,hκ,geometry,marks,mixed,kernel,endpoint,
    uniform_root_free_of_installed D raw z m ρ sf θ d ds δ C code e b seed endpoint⟩

#print axioms nonpolar_of_rank
#print axioms original_root_admissible
#print axioms original_small_inclusion
#print axioms installed_endpoint_root_free
#print axioms choose_mixed_endpoint_root_free

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

