import CriticalEmbedding.Coefficients.EnergyPatchCostalkNaturality
import CriticalEmbedding.Coefficients.NativeEnergySliceCostalk

/-! Direct comparison with the costalk of the retained physical
parameter pair. Both original tangent charts map into the same
sphere product and the inclusion of the open exceptional complement
is inverted only on actual integral costalks. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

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

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => z.oldRows
local notation "compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c
local notation "good" a => {p : EnergyTangentProduct (a : Sphere).val × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a : Sphere).val p.1) p.2 α)}
local notation "except" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (q.1.val,q.2)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c

variable (a : Sphere) (p : EnergyTangentProduct a.val × Pol) (q : remaining) (eq : hemi a p=q.val)

theorem chart_to_physical_germ :
    ∃ g : Germ (good a) ambientGood p q.val,g.f=(hemi a) ∧ ∀ k,Bijective (g.push k) := by
  have rank := (not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R q.val.1 q.val.2 q.property).1
  have here : allFourRankThree (energyHemisphereFamily R a.val p.1) := by
    change allFourRankThree ((hemi a) p).1.val
    rwa [eq]
  have near : ∀ᶠ t : EnergyTangentProduct a.val × Pol in 𝓝 p,allFourRankThree (energyHemisphereFamily R a.val t.1) :=
    ((energyHemisphere_smooth R hR a.val).continuous.comp continuous_fst).continuousAt
      ((isOpen_allFourRankThree n).mem_nhds here)
  have agree : ∀ᶠ t in 𝓝 p,t∈good a ↔ (hemi a) t∈ambientGood := by
    filter_upwards [near] with t ht
    change (∀ α,Surjective (compression (energyHemisphereFamily R a.val t.1) t.2 α)) ↔
      allFourRankThree (energyHemisphereFamily R a.val t.1) ∧ _
    exact ⟨fun h => ⟨ht,h⟩,And.right⟩
  obtain ⟨g,_,acts,_,iso,_⟩ := chart_germs (hemi a) (show p∈(hemi a).source from ⟨mem_univ _,mem_univ _⟩) eq agree
  exact ⟨g,acts,iso⟩

local notation "chG" => chart_to_physical_germ D raw z m ρ sf θ d ds δ C code ε x s c R hR a p q eq

def physicalChart (k : ℕ) : costalk (good a) p k ≃+ costalk ambientGood q.val k :=
  AddEquiv.ofBijective ((chG).choose.push k) ((chG).choose_spec.2 k)

variable (opened : IsOpen remaining)

def retainedChart (k : ℕ) : costalk (good a) p k ≃+ costalk trueGood q k :=
  (physicalChart D raw z m ρ sf θ d ds δ C code ε x s c R hR a p q eq k).trans
    (AddEquiv.ofBijective ((retainedInclusion remaining ambientGood q).push k)
      (retained_bijective remaining ambientGood q (opened.mem_nhds q.property) k)).symm

section Overlap

variable (a₁ a₂ : Sphere)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "changeG" => energyCostalkChange D raw z m ρ sf θ d ds δ C code ε x s c R hR a₁ a₂
local notation "pc" a p e => physicalChart D raw z m ρ sf θ d ds δ C code ε x s c R hR a p q e
local notation "rc" a p e => retainedChart D raw z m ρ sf θ d ds δ C code ε x s c R hR a p q e opened

theorem chart_change_same_point (y : EnergyTangentProduct a₁.val × Pol) (hy : y∈dom) :
    (hemi a₂) (φ y)=(hemi a₁) y :=
  Prod.ext (Subtype.ext (hemisphereChange_same R hR a₁ a₂ hy)) rfl

theorem retained_chart_change (y : EnergyTangentProduct a₁.val × Pol) (hy : y∈dom)
    (e₁ : (hemi a₁) y=q.val) (e₂ : (hemi a₂) (φ y)=q.val) (k : ℕ) (v : costalk (good a₁) y k) :
    rc a₂ (φ y) e₂ k ((changeG y hy).push k v)=rc a₁ y e₁ k v := by
  let L := chart_to_physical_germ D raw z m ρ sf θ d ds δ C code ε x s c R hR a₁ y q e₁
  let R' := chart_to_physical_germ D raw z m ρ sf θ d ds δ C code ε x s c R hR a₂ (φ y) q e₂
  let h := changeG y hy
  have same : (h.trans R'.choose).f =ᶠ[𝓝 y] L.choose.f := by
    filter_upwards [(polynomialOverlap_open R hR a₁ a₂).mem_nhds hy] with w hw
    change R'.choose.f (φ w)=L.choose.f w
    rw [R'.choose_spec.1,L.choose_spec.1]
    exact chart_change_same_point (J := J) (x := x) R hR a₁ a₂ w hw
  have corr := ((h.push_trans R'.choose k v).symm).trans ((h.trans R'.choose).equal_on L.choose same k v)
  let inv := (AddEquiv.ofBijective ((retainedInclusion remaining ambientGood q).push k)
    (retained_bijective remaining ambientGood q (opened.mem_nhds q.property) k)).symm
  exact congrArg inv corr

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)

local notation "patch" a u => EnergyOrientationPatch D raw z m ρ sf θ d ds δ C code ε x s c b R a u
local notation "coef" a u => EnergyOrientationPatch.coefficient D raw z m ρ sf θ d ds δ C code ε x s c b R a u hf hs
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))

/-- The mark has one value in the original retained parameter costalk,
for all sphere center, mark basis, pivot, and held frame choices. -/
theorem retained_marked_coefficient_same (u₁ u₂ : Pol) (H : patch a₁ u₁) (J₀ : patch a₂ u₂)
    (y : EnergyTangentProduct a₁.val × Pol) (hy : y∈dom) (h₁ : y∈H.domain) (h₂ : φ y∈J₀.domain)
    (at₁ : (hemi a₁) y=q.val) (at₂ : (hemi a₂) (φ y)=q.val)
    (μ : Mk) (hit : atMark (energyHemisphereFamily R a₁.val y.1) y.2 μ) :
    let hit' := hemisphere_hit D raw z m ρ sf θ d ds δ C code ε x s c R hR a₁ a₂ y hy μ hit
    ∃ (bad : y∉good a₁) (bad' : φ y∉good a₂),∀ w : markOrientation A₀ K (Fin mDim) (Fin cDim) μ,
      rc a₁ y at₁ cDim (coef a₁ u₁ H y h₁ μ hit bad w)=
      rc a₂ (φ y) at₂ cDim (coef a₂ u₂ J₀ (φ y) h₂ μ hit' bad' w) := by
  intro hit'
  obtain ⟨bad,bad',eqv⟩ := energy_patch_costalk_change D raw z m ρ sf θ d ds δ C code ε x s c b R hR a₁ a₂
    hf hs u₁ u₂ H J₀ y hy h₁ h₂ μ hit
  refine ⟨bad,bad',?_⟩
  intro w
  exact (retained_chart_change D raw z m ρ sf θ d ds δ C code ε x s c R hR q opened a₁ a₂ y hy
    at₁ at₂ cDim _).symm.trans (congrArg (rc a₂ (φ y) at₂ cDim) (eqv w))

end Overlap

#print axioms retained_chart_change
#print axioms retained_marked_coefficient_same

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
