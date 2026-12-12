import CriticalEmbedding.Coefficients.EnergyPatchCostalkNaturality
import CriticalEmbedding.Coefficients.PhysicalMarkSectionCoordinates
import CriticalEmbedding.Coefficients.ResidualSliceCostalk
import CriticalEmbedding.Coefficients.FullEnergyRegularLocus

/-! Direct comparison with the costalk of the retained physical
parameter pair. Both original tangent charts map into the same
sphere product and the inclusion of the open exceptional complement
is inverted only on actual integral costalks. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => ({q : Sphere × Pol |
  (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
  ∀ angle : Torus (n/20), Surjective (compression q.1.val ((ContinuousLinearMap.id ℝ Pol) q.2) angle)} : Set (Sphere × Pol))
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation:max "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

variable (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (p : EnergyTangentProduct a.val × (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x
    →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (q : {q : (EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)×(J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) // (q.1.val,q.2)∉exceptionalOriginalSet (f := f) (lo := lo) (hi := hi)
    (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))})
  (eq : ((energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))) p=q.val)

private theorem restrictChartRank {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (x : X) (y : Y)
    (R₀ Q : Y → Prop) (src : x ∈ e.source) (ctr : e x = y)
    (op : IsOpen {z | R₀ z}) (hr : R₀ y) :
    ∃ g : Germ {t | Q (e t)} {z | R₀ z ∧ Q z} x y,
      g.f = e ∧ ∀ k, Bijective (g.push k) := by
  have high : ∀ᶠ t in 𝓝 x, R₀ (e t) :=
    (e.continuousAt src).tendsto (op.mem_nhds (x := e x) ((congrArg R₀ ctr).mpr hr))
  have agree : ∀ᶠ t in 𝓝 x, t ∈ {t | Q (e t)} ↔ e t ∈ {z | R₀ z ∧ Q z} := by
    filter_upwards [high] with t ht
    exact ⟨fun h => ⟨ht,h⟩,And.right⟩
  obtain ⟨g,_,acts,_,iso,_⟩ := chart_germs e src ctr agree
  exact ⟨g,acts,iso⟩

include eq in
theorem chart_to_physical_germ :
    ∃ g : Germ (good a) ambientGood p q.val,g.f=(hemi a) ∧ ∀ k,Bijective (g.push k) := by
  have rank : allFourRankThree q.val.1.val := (not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R q.val.1 q.val.2 q.property).1
  exact restrictChartRank (hemi a) p q.val
    (fun t : Sphere × Pol => allFourRankThree t.1.val)
    (fun t : Sphere × Pol => ∀ α : Angles, Surjective (compression t.1.val t.2 α))
    ⟨mem_univ _,mem_univ _⟩ eq
    ((isOpen_allFourRankThree n).preimage
      (show Continuous (fun t : Sphere × Pol => t.1.val) from continuous_subtype_val.comp continuous_fst))
    rank

local notation "chG" => chart_to_physical_germ (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q eq

def physicalChart (k : ℕ) : costalk (good a) p k ≃+ costalk ambientGood q.val k :=
  AddEquiv.ofBijective ((chG).choose.push k) ((chG).choose_spec.2 k)

variable (opened : IsOpen ({q : (EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)×(J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) | (Subtype.val (Prod.fst q),Prod.snd q)∉
  exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))} : Set ((EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)×(J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))))

def retainedChart (k : ℕ) : costalk (good a) p k ≃+ costalk trueGood q k :=
  (physicalChart (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q eq k).trans
    (AddEquiv.ofBijective ((retainedInclusion remaining ambientGood q).push k)
      (retained_bijective remaining ambientGood q (opened.mem_nhds q.property) k)).symm

section Overlap

variable (a₁ a₂ : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "changeG" => energyCostalkChange (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂
local notation:max "pc" a:arg p:arg e:arg => physicalChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q e
local notation:max "rc" a:max p:max e:max => retainedChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q e opened

theorem chart_change_same_point (y : EnergyTangentProduct a₁.val × Pol) (hy : y∈dom) :
    (hemi a₂) (φ y)=(hemi a₁) y := by
  have columns : energyHemisphereFamily R a₂.val (hemisphereChange R a₁ a₂ y.1) =
      energyHemisphereFamily R a₁.val y.1 := hemisphereChange_same R hR a₁ a₂ hy
  exact Prod.ext (Subtype.ext columns) rfl

theorem retained_chart_change (y : EnergyTangentProduct a₁.val × Pol) (hy : y∈dom)
    (e₁ : (hemi a₁) y=q.val) (e₂ : (hemi a₂) (φ y)=q.val) (k : ℕ) (v : costalk (good a₁) y k) :
    rc a₂ (φ y) e₂ k ((changeG y hy).push k v)=rc a₁ y e₁ k v := by
  let first := chart_to_physical_germ (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ y q e₁
  let second := chart_to_physical_germ (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₂ (φ y) q e₂
  let g₁ : Germ (good a₁) ambientGood y q.val := first.choose
  let g₂ : Germ (good a₂) ambientGood (φ y) q.val := second.choose
  let h : Germ (good a₁) (good a₂) y (φ y) := changeG y hy
  have same : (h.trans g₂).f =ᶠ[𝓝 y] g₁.f := by
    filter_upwards [(polynomialOverlap_open (Z := Pol) R hR a₁ a₂).mem_nhds hy] with w hw
    change g₂.f (φ w)=g₁.f w
    have firstActs : g₁.f=(hemi a₁) := first.choose_spec.1
    have secondActs : g₂.f=(hemi a₂) := second.choose_spec.1
    rw [secondActs,firstActs]
    exact chart_change_same_point (n := n) (M := M) (f := f) (J := J) (x := x) R hR a₁ a₂ w hw
  let inclusion : costalk trueGood q k ≃+ costalk ambientGood q.val k :=
    AddEquiv.ofBijective ((retainedInclusion remaining ambientGood q).push k)
      (retained_bijective remaining ambientGood q (opened.mem_nhds q.property) k)
  change inclusion.symm (g₂.push k (h.push k v))=inclusion.symm (g₁.push k v)
  apply congrArg (fun w : costalk ambientGood q.val k => inclusion.symm w)
  calc
    g₂.push k (h.push k v) = (h.trans g₂).push k v := (h.push_trans g₂ k v).symm
    _ = g₁.push k v := (h.trans g₂).equal_on g₁ same k v

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))

local notation:max "patch" a:max u:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "coef" a:max u:max => EnergyOrientationPatch.coefficient (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))

-- Carry the two witnesses through the common chart before specializing
-- to the homology groups, so elimination never unfolds the local models.
private theorem descendPatchReadings {P Q : Prop} {W U V T : Type*}
    (read₁ : P → W → U) (read₂ : Q → W → V) (push₀ : U → V)
    (r₁ : U → T) (r₂ : V → T)
    (compat : ∀ v, r₂ (push₀ v) = r₁ v)
    (transport : ∃ (a : P) (b : Q), ∀ w, push₀ (read₁ a w) = read₂ b w) :
    ∃ (a : P) (b : Q), ∀ w, r₁ (read₁ a w) = r₂ (read₂ b w) := by
  obtain ⟨a,b,eqv⟩ := transport
  exact ⟨a,b,fun w => (compat (read₁ a w)).symm.trans (congrArg r₂ (eqv w))⟩

set_option maxHeartbeats 4800000 in
/-- The mark has one value in the original retained parameter costalk,
for all sphere center, mark basis, pivot, and held frame choices. -/
theorem retained_marked_coefficient_same (u₁ u₂ : Pol) (H : patch a₁ u₁) (J₀ : patch a₂ u₂)
    (y : EnergyTangentProduct a₁.val × Pol) (hy : y∈dom) (h₁ : y∈H.domain) (h₂ : φ y∈J₀.domain)
    (at₁ : (hemi a₁) y=q.val) (at₂ : (hemi a₂) (φ y)=q.val)
    (μ : Mk) (hit : atMark (energyHemisphereFamily R a₁.val y.1) y.2 μ) :
    let hit' := hemisphere_hit (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂ y hy μ hit
    ∃ (bad : y∉good a₁) (bad' : φ y∉good a₂),∀ w : markOrientation (E := Nrm x) (V := Old x) A₀ K (Fin mDim) (Fin cDim) μ,
      rc a₁ y at₁ cDim (coef a₁ u₁ H y h₁ μ hit bad w)=
      rc a₂ (φ y) at₂ cDim (coef a₂ u₂ J₀ (φ y) h₂ μ hit' bad' w) := by
  intro hit'
  exact descendPatchReadings
    (P := (y ∉ good a₁)) (Q := (φ y ∉ good a₂))
    (W := markOrientation (E := Nrm x) (V := Old x) A₀ K (Fin mDim) (Fin cDim) μ)
    (U := costalk (good a₁) y cDim) (V := costalk (good a₂) (φ y) cDim)
    (T := costalk trueGood q cDim)
    (fun bad w => coef a₁ u₁ H y h₁ μ hit bad w)
    (fun bad' w => coef a₂ u₂ J₀ (φ y) h₂ μ hit' bad' w)
    (fun v => (changeG y hy).push cDim v)
    (fun v => rc a₁ y at₁ cDim v)
    (fun v => rc a₂ (φ y) at₂ cDim v)
    (retained_chart_change (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR q opened a₁ a₂ y hy at₁ at₂ cDim)
    (energy_patch_costalk_change (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂ hf hs u₁ u₂ H J₀ y hy h₁ h₂ μ hit)

end Overlap

#print axioms retained_chart_change
#print axioms retained_marked_coefficient_same

#print axioms chart_to_physical_germ
#print axioms physicalChart
#print axioms retainedChart
#print axioms chart_change_same_point

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

