import CriticalEmbedding.Coefficients.NativeMatchedFlagCarriers
import CriticalEmbedding.Coefficients.RealizedProductComparison

/-! The vertex square on each member of the common physical flag
diagram. The signed operators are constructed from the original
root, the two parameter rectangles and the same held normal quotient.
Both land in their respective realized original relative complexes. -/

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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos D.name
      (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin (D.beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) x D raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => deletedAmbientInclusion (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => (⟨fDisc,by exact Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "p" => T.center
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R p
local notation "src" => carrier T.physical.small T.physical.big f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood T.physical.small src)
local notation "Bl" => Subtype.val (neighborhood T.physical.big j₀)
local notation "rS" => realized eS (smallBadᶜ) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → (smallBadᶜ)) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F

open SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone RealizedProductComparison
local notation "G₀" => ({v : EnergyTangentProduct (Subtype.val a) |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val a) v) 0 α)} :
  Set (EnergyTangentProduct (Subtype.val a)))
local notation "Ds" => TopCat.of {v : Bs // Subtype.val v∉G₀}
local notation "Dt" => TopCat.of {v : Bl // Subtype.val v∉good a}
local notation "ref" => (fun (v : EnergyTangentProduct (Subtype.val a)) (_ : v∈Bs) (hb : v∉G₀) => hb)
local notation "fd" => locusArrow T.physical.small T.physical.big f₀ j₀ N₀ ref
local notation "ml" => EnergySliceProductCharts.markOn (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R p H j₀
local notation "ms" => ContinuousMap.comp ml (TopCat.Hom.hom fd)
local notation "qS" => EnergySliceProductCharts.smallRootBox (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
  hR p H T.first T.second T.boxes
local notation "qL" => EnergySliceProductCharts.largeRootBox (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
  hR p H T.first T.second T.boxes
local notation "cs" => EnergySliceProductCharts.small_mark (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames p H T.first T.second T.boxes canonical
local notation "cl" => EnergySliceProductCharts.chart_mark (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames p H T.first T.second T.boxes canonical
local notation "e₁" => toFull full T.markChart locS qS ν ms cs
local notation "e₂" => toFull full T.markChart locL qL μ ml cl
local notation "d₁" => SignedSubspaceChains.deck τ (Prod.fst (Subtype.val (MatchedNormalCarriers.Rooms.small (F T)))) (Subtype.property (MatchedNormalCarriers.Rooms.small (F T)))
local notation "d₂" => SignedSubspaceChains.deck υ (Prod.fst (Subtype.val (MatchedNormalCarriers.Rooms.large (F T)))) (Subtype.property (MatchedNormalCarriers.Rooms.large (F T)))
local notation "tl" => flipAt full T.markChart ml
local notation "ts" => flipAt full T.markChart ms
local notation "j₁" => lift full T.markChart ms ml fd (fun _ => rfl)
local notation "j₂" => actualMap T.physical.small T.physical.big f₀ j₀ N₀
local notation "f₁" => enterLarge τ υ φ inclP F T
local notation "f₂" => enterSmall τ υ φ inclP F smallGood trueGood (fun _ h => h) T
local notation "ef" => enter_commutes τ υ φ inclP F (TopCat.ext fun _ => rfl) T
local notation "sj" => TopCat.ofHom (⟨Homeomorph.symm e₁,Homeomorph.continuous (Homeomorph.symm e₁)⟩ : C(sS,Domain full T.markChart ms))
local notation "lj" => TopCat.ofHom (⟨Homeomorph.symm e₂,Homeomorph.continuous (Homeomorph.symm e₂)⟩ : C(sL,Domain full T.markChart ml))

private theorem inverse_commutes {X Y : TopCat.{0}} (sourceDeck : X ⟶ X) (targetDeck : Y ⟶ Y) (e : X ≃ₜ Y)
    (eq : ∀ x,e (sourceDeck x)=targetDeck (e x)) :
    targetDeck ≫ TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(Y,X))=
      TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(Y,X)) ≫ sourceDeck := by
  apply TopCat.ext
  intro y
  apply e.injective
  change e (e.symm (targetDeck y))=e (sourceDeck (e.symm y))
  rw [e.apply_symm_apply,eq,e.apply_symm_apply]

private theorem smallGoodOn : ∀ v∈Bs,v∈G₀ ↔ (eS) v∈smallG := fun y hy =>
  ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
    ((eS) y) 0 (T.boxes.keepSmall hy)).1,h⟩,And.right⟩

private theorem largeGoodOn : ∀ v∈Bl,v∈good a ↔ (eL) v∈ambientGood := fun y hy =>
  ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
    ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩

local notation "pairS" => chartPair eS (fun _ _ => mem_univ _) T.boxes.keepSmall
  (smallGoodOn (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)
local notation "pairL" => chartPair eL (fun _ _ => ⟨mem_univ _,mem_univ _⟩) T.boxes.keepLarge
  (largeGoodOn (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)

/-- Both endpoints of the returned comparison are operators on the
original global cover restricted to the particular flagged support. -/
def vertex_products : Products f₁ ef f₂ cDim := by
  have es := inverse_commutes ts d₁ e₁ (deck_square full T.markChart locS qS ν ms cs)
  have el := inverse_commutes tl d₂ e₂ (deck_square full T.markChart locL qL μ ml cl)
  have coverSq : sj ≫ j₁=f₁ ≫ lj := by
    apply TopCat.ext
    intro w
    apply (e₂).injective
    change e₂ (j₁ ((e₁).symm w))=e₂ ((e₂).symm (f₁ w))
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    have point := EnergySliceProductCharts.physical_cover_square (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε
      x s c b R hR hf hs metric hn inj η frames p H T.first T.second T.boxes canonical T.markChart ((e₁).symm w)
    rw [Homeomorph.apply_symm_apply] at point
    exact point.symm
  have pairSq : j₂ ≫ (pairL).hom=(pairS).hom ≫ f₂ := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro w <;> rfl
  exact products j₁ sj lj f₁ (lifted_deck full T.markChart ms ml fd (fun _ => rfl)) es el ef coverSq
    j₂ (pairS).hom (pairL).hom f₂ pairSq
    (EnergySliceProductCharts.signed_product_square (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      hf hs metric hn inj η frames p H j₀ N₀ T.markChart)

local notation "vp" => vertex_products (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F

def smallProduct (i : Idx) : Operator (SignedSubspaceChains.deck τ (smallN i).val.1 (smallN i).property) cDim
    (NestedNormalFlags.region τ smallGood (smallN i)) := (vp i).small

def largeProduct (i : Idx) : Operator (SignedSubspaceChains.deck υ (largeN i).val.1 (largeN i).property) cDim
    (NestedNormalFlags.region υ trueGood (largeN i)) := (vp i).large

theorem products_commute (i : Idx) : Nonempty (Comparison
    (move (enterSmall τ υ φ inclP F smallGood trueGood (fun _ h => h) i) (vp i).small)
    (pull (enterLarge τ υ φ inclP F i) (enter_commutes τ υ φ inclP F (TopCat.ext fun _ => rfl) i) (vp i).large)) :=
  ⟨(vp i).commutes⟩

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.vertex_products
#print axioms MatchedEnergyRoom.products_commute
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
