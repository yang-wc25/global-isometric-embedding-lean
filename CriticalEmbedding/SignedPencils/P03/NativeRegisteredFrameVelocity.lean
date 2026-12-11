import CriticalEmbedding.SignedPencils.P03.NativeFiniteNormalAtlas
import CriticalEmbedding.SignedPencils.P04.RegisteredOriginalResidualColumns

/-! # Both native Fourier readings in the physical registered weak frame -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _


open CriticalEmbedding.NewBatch01

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Marks" => HeldChartMark E (n/20)
local notation "IMark" => 𝓘(ℝ,Marks)
local notation "ISlow" => I.prod 𝓘(ℝ,ℝ)


variable {N L : ℕ} {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
local notation "Col" => (Eu 4 →L[ℝ] Eu N)
local notation "Raw" => RealChartSpace (finrank ℝ (OldLine n → Col))
local notation "Domain" => ℝ × (Raw × Marks)
variable (f : M → Eu N) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
local notation "Spray" => referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A
variable (hn : ∀ q y i x, Spray q y i x∈normalSpace (I := I) f y.1)
variable (c : M) (frame : ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x)

def nativeFrameFourierRead (k : Fin 2) (w : Domain) : OldLine n → Eu L :=
  let a := w.2.2
  let y := nativeOpenSlowPoint (I := I) (n := n) c a
  fun j => (frame y.1).symm
    ⟨Spray (originalSprayRawDecode (OldLine n) N w.2.1) y j (nativeFiniteAccelerationRows z a j k),hn _ _ _ _⟩

private theorem nativeFrameExpansion {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : Submodule ℝ X) (e : Eu L ≃ₗᵢ[ℝ] S) (u : S) :
    (∑ i : Fin L, inner ℝ (e (EuclideanSpace.basisFun (Fin L) ℝ i)).val u.val •
      EuclideanSpace.basisFun (Fin L) ℝ i)=e.symm u := by
  let b := EuclideanSpace.basisFun (Fin L) ℝ
  calc
    _ = ∑ i, inner ℝ (b i) (e.symm u) • b i := by
      apply Finset.sum_congr rfl
      intro i _
      have h : inner ℝ (e (b i)) u=inner ℝ (b i) (e.symm u) := by
        rw [← e.inner_map_map (b i) (e.symm u),e.apply_symm_apply]
      exact congrArg (fun t : ℝ => t • b i) h
    _ = _ := b.sum_repr' _

/-- The physical axes need only be smooth on the material neighborhood
where the carried frame was constructed. The codomain is the exact
coordinate fiber in its registered residual columns. -/
theorem nativeFrameFourierRead_smooth (k : Fin 2) (U : Set Marks) (hU : U⊆nativeOpenMarkDomain (I := I) (n := n) c)
    (W : Set M) (hW : ∀ a∈U, (nativeOpenSlowPoint (I := I) (n := n) c a).1∈W)
    (hframe : ∀ i, ContMDiffOn I 𝓘(ℝ,Eu N) ∞
      (fun x => (frame x (EuclideanSpace.basisFun (Fin L) ℝ i)).val) W)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A i)) :
    ContDiffOn ℝ ∞ (nativeFrameFourierRead z f R χ A hn c frame k) (univ ×ˢ (univ ×ˢ U)) := by
  let O : Set Domain := univ ×ˢ (univ ×ˢ U)
  let y := fun w : Domain => nativeOpenSlowPoint (I := I) (n := n) c w.2.2
  let raw := fun w : Domain => originalSprayRawDecode (OldLine n) N w.2.1
  let F := fun (w : Domain) (j : OldLine n) => Spray (raw w) (y w) j (nativeFiniteAccelerationRows z w.2.2 j k)
  have hy : ContMDiffOn 𝓘(ℝ,Domain) ISlow ∞ y O :=
    (nativeOpenSlowPoint_smooth (I := I) (n := n) c).comp (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn (fun _ hw => hU hw.2.2)
  have hv : ContDiffOn ℝ ∞ F O :=
    (native_projected_spray_readings_smooth z c U hU Spray
      (native_reference_spray_contMDiff f R χ A hf hi hR hRs hχ hA) (ContinuousLinearMap.id ℝ (Eu N)) k).comp
      contDiff_snd.contDiffOn (fun _ hw => hw.2)
  have hfib (i : Fin L) : ContDiffOn ℝ ∞ (fun w : Domain =>
      (frame (y w).1 (EuclideanSpace.basisFun (Fin L) ℝ i)).val) O :=
    ((hframe i).comp (contMDiff_fst.comp_contMDiffOn hy) (fun w hw => hW w.2.2 hw.2.2)).contDiffOn
  apply contDiffOn_pi.mpr
  intro j
  let b := EuclideanSpace.basisFun (Fin L) ℝ
  have h := ContDiffOn.sum (s := Finset.univ) (f := fun (i : Fin L) (w : Domain) =>
      inner ℝ (frame (y w).1 (b i)).val (F w j) • b i)
    (fun i _ => ((hfib i).inner ℝ (contDiffOn_pi.mp hv j)).smul contDiffOn_const)
  exact h.congr fun w _ => (nativeFrameExpansion _ (frame (y w).1)
    ⟨F w j,hn _ _ _ _⟩).symm

/-- At reference scale the two actual readings are in the exact same
moving weak coordinates as the primitive residual of the carried chart. -/
theorem nativeFrameFourierRead_reference (u : Raw) (a : Marks) (k : Fin 2) (j : OldLine n) :
    nativeFrameFourierRead z f R χ A hn c frame k (0,u,a) j =
      (frame (nativeOpenSlowPoint (I := I) (n := n) c a).1).symm
        ⟨Spray (originalSprayRawDecode (OldLine n) N u) (nativeOpenSlowPoint (I := I) (n := n) c a) j
          (nativeFiniteAccelerationRows z a j k),hn _ _ _ _⟩ := rfl

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.nativeFrameFourierRead_smooth
