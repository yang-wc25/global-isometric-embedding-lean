import CriticalEmbedding.SignedPencils.P03.NativeRegisteredChartRows
import CriticalEmbedding.Stress.ReferenceNormalSprayNormalCoordinates

/-! # Smooth measured Fourier velocities on native mark neighborhoods

The real pulse coordinate extends through both endpoints. On the compact
core it agrees with the paid pulse. A fixed projection onto the center
normal space measures the actual spray on a sufficiently small
neighborhood. This gives joint smoothness in the raw and marked variables.
-/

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

def nativeOpenSlowPoint (c : M) (a : Marks) : M × ℝ :=
  ((extChartAt I c).symm a.1,a.2.2)

def nativeOpenMarkDomain (c : M) : Set Marks :=
  (Prod.fst : Marks → E) ⁻¹' (extChartAt I c).target

theorem nativeOpenMarkDomain_open (c : M) : IsOpen (nativeOpenMarkDomain (I := I) (n := n) c) :=
  (isOpen_extChartAt_target (I := I) c).preimage continuous_fst

theorem nativeOpenSlowPoint_smooth (c : M) :
    ContMDiffOn IMark ISlow ∞ (nativeOpenSlowPoint (I := I) (n := n) c) (nativeOpenMarkDomain (I := I) (n := n) c) := by
  have hx : ContMDiffOn IMark I ∞ (fun a : Marks => (extChartAt I c).symm a.1) (nativeOpenMarkDomain (I := I) (n := n) c) :=
    (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn (fun _ ha => ha)
  exact hx.prodMk (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn

theorem nativeOpenSlowPoint_on_core (D : NativeInventory I M n pos) {lo hi : ℝ}
    (T : NativeCompactMarkAtlas D.atlas n lo hi) (i : T.ids) (y : Marks) (hy : y∈T.K i) :
    nativeOpenSlowPoint (I := I) (n := n) (T.center i:M) y=nativeFiniteSlowPoint D T i y :=
  (nativeFiniteSlowPoint_on_core D T i y hy).symm

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Col" => (Eu 4 →L[ℝ] Eu N)
local notation "Raw" => RealChartSpace (finrank ℝ (OldLine n → Col))

/-- A fixed ambient linear reader agrees with a genuine isomorphism of
the normal fiber at every point of an open chart patch. The total
pointwise coordinates outside the patch use only the immersion rank. -/
theorem native_local_normal_reader (f : M → Eu N) (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hV : finrank ℝ V=N-finrank ℝ E) (c : M) (a₀ : Marks) (ha₀ : a₀∈nativeOpenMarkDomain (I := I) (n := n) c) :
    let foot := fun a : Marks => (nativeOpenSlowPoint (I := I) (n := n) c a).1
    ∃ U : Set Marks, IsOpen U ∧ a₀∈U ∧ U⊆nativeOpenMarkDomain (I := I) (n := n) c ∧
      ∃ ν : Eu N →L[ℝ] V, ∃ coord : ∀ a, normalSpace (I := I) f (foot a) ≃L[ℝ] V,
      ∀ a∈U, ∀ v : normalSpace (I := I) f (foot a), coord a v=ν v.val := by
  classical
  intro foot
  have hfoot : ContMDiffOn IMark I ∞ foot (nativeOpenMarkDomain (I := I) (n := n) c) :=
    contMDiff_fst.comp_contMDiffOn (nativeOpenSlowPoint_smooth (I := I) (n := n) c)
  obtain ⟨U,hU,ha,hsub,_,hE⟩ := exists_local_referenceNormal_projection_coordinates
    (I := I) (IX := IMark) f hf hinj foot (nativeOpenMarkDomain (I := I) (n := n) c) (nativeOpenMarkDomain_open (I := I) (n := n) c) hfoot a₀ ha₀
  let S := fun a : Marks => normalSpace (I := I) f (foot a)
  let e (a : Marks) : S a ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq
    ((immersion_normal_rank (I := I) f (foot a) (hinj (foot a))).trans hV.symm)
  let ν := (e a₀).toContinuousLinearMap.comp (S a₀).orthogonalProjectionOnto
  let coord (a : Marks) : S a ≃L[ℝ] V := if h : a∈U then ((hE a h).choose).trans (e a₀) else e a
  refine ⟨U,hU,ha,hsub,ν,coord,?_⟩
  intro a ha v
  dsimp only [coord]
  rw [dif_pos ha]
  exact congrArg (e a₀) ((hE a ha).choose_spec v).symm

variable {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)

/-- Both actual Fourier columns and all their raw and slow derivatives
are measured in the fixed projection coordinates. The joint smoothness
of the original spray is applied before evaluation on the varying
first or second Fourier column. -/
theorem native_projected_spray_readings_smooth
    (c : M) (U : Set Marks) (hU : U⊆nativeOpenMarkDomain (I := I) (n := n) c)
    (Ω : (OldLine n → Col) → M × ℝ → OldLine n → Col)
    (hΩ : ContMDiff ((𝓘(ℝ,OldLine n → Col)).prod ISlow) 𝓘(ℝ,OldLine n → Col) ∞
      (fun p : (OldLine n → Col) × (M × ℝ) => Ω p.1 p.2))
    (ν : Eu N →L[ℝ] V) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : Raw × Marks => fun j =>
      ν (Ω (originalSprayRawDecode (OldLine n) N p.1) (nativeOpenSlowPoint (I := I) (n := n) c p.2) j
        (nativeFiniteAccelerationRows z p.2 j k))) (univ ×ˢ U) := by
  let X := Raw × Marks
  let O : Set X := univ ×ˢ U
  have hs : ContMDiffOn 𝓘(ℝ,X) ISlow ∞ (fun p : X => nativeOpenSlowPoint (I := I) (n := n) c p.2) O :=
    (nativeOpenSlowPoint_smooth (I := I) (n := n) c).comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp => hU hp.2)
  have hq : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,OldLine n → Col) ∞ (fun p : X => originalSprayRawDecode (OldLine n) N p.1) :=
    ((originalSprayRawDecode (OldLine n) N).contDiff.comp contDiff_fst).contMDiff
  have hG : ContDiffOn ℝ ∞ (fun p : X => Ω (originalSprayRawDecode (OldLine n) N p.1)
      (nativeOpenSlowPoint (I := I) (n := n) c p.2)) O :=
    (hΩ.comp_contMDiffOn (hq.contMDiffOn.prodMk hs)).contDiffOn
  apply contDiffOn_pi.mpr
  intro j
  have hGj := (contDiff_apply ℝ (fun _ : OldLine n => Col) j).comp_contDiffOn hG
  exact ν.contDiff.comp_contDiffOn (hGj.clm_apply (((nativeFiniteAccelerationRows_smooth z j k).comp contDiff_snd).contDiffOn))

variable (f : M → Eu N) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)

local notation "Spray" => referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A
local notation "Domain" => ℝ × (Raw × Marks)

theorem native_reference_spray_contMDiff
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A i)) :
    ContMDiff ((𝓘(ℝ,OldLine n → Col)).prod ISlow) 𝓘(ℝ,OldLine n → Col) ∞
      (fun p : (OldLine n → Col) × (M × ℝ) => Spray p.1 p.2) := by
  let J := (𝓘(ℝ,OldLine n → Col)).prod ISlow
  have hq : ContMDiff J 𝓘(ℝ,OldLine n → Col) ∞ (Prod.fst : (OldLine n → Col) × (M × ℝ) → _) := contMDiff_fst
  have hy : ContMDiff J ISlow ∞ (Prod.snd : (OldLine n → Col) × (M × ℝ) → _) := contMDiff_snd
  apply contMDiff_pi_module_iff.2
  intro i
  have hqi := contMDiff_pi_module_iff.1 hq i
  have ht : ContMDiff J 𝓘(ℝ) ∞ (fun _ : (OldLine n → Col) × (M × ℝ) => (1:ℝ)) := contMDiff_const
  exact (referenceNormalSphereSpray_contMDiff_operator (I := I) (IY := ISlow)
    f Prod.fst (R i) (χ i) (A i) hf hinj contMDiff_fst (hR i) (hRs i) (hχ i) (hA i)).comp
    ((ht.prodMk hqi).prodMk hy)

/-- The auxiliary second reading evaluates the actual common raw rotation
on the original differentiated Fourier column. Its domain includes the
installation scale of the first reading. -/
def nativeReferenceVelocity (c : M) (ν : Eu N →L[ℝ] V) (w : Domain) : OldLine n → V :=
  fun j => ν (Spray (originalSprayRawDecode (OldLine n) N w.2.1)
    (nativeOpenSlowPoint (I := I) (n := n) c w.2.2) j (nativeFiniteAccelerationRows z w.2.2 j 1))

theorem nativeReferenceVelocity_smooth (c : M) (ν : Eu N →L[ℝ] V) (U : Set Marks)
    (hU : U⊆nativeOpenMarkDomain (I := I) (n := n) c)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A i)) :
    ContDiffOn ℝ ∞ (nativeReferenceVelocity z f R χ A c ν) (univ ×ˢ (univ ×ˢ U)) := by
  exact (native_projected_spray_readings_smooth z c U hU Spray
    (native_reference_spray_contMDiff f R χ A hf hinj hR hRs hχ hA) ν 1).comp
    contDiff_snd.contDiffOn (fun _ h => h.2)

theorem nativeReferenceVelocity_reading
    (c : M) (ν : Eu N →L[ℝ] V) (U : Set Marks)
    (coord : ∀ a : Marks, normalSpace (I := I) f (nativeOpenSlowPoint (I := I) (n := n) c a).1 ≃L[ℝ] V)
    (hcoord : ∀ a∈U, ∀ v, coord a v=ν v.val)
    (hn : ∀ q y i x, Spray q y i x∈normalSpace (I := I) f y.1)
    (t : ℝ) (u : Raw) (a : Marks) (ha : a∈U) :
    nativeReferenceVelocity z f R χ A c ν (t,u,a) = fun j => coord a
      ⟨Spray (originalSprayRawDecode (OldLine n) N u) (nativeOpenSlowPoint (I := I) (n := n) c a) j
        (nativeFiniteAccelerationRows z a j 1),hn _ _ _ _⟩ := by
  funext j
  exact (hcoord a ha _).symm

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_local_normal_reader
#print axioms CriticalEmbedding.SignedPencils.P03.native_projected_spray_readings_smooth

#print axioms CriticalEmbedding.SignedPencils.P03.nativeReferenceVelocity_smooth
#print axioms CriticalEmbedding.SignedPencils.P03.nativeReferenceVelocity_reading
