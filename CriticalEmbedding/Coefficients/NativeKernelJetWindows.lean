import CriticalEmbedding.Coefficients.NativeMainlineElection
import CriticalEmbedding.Coefficients.Continuation.CompactChartBuffers
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds

/-!
# Finite jets of the actual optional rows on kernel buffers

The positive coupling is fixed before the kernel charts are chosen.
One finite buffered cover works for every subsequent finite derivative
order. The derivatives are those of the same moving kernel frames and
their actual masked optional rows in the material, angle and pulse
variables. No bound as the coupling tends to zero is asserted.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Bundle Filter Manifold Matrix Continuation GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances TensorProduct Bundle

section BufferedFrames

variable {X Y Z J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Fintype J] {k : ℕ}

/-- Finite kernel buffers carry the original rows in the chosen frame.
The buffers, frames and row functions are selected before the jet order. -/
theorem finite_kernel_jet_buffers (K : Set X) (hK : IsCompact K)
    (H : X → Y →L[ℝ] Z) (row : J → X → Y →L[ℝ] ℝ)
    (localFrames : ∀ x∈K, ∃ U : Set X, IsOpen U ∧ x∈U ∧
      ∃ frame : Fin k → X → Y,
        (∀ i, ContDiffOn ℝ ∞ (frame i) U) ∧
        (∀ y∈U, LinearIndependent ℝ (fun i => frame i y) ∧
          Submodule.span ℝ (range fun i => frame i y) = (H y).ker) ∧
        ∀ j, ContDiffOn ℝ ∞ (rowInFrame frame (row j)) U) :
    ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin k → X → Y),
      (K ⊆ ⋃ c : t, interior (B c)) ∧
      (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
      (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
      (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
        Submodule.span ℝ (range fun i => frame c i y) = (H y).ker) ∧
      (∀ c j, ContDiffOn ℝ ∞ (rowInFrame (frame c) (row j)) (U c)) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0<C ∧
        (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C) ∧
        ∀ c j a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (rowInFrame (frame c) (row j)) y‖≤C := by
  choose O ho hx frame hs ker rows using fun x : K => localFrames x.val x.property
  have cover : K ⊆ ⋃ x : K, O x := fun x hxK => mem_iUnion.mpr ⟨⟨x,hxK⟩,hx ⟨x,hxK⟩⟩
  obtain ⟨t,W,hcov,hw,hsub,hcompact⟩ := existsFiniteBufferedRefinement K hK O ho cover
  refine ⟨t,(fun c => O c.val),(fun c => closure (W c)),(fun c => frame c.val),?_,?_,
    (fun c => hs c.val),(fun c => ker c.val),(fun c => rows c.val),?_⟩
  · intro x hxK
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hcov hxK)
    exact mem_iUnion.mpr ⟨c,(hw c).subset_interior_closure hc⟩
  · exact fun c => ⟨ho c.val,hcompact c,hsub c⟩
  · intro r
    obtain ⟨C₁,h₁,bound₁⟩ := compactChartFiniteOrders (I := t × Fin k) r
      (fun p => frame p.1.val p.2) (fun p => closure (W p.1)) (fun p => O p.1.val)
      (fun p => hcompact p.1) (fun p => ho p.1.val) (fun p => hsub p.1)
      (fun p => (hs p.1.val p.2).of_le (by simp))
    obtain ⟨C₂,h₂,bound₂⟩ := compactChartFiniteOrders (I := t × J) r
      (fun p => rowInFrame (frame p.1.val) (row p.2)) (fun p => closure (W p.1)) (fun p => O p.1.val)
      (fun p => hcompact p.1) (fun p => ho p.1.val) (fun p => hsub p.1)
      (fun p => (rows p.1.val p.2).of_le (by simp))
    exact ⟨max C₁ C₂,h₁.trans_le (le_max_left _ _),
      fun c i a ha y hy => (bound₁ (c,i) a ha y hy).trans (le_max_left _ _),
      fun c j a ha y hy => (bound₂ (c,j) a ha y hy).trans (le_max_right _ _)⟩

/-- The finite-order estimates also pay the weighted convention used
after a material rescaling by any number between zero and one. -/
theorem weighted_jet_of_jet_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (B : Set X) (r : ℕ) (C : ℝ)
    (h : ∀ a≤r, ∀ y∈B, ‖iteratedFDeriv ℝ a f y‖≤C) (s : ℝ) (hs : s∈Icc 0 1) :
    ∀ a≤r, ∀ y∈B, s^a*‖iteratedFDeriv ℝ a f y‖≤C := by
  intro a ha y hy
  calc
    _ ≤ 1*‖iteratedFDeriv ℝ a f y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hs.1 hs.2) (norm_nonneg _)
    _ ≤ C := by simpa only [one_mul] using h a ha y hy

/-- Every sufficiently long subtable detects the same coefficient
vector. Completing a shorter table loses at most the missing rows. -/
theorem subtable_spans_of_positive_floor (row : J → (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (energy : (Fin k → ℝ) → ℝ) (positive : ∀ u, u≠0 → 0<energy u)
    (κ : ℝ) (hκ : 0<κ) (m : ℕ) (total : m≤Fintype.card J)
    (floor : ∀ S : Finset J, S.card=m → ∀ u, κ*energy u≤∑ j∈S, (row j u)^2) :
    (∀ S : Finset J, m≤S.card →
      Submodule.span ℝ (range fun i : S => row i.val)=⊤ ∧ Stress.markedRowSpan row S=⊤) ∧
    ∀ S : Finset J, S.card≤m → k+S.card-m≤Module.finrank ℝ (Stress.markedRowSpan row S) := by
  have detects (S : Finset J) (many : m≤S.card) (u : Fin k → ℝ)
      (hz : ∀ i∈S, row i u=0) : u=0 := by
    by_contra hu
    obtain ⟨t,ht,htm⟩ := Finset.exists_subset_card_eq many
    have zero : ∑ j∈t, (row j u)^2=0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j (ht hj)]; norm_num
    have h := floor t htm u
    rw [zero] at h
    exact (mul_pos hκ (positive u hu)).not_ge h
  have full (S : Finset J) (hS : m≤S.card) := frame_span_of_detects row S (detects S hS)
  refine ⟨full,?_⟩
  intro S small
  have h := Stress.finrank_le_markedRowSpan_add_missing row S m small total (fun t ht => (full t ht.ge).2)
  change Module.finrank ℝ (Module.Dual ℝ (Fin k → ℝ)) ≤ _ at h
  rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun] at h
  omega

end BufferedFrames

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  {n : ℕ} {pos : 0<n} (D : NativeInventory I M n pos)

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

local notation "Mark" => HeldChartMark E (n/20)
local notation "FiberModel" => StressCoordinateModel n
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

variable {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

/-- The very same solved family appearing in the elected paid window. -/
def nativeWindowSolution (ε : ℝ) : M → Fin (D.beforePulse+1) → ℝ :=
  solvedScalarFamily
    (CoupledQuint.measuring pos D.name
      (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n)))
    ds (fun x i => restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x) ε

/-- The original metric floor applies at every physical point of an
arbitrary actual kernel frame. This is not restricted to its center. -/
theorem kernel_frame_original_rows (hn : 100≤n)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (ε κ : ℝ) (hκ : 0<κ)
    (hsol : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (nativeWindowSolution D raw z m ρ θ ds ε))
    (floor : OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε κ)
    (center x : M) (hx : x∈(extChartAt I center).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi)
    (frame : Fin (2*n-1) → Mark → FiberModel)
    (independent : LinearIndependent ℝ (fun i => frame i (extChartAt I center x,v,p.val)))
    (span : Submodule.span ℝ (range fun i => frame i (extChartAt I center x,v,p.val)) =
      (nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε (extChartAt I center x,v,p.val)).ker) :
    let y : Mark := (extChartAt I center x,v,p.val)
    let R := frameOptionalRow D raw z sf ds b center frame
    (∀ S : Finset (OldLine n), S.card=(31*n+9)/10 → ∀ u : Fin (2*n-1) → ℝ,
      let Q := originalStressFrame b center x hx (∑ i, u i • frame i y)
      κ*stressMetricForm g x Q Q≤∑ j∈S, (R j y u)^2) ∧
    (∀ S : Finset (OldLine n), (31*n+9)/10≤S.card →
      Submodule.span ℝ (range fun i : S => (R i.val y).toLinearMap)=⊤) ∧
    (∀ ω : Fin (n/20) → ℝ, ω≠0 → let S := varyingTorusRows z.oldRows ω
      Submodule.span ℝ (range fun i : S => (R i.val y).toLinearMap)=⊤) ∧
    (∀ S : Finset (OldLine n), S.card≤(31*n+9)/10 →
      2*n-1+S.card-(31*n+9)/10≤Module.finrank ℝ (Stress.markedRowSpan (fun j => (R j y).toLinearMap) S)) ∧
    (∀ S : Finset (OldLine n), S.card=7*n/5 →
      2*(n/20)+8<Module.finrank ℝ (Stress.markedRowSpan (fun j => (R j y).toLinearMap) S)) := by
  intro y R
  let e := originalStressFrame b center x hx
  let build (u : Fin (2*n-1) → ℝ) := ∑ i, u i • frame i y
  let mark : PaidMark n M lo hi := (x,(fun i => (v i : Real.Angle)),p)
  let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
  have inKer (u) : build u∈(H₀ y).ker := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rw [← span]
    exact Submodule.subset_span ⟨i,rfl⟩
  have originalKer (u) : originalIntegerHeld D raw z m ρ θ d ds δ C code ε mark (e (build u))=0 := by
    funext j
    have ident := nativeIntegerHeldChart_original b center D raw z m ρ θ d ds δ C code ε
      hraw hsol x hx v p (build u) j
    exact ident.symm.trans (congrArg (fun w : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => w j)
      (show H₀ y (build u)=0 from inKer u))
  have same (j u) : R j y u = originalMaskedOptional D raw z sf ds x j (e (build u)) :=
    frameOptionalRow_original D raw z sf ds b center hraw frame j x hx v p u
  have rowFloor (S : Finset (OldLine n)) (hS : S.card=(31*n+9)/10) (u : Fin (2*n-1) → ℝ) :
      κ*stressMetricForm g x (e (build u)) (e (build u))≤∑ j∈S, (R j y u)^2 := by
    simpa only [same] using floor mark S hS (e (build u)) (originalKer u)
  have positive (u : Fin (2*n-1) → ℝ) (hu : u≠0) : 0<stressMetricForm g x (e (build u)) (e (build u)) := by
    apply stressMetricForm_pos
    intro hz
    have hb : build u=0 := e.injective (hz.trans (map_zero e).symm)
    exact hu (funext ((Fintype.linearIndependent_iff.mp independent) u hb))
  have total : (31*n+9)/10≤Fintype.card (OldLine n) := by
    simp only [OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨full,lower⟩ := subtable_spans_of_positive_floor (fun j => (R j y).toLinearMap)
    (fun u => stressMetricForm g x (e (build u)) (e (build u))) positive κ hκ _ total rowFloor
  refine ⟨rowFloor,fun S hS => (full S hS).1,
    fun ω hω => (full _ (varying_torus_count z.oldRows z.primeTests ω hω)).1,lower,?_⟩
  intro S hS
  have dim := distinguishingScoreDimension hn
  have h := lower S (by omega)
  omega

/-- Original metric floors and all mainline geometry are retained on
one common interval, together with the smooth original solved family. -/
theorem NativeMainlineWindow.original_floor_and_geometry
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a κframe κoriginal : ℝ, 0<a ∧ 0<κframe ∧ 0<κoriginal ∧ ∀ ε∈Ioc 0 a,
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κframe ∧
      OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε κoriginal ∧
      ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (nativeWindowSolution D raw z m ρ θ ds ε) := by
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b g lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a₀,κ₀,ha₀,hκ₀,floor⟩ := NativeExactHeldWindow.original_optional_floor D raw z sf ds b m ρ θ d g lo hi δ C code held
  obtain ⟨κ,hκ,paid⟩ := full
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,solve,works⟩ := paid
  refine ⟨min a a₀,κ,κ₀,lt_min ha ha₀,hκ,hκ₀,?_⟩
  intro ε he
  have he₁ : ε∈Ioc 0 a := ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have he₀ : |ε|≤a₀ := by rw [abs_of_pos he.1]; exact he.2.trans (min_le_right _ _)
  exact ⟨(works ε he₁).2,floor ε he₀,(solve ε (by rw [abs_of_pos he.1]; exact he₁.2)).1⟩

/-- A compact collection of genuine displayed marks has a finite
buffered realization of its actual kernel and optional rows. -/
theorem NativeOptionalFramesOn.finite_jets (ε κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (center : M) (K : Set Mark) (hK : IsCompact K)
    (inside : ∀ y∈K, y.1∈(extChartAt I center).target ∧ y.2.2∈Icc lo hi) :
    let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
    ∃ (t : Finset K) (U B : t → Set Mark) (frame : t → Fin (2*n-1) → Mark → FiberModel),
      (K ⊆ ⋃ c : t, interior (B c)) ∧
      (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
      (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
      (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
        Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
      (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
      ∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
        (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
        ∀ c j a, a≤r → ∀ y∈B c,
          ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀ := by
  intro H₀
  apply finite_kernel_jet_buffers K hK H₀ (chartOptionalRow D raw z sf ds b center)
  intro y hy
  have h := inside y hy
  let x := (extChartAt I center).symm y.1
  have hx : x∈(extChartAt I center).source := (extChartAt I center).map_target h.1
  have he : (extChartAt I center x,y.2.1,y.2.2) = y := by
    rw [(extChartAt I center).right_inv h.1]
  obtain ⟨U,ho,hmem,_,fr,hs,ker,rows,_⟩ := frames center x hx y.2.1 ⟨y.2.2,h.2⟩
  exact ⟨U,ho,by simpa only [he] using hmem,fr,hs,ker,rows⟩

/-- A material compact buffer and one finite real-angle box describe
a compact set of physical marks, including both pulse endpoints. -/
def nativeMarkBox (center : M) (K : Set M) (radius : ℝ) (lo hi : ℝ) : Set Mark :=
  (extChartAt I center '' K) ×ˢ (Metric.closedBall (0 : Fin (n/20) → ℝ) radius ×ˢ Icc lo hi)

theorem nativeMarkBox_compact (center : M) (K : Set M) (hK : IsCompact K)
    (hc : K ⊆ (extChartAt I center).source) (radius lo hi : ℝ) :
    IsCompact (nativeMarkBox (I := I) (n := n) center K radius lo hi) :=
  (hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) center).mono hc)).prod
    ((isCompact_closedBall (0 : Fin (n/20) → ℝ) radius).prod isCompact_Icc)

theorem nativeMarkBox_inside (center : M) (K : Set M) (hc : K ⊆ (extChartAt I center).source)
    (radius lo hi : ℝ) :
    ∀ y∈nativeMarkBox (I := I) (n := n) center K radius lo hi,
      y.1∈(extChartAt I center).target ∧ y.2.2∈Icc lo hi := by
  rintro y ⟨⟨x,hx,he⟩,_,hp⟩
  exact ⟨he ▸ (extChartAt I center).map_source (hc hx),hp⟩

/-- The original mainline window supplies these finite derivative
prices at every positive coupling of one common interval. -/
theorem NativeMainlineWindow.kernel_jet_buffers
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code)
    (center : M) (K : Set M) (hK : IsCompact K) (hc : K ⊆ (extChartAt I center).source) (radius : ℝ) :
    ∃ a κ κoriginal : ℝ, 0<a ∧ 0<κ ∧ 0<κoriginal ∧ ∀ ε∈Ioc 0 a,
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
      OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε κoriginal ∧
      ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (nativeWindowSolution D raw z m ρ θ ds ε) ∧
      let S := nativeMarkBox (I := I) (n := n) center K radius lo hi
      let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
      ∃ (t : Finset S) (U B : t → Set Mark) (frame : t → Fin (2*n-1) → Mark → FiberModel),
        (S ⊆ ⋃ c : t, interior (B c)) ∧
        (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
        (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
        (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
          Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
        (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
        ∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
          (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
          ∀ c j a, a≤r → ∀ y∈B c,
            ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀ := by
  obtain ⟨a,κ,κoriginal,ha,hκ,hκoriginal,works⟩ :=
    NativeMainlineWindow.original_floor_and_geometry D raw z m ρ sf θ d ds b g lo hi δ C code full
  refine ⟨a,κ,κoriginal,ha,hκ,hκoriginal,?_⟩
  intro ε he
  obtain ⟨geom,floor,solve⟩ := works ε he
  exact ⟨geom,floor,solve,NativeOptionalFramesOn.finite_jets D raw z m ρ sf θ d ds b g lo hi δ C code ε κ geom.2.1
    center _ (nativeMarkBox_compact center K hK hc radius lo hi) (nativeMarkBox_inside center K hc radius lo hi)⟩

#print axioms finite_kernel_jet_buffers
#print axioms kernel_frame_original_rows
#print axioms NativeMainlineWindow.original_floor_and_geometry
#print axioms NativeOptionalFramesOn.finite_jets
#print axioms NativeMainlineWindow.kernel_jet_buffers

end CriticalEmbedding.Coefficients.FlagStarRows
