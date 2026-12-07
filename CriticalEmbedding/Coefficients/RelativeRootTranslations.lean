import CriticalEmbedding.Coefficients.RootDirectionFrames
import CriticalEmbedding.Coefficients.SlowCompressionPersistence
import CriticalEmbedding.Coefficients.Continuation.CountableCutoffLibrary

/-! Smooth relative perturbations of compact tests at a fixed original slow mark. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory Iₘ M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

local notation "Compression" => fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse

section Cutoff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- An unweighted translation on the free region suffices on a relative
test. Its transition back to a fixed boundary takes place wholly inside a
compactly controlled open region of acceptable values. -/
theorem compact_relative_translation (coordinates : (Fin k → ℝ) ≃L[ℝ] P)
    (K B : Set X) (hK : IsCompact K) (hB : IsCompact B)
    (test : X → P) (smooth : ContDiff ℝ ∞ test)
    (G H : Set P) (hG : IsOpen G) (hH : IsOpen H) (onB : MapsTo test B G) (onK : MapsTo test K H)
    (regular : P → Prop) (guard : ∀ a∈G,regular a)
    (free : ∀ᵐ p : Fin k → ℝ,∀ t : X,coordinates p+test t∈H → regular (coordinates p+test t))
    (tol : ℝ) (htol : 0<tol) :
    ∃ (φ : X → P) (U : Set X),ContDiff ℝ ∞ φ ∧ IsOpen U ∧ B⊆U ∧ EqOn φ test U ∧
      (∀ t,‖φ t-test t‖<tol) ∧ ∀ t∈K,φ t∈H ∧ regular (φ t) := by
  let joint (q : P×X) := q.1+test q.2
  have hc : Continuous joint := continuous_fst.add (smooth.continuous.comp continuous_snd)
  have incl (T : Set X) (W : Set P) (h : MapsTo test T W) :
      ({0} : Set P) ×ˢ T ⊆ joint ⁻¹' W := by
    rintro ⟨a,t⟩ ⟨ha,ht⟩
    obtain rfl : a=0 := Set.mem_singleton_iff.mp ha
    simpa only [mem_preimage,joint,zero_add] using h ht
  obtain ⟨V₀,V,hV₀,hV,h₀V,hBV,vguard⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:P)))
    hB (hG.preimage hc) (incl B G onB)
  obtain ⟨W₀,W,hW₀,_,h₀W,hKW,wguard⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:P)))
    hK (hH.preimage hc) (incl K H onK)
  obtain ⟨menu,_,spec,choose⟩ := Continuation.existsCountableSmoothCutoffLibrary (M := X) 𝓘(ℝ,X)
  obtain ⟨β,hβ,hone,hsupp⟩ := choose B V hB hV hBV
  let χ : X → ℝ := fun t => 1-β t
  have smoothχ : ContDiff ℝ ∞ χ := contDiff_const.sub (contMDiff_iff_contDiff.mp (spec β hβ).1)
  have hχ (t) : χ t∈Icc 0 1 := by
    obtain ⟨l,h⟩ := (spec β hβ).2.1 (mem_range_self t)
    exact ⟨sub_nonneg.mpr h,sub_le_self _ l⟩
  have around : V₀∩W₀∈𝓝 (0:P) := (hV₀.inter hW₀).mem_nhds ⟨h₀V (mem_singleton _),h₀W (mem_singleton _)⟩
  obtain ⟨r,hr,buffer⟩ := Metric.mem_nhds_iff.mp around
  let radius := min r tol
  have hrad : 0<radius := lt_min hr htol
  let O := coordinates ⁻¹' Metric.ball 0 radius
  have h0 : (0:Fin k → ℝ)∈O := by change coordinates 0∈_; rw [map_zero]; exact Metric.mem_ball_self hrad
  have positive : 0<volume O := (Metric.isOpen_ball.preimage coordinates.continuous).measure_pos volume ⟨0,h0⟩
  obtain ⟨p,hp,hfree⟩ := ((frequently_ae_mem_iff.mpr positive.ne').and_eventually free).exists
  have small : ‖coordinates p‖<radius := by simpa only [O,mem_preimage,Metric.mem_ball,dist_zero_right] using hp
  let shift (t : X) := χ t • coordinates p
  let φ (t : X) := shift t+test t
  have bound (t) : ‖shift t‖<radius := by
    rw [shift,norm_smul,Real.norm_of_nonneg (hχ t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ t).2).trans_lt small
  have land (t) : shift t∈V₀∩W₀ := buffer (by simpa only [Metric.mem_ball,dist_zero_right] using (bound t).trans_le (min_le_left r tol))
  refine ⟨φ,interior {t | β t=1},(smoothχ.smul contDiff_const).add smooth,isOpen_interior,hone,?_,?_,?_⟩
  · intro t ht
    have h : β t=1 := interior_subset ht
    simp only [φ,shift,χ,h,sub_self,zero_smul,zero_add]
  · intro t
    simpa only [φ,add_sub_cancel_right] using (bound t).trans_le (min_le_right r tol)
  · intro t ht
    have memH : φ t∈H := wguard ⟨(land t).2,hKW ht⟩
    refine ⟨memH,?_⟩
    by_cases hv : t∈V
    · exact guard _ (vguard ⟨(land t).1,hv⟩)
    · have h : β t=0 := by
        by_contra h
        exact hv (hsupp (subset_tsupport β h))
      have eq : φ t=coordinates p+test t := by simp [φ,shift,χ,h]
      rw [eq]
      exact hfree t (eq ▸ memH)

end Cutoff

/-- A relative perturbation of a compact test with fixed full-rank boundary.
Every interior root is unique and has injective projective mark differential
in every genuine smooth frame. All data come from one fitted slow-point table. -/
theorem fixedBoundary_regular_projective_roots (hn : 100≤n)
    (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (K B : Set X) (hK : IsCompact K) (hB : IsCompact B) (test : X → Par)
    (smooth : ContDiff ℝ ∞ test) (dim : Module.finrank ℝ X≤n+5) (ball : MapsTo test K (Metric.ball 0 r))
    (boundary : ∀ t∈B,∀ ζ : Fin (n/20) → Real.Angle,
      Surjective (originalSlowCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code (test t) (x,ζ,pulse)))
    (tol : ℝ) (htol : 0<tol) :
    let root := fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    let dir := heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    ∃ (φ : X → Par) (U : Set X),ContDiff ℝ ∞ φ ∧ IsOpen U ∧ B⊆U ∧ EqOn φ test U ∧
      (∀ t,‖φ t-test t‖<tol) ∧ ∀ t∈K,φ t∈Metric.ball 0 r ∧ ∀ u : Ang×Nrm x,u.2≠0 → root (φ t) u →
        (∀ v : Ang×Nrm x,v.2≠0 → root (φ t) v →
          (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧ Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2}) ∧
        (∀ du : Ang×Nrm x,dir (φ t) u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2}) := by
  intro root dir
  let G : Set Par := {a | ∀ ζ : Fin (n/20) → Real.Angle,
    Surjective (originalSlowCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code a (x,ζ,pulse))}
  have hopen : IsOpen G := (isOpen_allAngles_originalCompression seed D raw z m ρ sf θ d ds b g lo hi ε δ C code
    hfRef hiRef hf hs κ frames).preimage (continuous_id.prodMk continuous_const : Continuous (fun a : Par => (a,(x,pulse))))
  let reg (a : Par) := ∀ u : Ang×Nrm x,u.2≠0 → root a u →
    (∀ v : Ang×Nrm x,v.2≠0 → root a v →
      (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧ Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2}) ∧
    (∀ du : Ang×Nrm x,dir a u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2})
  have safe : ∀ a∈G,reg a := by
    intro a ha u hu hroot
    have onto := (fixedSlowCompression_original_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse u.1 a hf hs).mpr (ha _)
    obtain ⟨Q,hQ⟩ := onto u.2
    have hz := hroot Q
    rw [hQ] at hz
    exact False.elim ((real_inner_self_pos.mpr hu).ne' hz)
  have free : ∀ᵐ p : Fin k → ℝ,∀ t : X,coord p+test t∈Metric.ball 0 r → reg (coord p+test t) := by
    filter_upwards [finiteTest_regular_projective_roots seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse coord
      hn (hiRef x) r κ rank frames test smooth dim] with p hp
    exact fun t ht => hp t (Metric.ball_subset_closedBall ht)
  exact compact_relative_translation coord K B hK hB test smooth G (Metric.ball 0 r) hopen Metric.isOpen_ball
    (fun _ ht => boundary _ ht) ball reg safe free tol htol

#print axioms fixedBoundary_regular_projective_roots
end CriticalEmbedding.Coefficients.FlagStarRows
