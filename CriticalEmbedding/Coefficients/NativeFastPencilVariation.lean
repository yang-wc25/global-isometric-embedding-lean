import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation
import CriticalEmbedding.Coefficients.NativeSprayPhysicalRows
import CriticalEmbedding.Coefficients.NativeElectedPulseMean

/-! Angular differentiation of the paid master rows and the masked weak
columns in the original material stress fiber. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeFastPencilVariationCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Speeds" => (Fin (n/20) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "detector" => restoredMasterCode z «D».name recv (rowCode code)
local notation "Brow" => sprayMasterRow z
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "Hold" => originalIntegerHeld (I:=IM) «D» raw z m ρ θ d ds δ C code ε

/-- The speed of an old integer label on a material tangent is the
differential of precisely its own installed scalar. -/
theorem old_rate_on_material (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (x : M) (v : TangentSpace IM x) (l : OldLine n) :
    markedIntegerRate (z.oldRows l) (mvfderiv IM (masterSlowMap axis raw) x v) =
      terminalCovector «D» raw z x l v := by
  rw [terminalCovector_formula]
  exact (mfderiv_integerSlowReading (z.oldRows l) (masterSlowMap axis raw) x
    ((masterSlowMap_smooth axis raw hf).mdifferentiable (by simp) x) v).symm

private theorem integer_cos_line (r : Fin (n/20) → ℤ) (a : Angles) («ω» : Speeds) :
    HasDerivAt (fun t => (integerRowCharacter r (torusLine a «ω» t)).cos)
      (-(integerRowCharacter r a).sin*markedIntegerRate r «ω») 0 := by
  let b := markedIntegerAngle r a
  let c := markedIntegerRate r «ω»
  have line : HasDerivAt (fun t : ℝ => b.toReal+t*c) c 0 := by
    apply (hasDerivAt_const_add_iff b.toReal).mpr
    simpa using (hasDerivAt_id (0:ℝ)).mul_const c
  have act (t : ℝ) : (integerRowCharacter r (torusLine a «ω» t)).cos=Real.cos (b.toReal+t*c) := by
    change (markedIntegerAngle r (fun j => a j+((t*«ω» j:ℝ):Real.Angle))).cos=_
    rw [markedIntegerAngle_line,← Real.Angle.cos_coe,Real.Angle.coe_add,Real.Angle.coe_toReal]
  simp only [act]
  change HasDerivAt (fun t : ℝ => Real.cos (b.toReal+t*c)) (-b.sin*c) 0
  simpa only [zero_mul,add_zero,Real.Angle.sin_toReal] using line.cos

/-- The derivative of one actual cosine mode retains its own slow
potential and original quadratic reading. -/
def fastMasterMode (x : M) (Q : Old x) (a : Angles) («ω» : Speeds) (r : Fin (n/20) → ℤ) : ℝ :=
  (-(integerRowCharacter r a).sin * markedIntegerRate r «ω») *
    sourceSquare x (fun y => dotProduct (fun j => (r j:ℝ)) (masterSlowMap axis raw y)) Q

/-- Both master registers and the sum row are differentiated with the
detector and amplitude of the actual paid position. -/
def fastHeldRows (x : M) (Q : Old x) (a : Angles) («ω» : Speeds) (j : Fin («D».beforePulse+1)) : ℝ :=
  -(δ*siteAmplitude target₀ d j x) * ∑ l,C.mulVec (detector j) l *
    (fastMasterMode «D» raw x Q a «ω» (Brow (recv j) l 0) +
     fastMasterMode «D» raw x Q a «ω» (Brow (recv j) l 1) +
     fastMasterMode «D» raw x Q a «ω» (Brow (recv j) l 0+Brow (recv j) l 1))

theorem fastHeldRows_hasDerivAt {lo hi : ℝ} (ord : lo≤hi) (x : M) (p : Icc lo hi) (Q : Old x)
    (a : Angles) («ω» : Speeds) :
    HasDerivAt (fun t => Hold (x,torusLine a «ω» t,p) Q)
      (fastHeldRows «D» raw z d δ C code x Q a «ω») 0 := by
  obtain ⟨s,rfl⟩ := sprayPulse_onto ord p
  apply hasDerivAt_pi.mpr
  intro j
  obtain ⟨i,rfl⟩ := (sprayHeldIndex «D»).surjective j
  let j := sprayHeldIndex «D» i
  let v (t : ℝ) := ((x,s),torusLine a «ω» t)
  let F (r : Fin (n/20) → ℤ) (t : ℝ) := sprayMode «D» raw (v t) r Q
  have mode (r : Fin (n/20) → ℤ) : HasDerivAt (F r) (fastMasterMode «D» raw x Q a «ω» r) 0 :=
    (integer_cos_line r a «ω»).mul_const
      (sourceSquare x (fun y => dotProduct (fun j => (r j : ℝ)) (masterSlowMap axis raw y)) Q)
  let modes (l : Fin (count n)) (t : ℝ) :=
    F (Brow (recv j) l 0) t+F (Brow (recv j) l 1) t+F (Brow (recv j) l 0+Brow (recv j) l 1) t
  let rate (l : Fin (count n)) :=
    fastMasterMode «D» raw x Q a «ω» (Brow (recv j) l 0)+fastMasterMode «D» raw x Q a «ω» (Brow (recv j) l 1)+
      fastMasterMode «D» raw x Q a «ω» (Brow (recv j) l 0+Brow (recv j) l 1)
  have hm (l : Fin (count n)) : HasDerivAt (modes l) (rate l) 0 :=
    ((mode _).add (mode _)).add (mode _)
  have sum' : HasDerivAt (fun t => ∑ l,C.mulVec (detector j) l*modes l t)
      (∑ l,C.mulVec (detector j) l*rate l) 0 := by
    apply HasDerivAt.fun_sum
    intro l _
    exact (hm l).const_mul _
  let A := δ*siteAmplitude target₀ d j x
  let diag := pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord s).val j *
    sourceSquare x (fun y => terminalSolvedScalars «D» raw z m ρ θ ds ε y j) Q
  have value (t : ℝ) : Hold (x,torusLine a «ω» t,sprayPulse lo hi ord s) Q j =
      diag-A*∑ l,C.mulVec (detector j) l*modes l t :=
    sprayHeld_natural «D» raw z m ρ θ d ds ε δ C code ord (v t) Q i
  change HasDerivAt (fun t => Hold (x,torusLine a «ω» t,sprayPulse lo hi ord s) Q j) _ 0
  have deriv := (hasDerivAt_const (0:ℝ) diag).sub (sum'.const_mul A)
  rw [zero_sub] at deriv
  simp only [value,fastHeldRows,neg_mul]
  exact deriv

section Residual

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Unit angular derivative of each weak coefficient before inserting
the speed of its installed scalar. -/
def fastFourierColumn (columns : OldLine n → FourEnergy →L[ℝ] W)
    (a : Angles) (l : OldLine n) : W :=
  columns l (accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows l) a)))

theorem fastFourierResidual_hasDerivAt (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (x : M) (v : TangentSpace IM x) (a : Angles) (Q : Old x) (columns : OldLine n → FourEnergy →L[ℝ] W) :
    let speed := mvfderiv IM (masterSlowMap axis raw) x v
    HasDerivAt (fun t => originalFourierResidual «D» raw z sf ds x (fun l => (columns l).toLinearMap)
      (torusLine a speed t) Q)
      (∑ l,(installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) Q *
        terminalCovector «D» raw z x l v) • fastFourierColumn z columns a l) 0 := by
  intro speed
  simp only [originalFourierResidual_apply]
  apply HasDerivAt.fun_sum
  intro l _
  let c := installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) Q
  have h := ((columns l).hasFDerivAt.comp_hasDerivAt 0
    (integerEnergyValue_hasDerivAt z.oldRows a speed l)).const_smul c
  simp only [integerEnergyVelocity,map_smul,smul_smul,speed,old_rate_on_material «D» raw z hf x v l] at h
  exact h

/-- On the original measured and weak row list, the fast variation is
expressed in the two parts of the same normal coefficient vector. -/
theorem original_fast_normal_read (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    {lo hi : ℝ} (ord : lo≤hi) (x : M) (p : Icc lo hi) (v : TangentSpace IM x) (a : Angles)
    (Q : Old x) (columns : OldLine n → FourEnergy →L[ℝ] W) {q r : ℕ}
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (e : Fin q → ℝ) :
    let speed := mvfderiv IM (masterSlowMap axis raw) x v
    let F (t : ℝ) := packetStratumRows names basis (Hold (x,torusLine a speed t,p)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x (fun l => (columns l).toLinearMap) (torusLine a speed t))
    HasDerivAt (fun t => ∑ i,e i*F t Q i)
      (paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x Q a speed) +
       ∑ l,installedOptionalMask «D» sf ds l x * weakNormalCovector names basis e (fastFourierColumn z columns a l) *
         originalSquare (I := IM) x (terminalCovector «D» raw z x l) Q * terminalCovector «D» raw z x l v) 0 := by
  intro speed F
  have paid := (paidNormalCovector names e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (fastHeldRows_hasDerivAt «D» raw z m ρ θ d ds ε δ C code ord x p Q a speed)
  have weak := (weakNormalCovector names basis e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (fastFourierResidual_hasDerivAt «D» raw z sf ds hf x v a Q columns)
  simp only [F,completeNormalCoefficient_split]
  have split : weakNormalCovector names basis e
      (∑ l,(installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) Q *
        terminalCovector «D» raw z x l v) • fastFourierColumn z columns a l) =
      ∑ l,installedOptionalMask «D» sf ds l x * weakNormalCovector names basis e (fastFourierColumn z columns a l) *
        originalSquare (I := IM) x (terminalCovector «D» raw z x l) Q * terminalCovector «D» raw z x l v := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    ring
  rw [← split]
  exact paid.add weak

end Residual

/-- The transpose solution for the material packet and its full angular
variation use the same weak columns at the pulse and rotation already
selected by the installation. All tangent directions use this one lift. -/
theorem elected_fast_pencil_lift (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    {lo hi : ℝ} (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc lo hi)
    (x : M) (a : Angles) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (ξ η : TangentSpace IM x →L[ℝ] ℝ) :
    let time := fun y => physicalPulseCoordinate width (pulse y)
    let columns := fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
      width.le radius B spray q time l x
    let F := fun (b : Angles) => packetStratumRows names basis
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,b,pulse x))
      (originalFourierResidual «D» raw z sf ds x (fun l => (columns l).toLinearMap) b)
    Surjective (F a) → (∀ t : (F a).ker,packetPolarRow x ξ η t.val=0) →
      ∃! e : Fin h → ℝ,(∀ t,∑ i,e i*F a t i=packetPolarRow x ξ η t) ∧
        ∀ (v : TangentSpace IM x) (Q : Old x),
          let speed := mvfderiv IM (masterSlowMap axis raw) x v
          HasDerivAt (fun t => ∑ i,e i*F (torusLine a speed t) Q i)
            (paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x Q a speed) +
             ∑ l,installedOptionalMask «D» sf ds l x * weakNormalCovector names basis e
               (fastFourierColumn z columns a l) * originalSquare (I := IM) x (terminalCovector «D» raw z x l) Q *
               terminalCovector «D» raw z x l v) 0 := by
  intro time columns F onto right
  obtain ⟨e,he,one⟩ := (packetNormalCoefficient_iff (F a) onto (packetPolarRow x ξ η)).mpr right
  refine ⟨e,⟨he,?_⟩,fun e' h => one e' h.1⟩
  intro v Q
  exact original_fast_normal_read «D» raw z m ρ sf θ d ds ε δ C code hf width.le x (pulse x) v a Q columns names basis e

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
