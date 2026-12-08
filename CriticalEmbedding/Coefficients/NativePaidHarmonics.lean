import CriticalEmbedding.Coefficients.InstalledPaidWindow
import CriticalEmbedding.Coefficients.NativeStressCoordinates
import CriticalEmbedding.Coefficients.RewrittenDetectorElection
import CriticalEmbedding.Coefficients.Continuation.PhysicalCharacterReadings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Algebra.Group.ZPow

/-! The compact marks are the material point, the original period-two-pi
torus and the closed pulse interval. Each paid Hessian is evaluated at
the integer characters of that torus and on the two actual elementary
material covectors. Its third primary is their sum. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister
  DenseFundedCharacters DenseRewrittenFunding Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ R U Flag M : Type*} [Fintype I₀] [Fintype R] [Fintype U] [Fintype Flag] {n q : ℕ}

private local instance nativePaidHarmonicsCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

abbrev PaidMark (n : ℕ) (M : Type*) (lo hi : ℝ) :=
  M × ((Fin (n/20) → Real.Angle) × ↥(Icc lo hi))

private def masterAxis (a : Fin 2) (j : R) : R ⊕ (R ⊕ U) :=
  if a = 0 then .inl j else .inr (.inl j)

def publicAngle (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20)) (elem : Fin 2 → Bank n × R → ℤ)
    (a : Fin 2) (l : Fin (count n)) (i : Fin 2) (θ : Fin (n/20) → Real.Angle) : Real.Angle :=
  integerRowCharacter (fun j => elem a (.inr (l,i),j)) (fun j => θ (axis (masterAxis a j)))

theorem continuous_publicAngle (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20)) (elem : Fin 2 → Bank n × R → ℤ)
    (a : Fin 2) (l : Fin (count n)) (i : Fin 2) : Continuous (publicAngle axis elem a l i) := by
  unfold publicAngle
  simp only [integerRowCharacter_apply]
  change Continuous (fun θ : Fin (n/20) → AddCircle (2*Real.pi) =>
    ∑ j, elem a (.inr (l,i),j) • θ (axis (masterAxis a j)))
  exact continuous_finsetSum _ fun j _ =>
    (continuous_zsmul (elem a (.inr (l,i),j))).comp (continuous_apply (axis (masterAxis a j)))

def masterSlowMap {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (x : M) (j : Fin (n/20)) : ℝ :=
  match axis.symm j with
  | .inl r => raw (.inl (.inl r)) x
  | .inr (.inl r) => raw (.inl (.inr (.inl r))) x
  | .inr (.inr v) => raw (.inl (.inr (.inr (.inl v)))) x

def publicScalar {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (a : Fin 2) (l : Fin (count n)) (i : Fin 2) : M → ℝ :=
  characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j)) (.inr (a,.inr (l,i)))

theorem publicScalar_eq {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (a : Fin 2) (l : Fin (count n)) (i : Fin 2) (x : M) :
    publicScalar axis z raw a l i x = ∑ j, (z.elementary a (.inr (l,i),j) : ℝ) *
      raw (.inl (basicInput n I₀ U a j)) x := by
  fin_cases a <;>
    simp [publicScalar,characterPhysicalFields,numericalScalar,linearMaterialPotential,characterReadingMatrix,
      registerCoefficientMatrix,channel,SparseIntegerCharacters.integerRead,packCharacterNumbers,basicInput,Fintype.sum_sum_type]

/-- At a physical phase these torus characters are the same public
scalar functions that are differentiated in the funded quintuples. -/
theorem publicAngle_physical {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (a : Fin 2) (l : Fin (count n)) (i : Fin 2)
    (s : ℝ) (x : M) :
    publicAngle axis z.elementary a l i (physicalTorusPhase (masterSlowMap axis raw) s x) =
      ((publicScalar axis z raw a l i x/s : ℝ) : Real.Angle) := by
  let Ψ (y : M) (j : R) := raw (.inl (basicInput n I₀ U a j)) y
  have he (j : R) : masterSlowMap axis raw x (axis (masterAxis a j)) = Ψ x j := by
    fin_cases a <;> simp [masterSlowMap,masterAxis,Ψ,basicInput]
  have h := physicalIntegerCharacter (fun j => z.elementary a (.inr (l,i),j)) Ψ s x
  change (∑ j, z.elementary a (.inr (l,i),j) •
      ((masterSlowMap axis raw x (axis (masterAxis a j)) / s : ℝ) : AddCircle (2*Real.pi))) =
    ((publicScalar axis z raw a l i x/s : ℝ) : AddCircle (2*Real.pi))
  simpa only [physicalTorusPhase,integerRowCharacter_apply,he,publicScalar_eq,dotProduct,Ψ] using h

theorem primaryHessian_torus_contraction {D : Type*} [AddCommGroup D] [Module ℝ D]
    (Q : QuadraticForm ℝ D) (u v : Real.Angle) (ξ : Fin 2 → D) :
    (1/2 : ℝ)*∑ i, ∑ j, primaryHessian u.toReal v.toReal i j * Q.polarBilin (ξ i) (ξ j) =
      -u.cos * Q (ξ 0) + -v.cos * Q (ξ 1) + -(u+v).cos * Q (ξ 0+ξ 1) := by
  have hs : Real.cos (u.toReal+v.toReal) = (u+v).cos := by
    rw [← Real.Angle.cos_coe,Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  have hdiag (i : Fin 2) : Q.polarBilin (ξ i) (ξ i) = 2*Q (ξ i) := by
    rw [QuadraticMap.polarBilin_apply_apply,Q.polar_self,two_smul,two_mul]
  have hmix : Q.polarBilin (ξ 0) (ξ 1) = Q (ξ 0+ξ 1)-Q (ξ 0)-Q (ξ 1) := rfl
  have hsym : Q.polarBilin (ξ 1) (ξ 0) = Q.polarBilin (ξ 0) (ξ 1) :=
    QuadraticMap.polar_comm Q _ _
  simp only [Fin.sum_univ_two,primaryHessian,hs,Real.Angle.cos_toReal,
    if_true,if_false,Fin.zero_ne_one,(show (1 : Fin 2) ≠ 0 by decide),sub_zero,hdiag,hsym,hmix]
  ring

section Material

variable {E H Mark : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [TopologicalSpace Mark] [CompactSpace Mark]
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- The scalar Hessian contraction uses the two real elementary
differentials and the differential of their actual scalar sum. -/
def publicHarmonic (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (angles : Fin 2 → Fin (count n) → Fin 2 → Mark → Real.Angle)
    (fields : Fin 2 → Fin (count n) → Fin 2 → M → ℝ)
    (z : ℝ × Mark) (a : Fin 2) (l : Fin (count n)) : V z →L[ℝ] ℝ := by
  letI := VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  let U := angles a l 0 z.2
  let W := angles a l 1 z.2
  let square (F : M → ℝ) := intrinsicSquareReading (σ z) (mvfderiv I F (foot z.2))
  exact (-U.cos) • square (fields a l 0) + (-W.cos) • square (fields a l 1) +
    (-(U+W).cos) • square (fields a l 0 + fields a l 1)

theorem publicHarmonic_eq_primaryHessian (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (angles : Fin 2 → Fin (count n) → Fin 2 → Mark → Real.Angle)
    (fields : Fin 2 → Fin (count n) → Fin 2 → M → ℝ) (z : ℝ × Mark) (a : Fin 2) (l : Fin (count n))
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (fields a l i) (foot z.2)) (w : V z) :
    publicHarmonic (n := n) foot σ angles fields z a l w =
      (1/2 : ℝ)*∑ i, ∑ j, primaryHessian (angles a l 0 z.2).toReal (angles a l 1 z.2).toReal i j *
        (σ z w).polarBilin (mvfderiv I (fields a l i) (foot z.2)) (mvfderiv I (fields a l j) (foot z.2)) := by
  let u := angles a l 0 z.2
  let v := angles a l 1 z.2
  let Q := σ z w
  let ξ (i : Fin 2) := mvfderiv I (fields a l i) (foot z.2)
  change -u.cos * Q (ξ 0) + -v.cos * Q (ξ 1) + -(u+v).cos * Q (mvfderiv I (fields a l 0 + fields a l 1) _) = _
  rw [mvfderiv_add (hf 0) (hf 1)]
  exact (primaryHessian_torus_contraction Q u v ξ).symm

theorem continuousAt_publicHarmonic (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hσ : NativeStressContinuous (V := V) b foot σ)
    (angles : Fin 2 → Fin (count n) → Fin 2 → Mark → Real.Angle)
    (ha : ∀ a l i, Continuous (angles a l i))
    (fields : Fin 2 → Fin (count n) → Fin 2 → M → ℝ)
    (hf : ∀ a l i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (fields a l i)) (mark : Mark) (u : StressCoordinateModel n)
    (a : Fin 2) (l : Fin (count n)) :
    ContinuousAt (fun z => publicHarmonic (n := n) foot σ angles fields z a l (localStressVector (V := V) mark u z)) (0,mark) := by
  let Q (z : ℝ × Mark) := σ z (localStressVector (V := V) mark u z)
  have hread (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ,ℝ) ∞ F) :
      ContinuousAt (fun z : ℝ × Mark => Q z (mvfderiv I F (foot z.2))) (0,mark) :=
    continuousAt_material_square_of_chart b (foot mark) foot hfoot mark (mem_extChartAt_source (I := I) _)
      Q (hσ mark u) (fun z => F z.2) univ isOpen_univ (mem_univ _) (hF.comp contMDiff_snd).contMDiffOn
  have hang (i : Fin 2) : Continuous (fun z : ℝ × Mark => angles a l i z.2) := (ha a l i).comp continuous_snd
  have hc (i : Fin 2) := (Real.Angle.continuous_cos.comp (hang i)).neg.continuousAt (x := (0,mark))
  have hsum := (Real.Angle.continuous_cos.comp ((hang 0).add (hang 1))).neg.continuousAt (x := (0,mark))
  exact (((hc 0).mul (hread _ (hf a l 0))).add ((hc 1).mul (hread _ (hf a l 1)))).add
    (hsum.mul (hread _ ((hf a l 0).add (hf a l 1))))

end Material

section Native

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

def paidPulse (pulse : Fin q) {lo hi : ℝ} (v : ℝ × PaidMark n M lo hi) : Fin q → ℝ :=
  pulseDiagonal pulse v.2.2.2.val

theorem continuous_paidPulse (pulse i : Fin q) (lo hi : ℝ) :
    Continuous (fun v : ℝ × PaidMark n M lo hi => paidPulse pulse v i) := by
  by_cases h : i = pulse
  · simp only [paidPulse,pulseDiagonal,if_pos h]
    exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  · simp only [paidPulse,pulseDiagonal,if_neg h]
    exact continuous_const

/-- The C05 conclusion with the actual prescribed metric, stress tensor,
master Hessians, pulse and integer optional potentials all fixed. -/
def NativePaidWindow {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n q → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin q) := restoredScalarList pos axis z m name ρ θ raw i x
  let ren := name.trans expandName
  let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  PaidPhysicalWindow (I := I)
    (fun ε => CoupledQuint.Returns (I := I) pos name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε)) A ds base
    (coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) (paidPulse pulse) δ C detector harm)
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

theorem installed_native_paid_window (pos : 0<n) (htail : 6400*(2048+1) ≤ n) (hq : q=(n-1).choose 2)
    (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20)) {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (name : Fin q ≃ FullPositions n pos I₀) (w : AllCoordinates n pos U R)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η)
    (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (pulse : Fin q) (lo hi : ℝ) (hlo : 0<lo)
    (hraw : MaterialDeletedSquares (I := I) (fun x j => restoredScalarList pos axis z m name ρ θ raw j x)
      (fun l => characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l)))
      (siteColorBound (oldDegree n)) ((123*n+39)/40))
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (detector : Fin q → Fin (colors n) → ℝ) :
    NativePaidWindow axis z m raw name ρ sf θ d ds b g pulse lo hi δ C detector := by
  let X := PaidMark n M lo hi
  let foot : X → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  have hs := NativeStress.nativeStressContinuous g b foot continuous_fst
  let angles (a l i) (mark : X) := publicAngle axis z.elementary a l i mark.2.1
  have ha (a l i) : Continuous (angles a l i) :=
    (continuous_publicAngle axis z.elementary a l i).comp (continuous_fst.comp continuous_snd)
  have hφ (a l i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (publicScalar axis z raw a l i) :=
    linearMaterialPotential_smooth _ _ (fun _ => hf _)
  have hn (mark : X) (j : Fin q) : paidPulse pulse (0,mark) j ≠ 0 :=
    (pulseDiagonal_pos pulse (hlo.trans_le mark.2.2.property.1) j).ne'
  exact (installed_paid_physical_window pos htail hq name b axis z m raw hf w ρ sf θ sw K O d ds η sites tubes hθ
    foot continuous_fst σ (NativeStress.reading_injective b foot continuous_fst) hs (paidPulse pulse)
    (fun i => continuous_paidPulse pulse i lo hi) hn δ C detector
    (publicHarmonic (n := n) foot σ angles (publicScalar axis z raw))
    (continuousAt_publicHarmonic b foot continuous_fst σ hs angles ha (publicScalar axis z raw) hφ) hraw).2

end Native

#print axioms publicAngle_physical
#print axioms publicHarmonic_eq_primaryHessian
#print axioms installed_native_paid_window

end CriticalEmbedding.Coefficients.FlagStarRows
