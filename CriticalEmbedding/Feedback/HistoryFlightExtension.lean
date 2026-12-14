import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Endpoint.NativeSelectedMeanCoefficients

/-! Extend the actual local triangular history, including the signed
higher rows.  The smooth extension on the collar is used only to
identify jets, never to choose the uniform constants.

The two collar arguments specialize the material constructions
buffered_spatial_moment and buffered_spatial_operator to the local
table independently of any global partition or election. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance historyChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance historyChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
/-- The actual signed spatial moment has a globally smooth integrated
representative. On the collar only its primitive Gaussian formula is
continued. On the original domain we identify that formula through the
same plan, original source names, weights and measure. -/
theorem flight_moment_extension (a : I) (t : MeanIntensityField A)
    (E₀ : G.Coefficients a t) (compact : IsCompact (closure «D».domain))
    (thick : closure «D».domain ⊆ interior E₀.compactCenters) (j r : ℕ) :
    ∃ f : X→StrongDual ℝ S,ContDiff ℝ ∞ f ∧
      ∀ z∈«D».domain,f z=∫ y,G.nativeReading pol a t j r y z := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E₀.compactCenters)
  have ck : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E₀.compact)
  obtain ⟨c,hc,lower⟩ := E₀.floor
  let A₀ := GaussianSourcePlan.angularMenu (G.menu a) E₀.raw E₀.smooth E₀.density E₀.smoothDensity K ck c hc lower
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let U := gaussianTensorRead T A₀
  let J := materialWidthCoefficient j U
  let H := angularIntegral G.law₀ ((↑) : Kθ→P) J
  have su := gaussianTensorRead_smooth T A₀
  have sj := materialWidthCoefficient_smooth j U su
  have sh := angularIntegral_smooth G.law₀ ((↑) : Kθ→P) continuous_subtype_val J sj
  let W := interior E₀.compactCenters
  let native := fun y z : X => signedSpatialMoment (G.transport a).toContinuousLinearMap r H (z,y)
  have rows (m : ℕ) : Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ W volume native) := by
    obtain ⟨b,hb,paid⟩ := gaussianTensorRead_price T A₀ (G.menu a).plateau (m+r+j)
    let b₀ := ‖widthCoefficientMap (P:=P) (n:=n) (B:=StrongDual ℝ S) j‖*b
    let b₁ := b₀*G.law₀.real univ
    have opPrice := norm_nonneg (widthCoefficientMap (P:=P) (n:=n) (B:=StrongDual ℝ S) j)
    have hn : 0≤b₁ := mul_nonneg (mul_nonneg opPrice hb) measureReal_nonneg
    apply Nonempty.intro
    apply signedSpatialMoment_rows (G.transport a).toContinuousLinearMap m r H sh
      (show IsOpen W from isOpen_interior) (half_pos hc) hn _ ⟨1,one_pos⟩ le_rfl native (fun _ _ _=>rfl)
    intro x hx y k hk
    have each (θ : Kθ) : ‖iteratedFDeriv ℝ k J ((θ.val,x),y)‖≤b₀*Real.exp (-(c/2)*‖y‖^2) := by
      apply (materialWidthCoefficient_price j k U su _).trans
      have bd := paid (θ.val,((0:ℝ),x)) ⟨θ.property,by simp,interior_subset hx⟩ y (k+j) (by omega)
      exact (mul_le_mul_of_nonneg_left bd opPrice).trans_eq (mul_assoc _ _ _).symm
    have bd := angularIntegral_jet_price G.law₀ ((↑) : Kθ→P) continuous_subtype_val J sj
      (x,y) k (ae_of_all _ each)
    simpa only [b₁,mul_right_comm] using bd
  have integralSmooth : ContDiffOn ℝ ∞ (fun x=>∫y,native y x) W := materialIntegral_smooth isOpen_interior rows
  obtain ⟨buf⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (closure «D».domain) W compact isOpen_interior thick
  refine ⟨buf.extend (fun x=>∫y,native y x),buf.extend_smooth isOpen_interior _ integralSmooth,?_⟩
  intro z hz
  rw [(buf.extend_germ (fun x=>∫y,native y x) (buf.includes (subset_closure hz))).self_of_nhds]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let src := G.mother pol a
  have center (x : X) (hx : x∈«D».domain) : src.toTaylor.centerAmplitude t j y x=H (x,y) :=
    GaussianSourcePlan.material_centerAmplitude_eq E₀.smooth E₀.smoothDensity K ck c hc lower E₀.openBuffer
      (E₀.realization (pol:=pol)) j x y (E₀.centers x hx) (Or.inl MeasurableEmbedding.id)
  have «near» : src.toTaylor.centerAmplitude t j y =ᶠ[𝓝 z] fun x=>H (x,y) := by
    filter_upwards [«D».openDomain.mem_nhds hz] with x hx
    exact center x hx
  symm
  change (G.transport a) (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (src.toTaylor.centerAmplitude t j y) z
      (fun _=>-y)) = _
  let shift : X×X := (0,y)
  let horizontal := ContinuousLinearMap.inl ℝ X X
  have grid (x : X) : shift+horizontal x=(x,y) := by simp [shift,horizontal]
  have frozen : iteratedFDeriv ℝ r (fun x=>H (x,y)) z =
      (iteratedFDeriv ℝ r H (z,y)).compContinuousLinearMap (fun _=>horizontal) := by
    simpa only [grid] using material_affine_slice_jet H sh shift horizontal z r
  rw [(«near».iteratedFDeriv ℝ r).eq_of_nhds,frozen]
  rfl

theorem flight_operator_integral (t : MeanIntensityField A) (grade : ℕ)
    (E₀ : ∀ a, G.Coefficients a t) (z : «D».domain) :
    (G.table pol).operator grade t z =
      ∑ a, ∑ j : Fin (grade+1), ∫ y, G.nativeReading pol a t j.val (grade-j.val) y z.val := by
  have integ (a : I) (j : Fin (grade+1)) :
      Integrable (fun y=>G.nativeReading pol a t j.val (grade-j.val) y z.val) volume := by
    obtain ⟨_,_,all⟩ := G.exists_nativeReading_rows pol a t (E₀ a) j.val (grade-j.val) 0
    obtain ⟨r,_⟩ := all ⟨1,one_pos⟩ le_rfl
    exact r.value_integrable z.property
  have native : (G.table pol).NativeTermsIntegrable volume t grade z := by
    intro b l j
    let a := (G.labels z).symm ⟨b,l⟩
    change Integrable (fun y=>((G.table pol).source z b l).nativeTerm t j.val (grade-j.val) y) volume
    change Integrable (fun y=>((G.mother pol a).atNativeCenter z.val).nativeTerm t j.val (grade-j.val) y) volume
    exact integ a j
  rw [(G.table pol).operator_eq_integral t grade z (G.table_native pol z) native]
  have inside : (fun y=>(G.table pol).operatorIntegrand t grade z y)=
      fun y=>∑ a : I,∑ j : Fin (grade+1),G.nativeReading pol a t j.val (grade-j.val) y z.val :=
    funext fun y=>G.operatorIntegrand_eq pol z t grade y
  rw [inside,integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun j _=>integ a j))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun j _=>integ a j)]

/-- Integrate each actual label and each complementary width/spatial
order, then reindex by the family's original slot equivalence. This
produces one smooth representative on the full material model for the
original table operator at every point of the original domain. -/
theorem flight_operator_extension (t : MeanIntensityField A) (grade : ℕ)
    (compact : IsCompact (closure «D».domain)) (E₀ : ∀ a,G.Coefficients a t)
    (thick : ∀ a,closure «D».domain⊆interior (E₀ a).compactCenters) :
    ∃ f : X→StrongDual ℝ S,ContDiff ℝ ∞ f ∧
      ∀ z : «D».domain,f z.val=(G.table pol).operator grade t z := by
  classical
  choose f smooth reads using fun a (j : Fin (grade+1)) =>
    flight_moment_extension G pol a t (E₀ a) compact (thick a) j.val (grade-j.val)
  refine ⟨fun z=>∑ a,∑ j,f a j z,
    ContDiff.sum (s:=Finset.univ) fun a _=>ContDiff.sum (s:=Finset.univ) fun j _=>smooth a j,?_⟩
  intro z
  rw [G.flight_operator_integral pol t grade E₀ z]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => reads a j z.val z.property))

#print axioms flight_moment_extension
#print axioms flight_operator_integral
#print axioms flight_operator_extension

variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ)
local notation "base" => (fun z : «D».domain => «D».readGlobalMeanTensor T z.val)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

/-- Produce the coefficients from the very representative used for
the lower grade. No family, angle law or support is reselected here. -/
def flightGradeCoefficients (unit : ∀ a, G.Coefficients a unitIntensity)
    (geo : ∀ a, G.SelectedLabelGeometry a) (j : ℕ)
    (H : X → StrongDual ℝ S) (reg : ContDiff ℝ ∞ H)
    (same : ∀ z : «D».domain, H z.val = (history j).1 z) (a : I) :
    G.Coefficients a (history j).2 := by
  apply (unit a).of_unit _ ((geo a).extendedSelected j C H)
    ((geo a).extendedSelected_smooth j C H reg)
  intro z
  rw [(geo a).extendedSelected_same j C H z, same z, constructedMeanGrade_intensity] <;> rfl

/-- Extend every order of the *local* triangular recurrence. The
zeroth term reads the requested physical tensor on the original
chart. All positive orders integrate the earlier signed coefficients
on the original table. -/
theorem flight_grade_extension (unit : ∀ a, G.Coefficients a unitIntensity)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (compact : IsCompact (closure «D».domain))
    (thick : ∀ a, closure «D».domain ⊆ interior (unit a).compactCenters)
    (collar : closure «D».domain ⊆ (site.chart i).target)
    (regular : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target)
    (j : ℕ) :
    ∃ H : X → StrongDual ℝ S, ContDiff ℝ ∞ H ∧ ∀ z : «D».domain, H z.val = (history j).1 z := by
  classical
  induction j using Nat.strong_induction_on with
  | h j previous =>
    cases j with
    | zero =>
      obtain ⟨buf⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer _ _ compact
        (site.chart i).open_target collar
      have reg : ContDiffOn ℝ ∞ («D».readGlobalMeanTensor T) (site.chart i).target := by
        rw [«D».readGlobalMeanTensor_eq_fixedStressRead]
        exact (integerFeedbackStressRead «D».stress).contDiff.comp_contDiffOn regular
      refine ⟨buf.extend («D».readGlobalMeanTensor T),buf.extend_smooth (site.chart i).open_target _ reg,?_⟩
      intro z
      exact (buf.extend_germ («D».readGlobalMeanTensor T) (buf.includes (subset_closure z.2))).self_of_nhds.trans
        (congrFun (constructedMeanGrade_initial A base C (G.table pol).operator).1 z).symm
    | succ k =>
      have each (b : Fin (k+1)) : ∃ W : X → StrongDual ℝ S,
          ContDiff ℝ ∞ W ∧ ∀ z : «D».domain,
            W z.val = (G.table pol).operator (b.val+1) (history ((k+1)-(b.val+1))).2 z := by
        let p := (k+1)-(b.val+1)
        obtain ⟨H,reg,same⟩ := previous p (by unfold p; omega)
        let E := G.flightGradeCoefficients pol T C unit geo p H reg same
        exact G.flight_operator_extension pol _ _ compact E (fun a => thick a)
      choose W sm eq using each
      refine ⟨fun x => -(∑ b,W b x),(ContDiff.sum (s:=Finset.univ) (fun b _ => sm b)).neg,?_⟩
      intro z
      rw [constructedMeanGrade_higher]
      exact congrArg Neg.neg (Finset.sum_congr rfl (fun b _ => eq b z))

#print axioms flightGradeCoefficients
#print axioms flight_grade_extension
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
