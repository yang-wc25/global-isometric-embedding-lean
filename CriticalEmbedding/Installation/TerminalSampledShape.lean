import CriticalEmbedding.Coefficients.NativeIncomingRadialPrices
import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeElectedTransposeRead
import CriticalEmbedding.Coefficients.NativeGaussianCenterDerivative
import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance
import CriticalEmbedding.Coefficients.NativePrefixHeightBudget
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Coefficients.NativeBufferedGaussianHistory
import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation
import CriticalEmbedding.Coefficients.NativePolarTerminalBudgets
import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank

/-!
# Actual terminal shape sampling at every closed observation

The normalized-row estimate is reused on a neighborhood of each sample.
A fixed linear reconstruction retains the physical stress coordinates and
both the row and its spatial derivative. The low-position radius is chosen
before every smoothing order; the higher derivative price may depend on
that order.

The final consumer preserves the given low-class book, the actual reference,
the current state and the demand used by its smoothed correction. The
performed-history consumer supplies the old-map and normal-column entries
from the same applied last waveform. No reached-state sampling cover or
unconditional reference construction is assumed to have been completed here.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 400

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation:max "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

/-- The held ordinary multiplier has a lower bound fixed before the terminal slope. -/
theorem native_held_gain_lower {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (i : Fin q)
    (cut : f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    C⁻¹ ≤ f.gain C i y :=
  OldFrame.gain_lower f C hC y i cut

/-- The reciprocal uses the same finite ordinary gains as the performed reader. -/
def nativeHeldReciprocal {p : ℕ} (f : OldFrame n p q) (C : ℝ) (y : Eu n) : Eu q →L[ℝ] Eu q :=
  OldFrame.reciprocalReader f C y

private theorem native_held_reciprocal_basis {p : ℕ} (f : OldFrame n p q) (C : ℝ)
    (y : Eu n) (i : Fin q) :
    nativeHeldReciprocal f C y (EuclideanSpace.basisFun (Fin q) ℝ i) =
      (f.gain C i y)⁻¹ • EuclideanSpace.basisFun (Fin q) ℝ i :=
  OldFrame.reciprocalReader_basis f C y i

theorem native_held_strength_reciprocal {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1)
    (v : Eu q) : nativeHeldReciprocal f C y (terminalHeldStrength f C y v) = v := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand : (∑ i : Fin q, v i • e i) = v := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
  rw [← expand]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun w : Eu q => v i • w)
  have gainPos : 0 < f.gain C i y :=
    (inv_pos.mpr (zero_lt_one.trans_le hC)).trans_le (native_held_gain_lower f C hC y i (cut i))
  rw [terminalHeldStrength_basis,map_smul,native_held_reciprocal_basis,smul_smul,
    mul_inv_cancel₀ gainPos.ne',one_smul]

/-- The complete old normal reader can be undone on its actual frame image. -/
theorem native_old_reader_reconstruct {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1)
    (v : Eu p) (inside : v ∈ LinearMap.range (f.frame y).toLinearMap) :
    f.frame y (nativeHeldReciprocal f C y (f.reader C y v)) = v := by
  classical
  obtain ⟨u,rfl⟩ := inside
  have same : f.reader C y (f.frame y u) = terminalHeldStrength f C y u := by
    simp only [OldFrame.reader,terminalHeldStrength,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    change inner ℝ (f.frame y e) (f.frame y u) • (f.gain C i y • e) =
      inner ℝ e u • (f.gain C i y • e)
    rw [(f.frame y).inner_map_map]
  change f.frame y (nativeHeldReciprocal f C y (f.reader C y (f.frame y u))) = f.frame y u
  rw [same,native_held_strength_reciprocal f C hC y cut]

/-- A bound for the true reciprocal reader depending only on the held C and
the original number of normal coordinates. -/
theorem native_held_reciprocal_norm {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    ‖nativeHeldReciprocal f C y‖ ≤ (q : ℝ) * C :=
  OldFrame.reciprocalReader_norm f C hC y cut

#print axioms native_held_gain_lower
#print axioms native_held_strength_reciprocal
#print axioms native_old_reader_reconstruct
#print axioms native_held_reciprocal_norm



/-- Buy the shape readings before the scales, allowing each room its own fiber. -/
private theorem funded_dependent_room_shape_readings
    {Room Reg Res Mode Site Ord Ax Donor Copy : Type*}
    [Fintype Room] [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {Fib : Room → Eu n → Type*}
    [∀ l x, NormedAddCommGroup (Fib l x)] [∀ l x, InnerProductSpace ℝ (Fib l x)]
    [∀ l x, CompleteSpace (Fib l x)]
    (T : (l : Room) → TerminalFourierData Reg Res Mode (Eu n) (Fib l))
    (base : Room → SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (S0 : (l : Room) → FourPartEntryMaterial (T l) (base l))
    (J q : ℕ) (tol gainPrice gainTol : ℝ) (htol : 0 < tol) (hGain : 0 < gainTol) :
    ∃ minimum : ℝ, 1 ≤ minimum ∧ ∀ held ≥ minimum, ∀ sh : Room → ShapePrices,
      ∃ cut : ℝ, 0 < cut ∧ cut ≤ 1 ∧
      ∃ readerPrice : Room → ℝ, (∀ l, 0 < readerPrice l) ∧
      ∀ (l : Room) (Sl : FourPartEntryMaterial (T l) (base l)),
        Sl.compact = (S0 l).compact → Sl.openSet = (S0 l).openSet →
        Sl.initial = (S0 l).initial → ∀ (bg : TerminalBackground Ord (Eu n)) (rt : ℝ),
        let data := bg.install (base l) rt
        let mat := terminalMaterialWithBackground Sl bg rt
        ∀ (hist : HistoryPrices)
          (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n)) (amp : ℝ),
          FourPartEntryWindow mat J held hist w amp →
          w.eOld ≤ cut → w.t ≤ cut → w.μ ≤ cut →
          ∀ (fr : OldFrame n (criticalDim n) q)
            (H : ShapeInputs J mat.compact mat.openSet mat.initial (sh l) w fr),
            TerminalShapeReadingAt fr H held tol gainPrice gainTol ∧
            JetBudget J DonorGramJets.nativeScale w.domain w.observations (terminalCarrierReader w fr) (readerPrice l) := by
  classical
  choose lead leadPos byHeld using fun l : Room =>
    TerminalShapeBudget.InstalledPacket.exists_four_part_terminal_shape_budget_uniform_ratios_with_reader
      (κ := Donor) («G» := Copy) (q := q) J (T l) (base l) (S0 l).initial
      (S0 l).compact (S0 l).openSet (S0 l).isCompact (S0 l).isOpen (S0 l).included
      (S0 l).phases (S0 l).eventPhases (S0 l).ceiling
  obtain ⟨floorC, hFloor, leadHalf⟩ := exists_common_terminal_strength lead
    (fun _ => tol) (fun l => (leadPos l).le) (fun _ => htol)
  let minimum := max floorC (gainPrice / gainTol)
  refine ⟨minimum, hFloor.trans (le_max_left _ _), ?_⟩
  intro held heldLarge sh
  have grow : floorC ≤ held := (le_max_left _ _).trans heldLarge
  have one : 1 ≤ held := hFloor.trans grow
  have gain : gainPrice / held ≤ gainTol := by
    apply (div_le_iff₀ (zero_lt_one.trans_le one)).mpr
    have h := (div_le_iff₀ hGain).mp ((le_max_right _ _).trans heldLarge)
    simpa only [mul_comm] using h
  have leadPay (l : Room) : lead l / held^2 ≤ tol/2 :=
    (div_le_div_of_nonneg_left (leadPos l).le (sq_pos_of_pos (zero_lt_one.trans_le hFloor))
      (pow_le_pow_left₀ (zero_le_one.trans hFloor) grow 2)).trans (leadHalf l)
  choose resp respPos slow slowPos readerPrice readerPos read using fun l : Room => byHeld l held one (sh l)
  obtain ⟨d, hd, dOne, small⟩ := exists_common_terminal_cutoff slow (fun _ => tol)
    slowPos (fun _ => htol)
  obtain ⟨response, hResponse, responseBound⟩ := exists_common_installation_amplitude
    (fun l : Room => (resp l)⁻¹) (fun l => (inv_pos.mpr (respPos l)).le)
    (δ := 1) zero_lt_one
  refine ⟨min d response, lt_min hd hResponse, (min_le_left _ _).trans dOne, readerPrice, readerPos, ?_⟩
  intro l Sl hK hO hI
  have sameMaterial {X Y : FourPartEntryMaterial (T l) (base l)}
      (ec : X.compact = Y.compact) (eo : X.openSet = Y.openSet)
      (ei : X.initial = Y.initial) : X = Y := by
    cases X with
    | mk k o v sep kc oo sub ph ev nn =>
      cases Y with
      | mk k' o' v' sep' kc' oo' sub' ph' ev' nn' =>
        change k = k' at ec
        change o = o' at eo
        change v = v' at ei
        subst k'
        subst o'
        subst v'
        rfl
  have eS : Sl = S0 l := sameMaterial hK hO hI
  subst Sl
  intro bg rt data mat hist w amp geo old step slope fr H
  have smallMu : w.μ ≤ resp l := by
    have h := responseBound w.μ geo.valid.μ_pos.le (slope.trans (min_le_right _ _)) l
    have h' : w.μ / resp l ≤ 1 := by simpa only [div_eq_mul_inv] using h
    simpa only [one_mul] using (div_le_iff₀ (respPos l)).mp h'
  have rest := small l w.eOld w.t w.μ (old.trans (min_le_left _ _))
    (step.trans (min_le_left _ _)) (slope.trans (min_le_left _ _))
  have paid : lead l / held^2 + slow l*(w.eOld+w.t+w.μ) ≤ tol :=
    (add_le_add (leadPay l) rest).trans_eq (by ring)
  obtain ⟨reader,out⟩ := read l bg.weight bg.pulseAmplitude bg.pulseEnergy bg.ordinaryRatio
    bg.pulseRatio rt w fr amp geo.cosine geo.sine geo.frame geo.axis geo.size geo.receivingPhase
    geo.energy geo.actual geo.receivingSize geo.receivingFirsts geo.strength geo.amplitude smallMu
    (fun y hy k => (geo.orthonormal _ ⟨y,hy,rfl⟩).norm_eq_one k) H
  exact ⟨⟨out.1.le paid, out.2.2.2.2, out.2.2.1,
    fun k table => (out.2.2.2.1 k gainPrice table).le gain⟩,reader⟩

#print axioms funded_dependent_room_shape_readings

/-- Smooth carrier transport on the actual window, using its first displacement bound. -/
private theorem native_terminal_carrier_frame_smooth
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f)
    (frame : ContDiffOn ℝ ∞ (fun y ↦ (f.frame y).toContinuousLinearMap) w.domain)
    (cap : w.μ*(p.firsts : ℝ) ≤ p.elliptic/6) :
    ContDiffOn ℝ ∞ (terminalCarrierFrame w f) w.domain := by
  let u := w.μ⁻¹ • w.Z
  let F := fderiv ℝ w.old
  let H := fderiv ℝ u
  let data := fun x ↦ (F x,w.μ • H x)
  let oldP := fun x ↦ (firstJetNormal (F x)).starProjection
  let rem := UniformPolar.transportRemainder ∘ data
  have ho := h.valid.openDomain
  have dF : ContDiffOn ℝ ∞ F w.domain := h.nativeOldSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have dH : ContDiffOn ℝ ∞ H w.domain := h.displacementSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have smoothP : ContDiffOn ℝ ∞ oldP w.domain := fun x hx ↦
    (UniformPolar.contDiffAt_normalProjection (F x) p.elliptic p.elliptic_pos (h.lower x hx)).comp_contDiffWithinAt x (dF x hx)
  have smoothR : ContDiffOn ℝ ∞ rem w.domain := by
    intro x hx
    have point : ‖H x‖ ≤ p.firsts := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.firstDisplacement.2 0 (Nat.zero_le _) x hx
    have small : ‖w.μ • H x‖ ≤ p.elliptic/6 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.valid.μ_pos]
      exact (mul_le_mul_of_nonneg_left point h.valid.μ_pos.le).trans cap
    exact (UniformPolar.contDiffAt_transportRemainder _ _ p.elliptic p.elliptic_pos (h.lower x hx) small
      ).comp_contDiffWithinAt x ((dF.prodMk (dH.const_smul w.μ)) x hx)
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  let L := fun y ↦ (f.frame y).toContinuousLinearMap
  apply ((smoothR.add smoothP).clm_comp frame).congr
  intro x hx
  have df := (h.nativeOldSmooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have du := (h.displacementSmooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have eq : fderiv ℝ (w.old+w.Z) x = F x + w.μ • H x := by
    rw [← update]
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  change (actualPolarOperator (firstJetNormal (fderiv ℝ (w.old+w.Z) x)).starProjection
    (firstJetNormal (F x)).starProjection).comp (L x) =
    ((UniformPolar.transportRemainder (F x,w.μ • H x))+(firstJetNormal (F x)).starProjection).comp (L x)
  rw [eq]
  simp only [UniformPolar.transportRemainder,sub_add_cancel]

#print axioms native_terminal_carrier_frame_smooth

private theorem native_common_polar_slope_cap {Idx : Type*} [Fintype Idx]
    (cost : Idx → ShapePrices) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ i (μ : ℝ), 0 < μ → μ ≤ cap →
      μ * ((cost i).firsts : ℝ) ≤ (cost i).elliptic / 6 := by
  classical
  let b (i : Idx) := (cost i).elliptic / (6 * (1 + ((cost i).firsts : ℝ)))
  have hb (i : Idx) : 0 < b i := div_pos (cost i).elliptic_pos (by positivity)
  let menu : Finset ℝ := insert 1 (Finset.univ.image b)
  have ne : menu.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have pos (v : ℝ) (hv : v ∈ menu) : 0 < v := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact hb i
  refine ⟨menu.min' ne,pos _ (Finset.min'_mem menu ne),?_⟩
  intro i μ hμ sm
  have mem : b i ∈ menu := Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have small : μ ≤ b i := sm.trans (Finset.min'_le menu _ mem)
  have den : 0 < 6 * (1 + ((cost i).firsts : ℝ)) := by positivity
  have paid := (le_div_iff₀ den).mp small
  nlinarith only [paid,hμ]

#print axioms native_common_polar_slope_cap

private theorem native_shape_reading_of_heq.{shapeU}
    {Reg : Type*} {Lab : Type*} {Donor : Type*} {Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n q J : ℕ}
    {K Ω K' Ω' : Set (Eu n)} {I I' : MainPacket.Event Lab (criticalDim n) → ℝ}
    {p : ShapePrices} {w w' : Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)}
    {f f' : OldFrame n (criticalDim n) q}
    {h : ShapeInputs J K Ω I p w f} {h' : ShapeInputs J K' Ω' I' p w' f'}
    {C tol gain gainTol : ℝ}
    (hk : K' = K) (ho : Ω' = Ω) (hi : I' = I) (hw : w' = w) (hf : f' = f)
    (same : HEq h' h) (paid : TerminalShapeReadingAt f h C tol gain gainTol PUnit.{shapeU+1}) :
    TerminalShapeReadingAt f' h' C tol gain gainTol PUnit.{shapeU+1} := by
  subst K'
  subst Ω'
  subst I'
  subst w'
  subst f'
  simpa only [eq_of_heq same] using paid

#print axioms native_shape_reading_of_heq


-- Fix the canonical operator norms before specializing the comparison estimates.
private abbrev sampledMapSeminorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : SeminormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev sampledMapNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev sampledMapSpace (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := V) (F := W)

attribute [local instance 2300] sampledMapNorm sampledMapSeminorm sampledMapSpace

private abbrev sampledThirdNorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (g : V → W) (x : V) : ℝ :=
  ‖fderiv ℝ (ShapeResponse.rawHessian g) x‖

private abbrev sampledRowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] sampledRowDualSeminorm

private abbrev sampledRowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sampledRowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] sampledRowFormNorm sampledRowFormSeminorm

private abbrev sampledRowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] sampledRowFormSpace

private abbrev sampledRowFormAddCommMonoid (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    AddCommMonoid (V →L[ℝ] V →L[ℝ] ℝ) :=
  (sampledRowFormNorm V).toAddCommGroup.toAddCommMonoid

attribute [local instance 2400] sampledRowFormAddCommMonoid

/-- The public normalized-row price is used on a neighborhood of the
actual sample. Only this auxiliary neighborhood depends on the sample;
the row price is fixed first, including for closed observation boundaries. -/
private theorem native_comparison_synthesis_one_jet
    (B a R : ℝ) (ha : 0<a) :
    ∃ K>0, ∀ (f fbar : Eu n → Eu (criticalDim n)) (μ ρ : ℝ),
      0<μ → μ≤1 → 0≤ρ → ρ≤1 → ρ≤a/6 →
      ∀ (O : Set (Eu n)), IsOpen O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (ν : Fin q → Eu n → Eu (criticalDim n)),
      (∀ i,ContDiffOn ℝ 1 (ν i) O) →
      (∀ i y,y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈O, fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → sampledThirdNorm f x≤R →
      ‖fderiv ℝ u x‖≤ρ → ‖ShapeResponse.rawHessian u x‖≤ρ →
      sampledThirdNorm u x≤ρ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let moved := fun i => ShapeResponse.transportedColumn f u μ (ν i)
      let difference := fun y v => CriticalEmbedding.Coefficients.ReachedShape.rowDifference μ f fbar ν moved v y
      ∀ v : Eu q, ‖v‖≤1 →
        DifferentiableAt ℝ (fun y => difference y v) x ∧
        ‖difference x v‖≤K*ρ ∧ ‖fderiv ℝ (fun y => difference y v) x‖≤K*ρ := by
  classical
  let Rp : ℝ := max R 1 + 1
  have strict : R < Rp := by
    dsimp only [Rp]
    linarith [le_max_left R (1 : ℝ)]
  obtain ⟨K,hK,price⟩ :=
    CriticalEmbedding.Coefficients.ReachedShape.normalized_rows_first_price (n := n) q B a Rp ha
  refine ⟨K,hK,?_⟩
  intro f fbar μ ρ hμ hμ1 hρ hρ1 hρa O openO u rf ru ν smooth normal x hx
    first second third du ddu dddu bound moved difference v hv
  have nearCols : ∀ᶠ z in 𝓝 x, ∀ i : Fin q,
      ‖ν i z‖ < Rp ∧ ‖fderiv ℝ (ν i) z‖ < Rp := by
    apply Filter.eventually_all.2
    intro i
    have cv : ContinuousAt (ν i) x := (smooth i).continuousOn.continuousAt (openO.mem_nhds hx)
    have cd : ContinuousAt (fderiv ℝ (ν i)) x :=
      ((smooth i).continuousOn_fderiv_of_isOpen openO le_rfl).continuousAt (openO.mem_nhds hx)
    exact (cv.norm.tendsto.eventually_lt_const ((bound i).1.trans_lt strict)).and
      (cd.norm.tendsto.eventually_lt_const ((bound i).2.trans_lt strict))
  let good : Set (Eu n) := {z | z ∈ O ∧ ∀ i : Fin q,
    ‖ν i z‖ < Rp ∧ ‖fderiv ℝ (ν i) z‖ < Rp}
  have goodN : good ∈ 𝓝 x := by
    filter_upwards [openO.mem_nhds hx,nearCols] with z hz hb
    exact ⟨hz,hb⟩
  obtain ⟨U,hUg,openU,hxU⟩ := _root_.mem_nhds_iff.mp goodN
  have sub : U ⊆ O := fun z hz => (hUg hz).1
  have colsU (i : Fin q) (z) (hz : z ∈ U) :
      DifferentiableAt ℝ (ν i) z ∧ ν i z ∈ firstJetNormal (fderiv ℝ f z) ∧
      ‖ν i z‖ ≤ Rp ∧ ‖fderiv ℝ (ν i) z‖ ≤ Rp :=
    ⟨((smooth i).contDiffAt (openO.mem_nhds (sub hz))).differentiableAt (by simp),
      normal i z (sub hz), ((hUg hz).2 i).1.le, ((hUg hz).2 i).2.le⟩
  have uf := ShapeResponse.raw_jet_norms u x
  have ff := ShapeResponse.raw_jet_norms f x
  have uJet (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) : ‖iteratedFDeriv ℝ k u x‖ ≤ ρ := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · simpa only [norm_iteratedFDeriv_one] using du
    · exact uf.1.symm.le.trans ddu
    · exact uf.2.symm.le.trans dddu
  have paid := price f u U openU (rf.mono sub) (ru.mono sub) μ ρ hμ hμ1 hρ hρ1 hρa
    ν colsU x hxU first (ff.1.symm.le.trans (second.trans strict.le))
    (ff.2.symm.le.trans (third.trans strict.le)) uJet v hv
  have update : f + μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  simpa only [update,difference,moved] using paid

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

-- This is the same linear assembly used by physicalMaterialShapeRow.
-- Its fixed operator norm retains the actual stress coordinates.
private abbrev nativePhysicalRowAssembly (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    (Fin q → ShapeOperator.RowForm (Eu n)) →L[ℝ] (S →L[ℝ] Eu q) :=
  CriticalEmbedding.Coefficients.ReachedShape.assembleShapeRows q j

private theorem nativePhysicalRowAssembly_actual
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n → Eu (criticalDim n))
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q)
    (x : Eu n) :
    nativePhysicalRowAssembly j (fun i => normalizedNormalShapeRow μ f
      (physicalShapeColumns frame strength i) x)=physicalMaterialShapeRow j μ f frame strength x := rfl

private theorem native_physical_named_row_read
    (jg : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n→Eu (criticalDim n))
    (ef : Eu n→Eu q→L[ℝ]Eu (criticalDim n)) (gain gaugeOp : Eu n→Eu q→L[ℝ]Eu q)
    (x : Eu n) (hf : ContDiffAt ℝ ∞ f x) :
    (gaugeOp x).comp (physicalMaterialShapeRow jg μ f ef gain x)=
      physicalMaterialShapeRow jg μ f ef (fun z=>(gain z).comp (gaugeOp z).adjoint) x := by
  let Cnow := fun z=>(gaugeOp z).comp (physicalMaterialShapeRow jg μ f ef gain z)
  refine PhysicalRowReading.eq_material (B:=Cnow) ?_ hf
  intro v w
  change gaugeOp x (physicalMaterialShapeRow jg μ f ef gain x
    (jg.symm (symmetricSquareProduct (Eu n) v w))) = _
  rw [physicalMaterialShapeRow_read jg μ f ef gain hf v w]
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply,map_smul]

#print axioms native_physical_named_row_read

private theorem native_material_row_shifted_price
    {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n→Eu (criticalDim n))
    (ef : Eu n→Eu q→L[ℝ]Eu (criticalDim n)) (gainF : Eu n→Eu q→L[ℝ]Eu q)
    (x : Eu n) (b R : ℝ) (hb : 0<b) (k : ℕ)
    (smooth : ∀ i : Fin q, ContDiffAt ℝ ∞
      (normalizedNormalShapeRow μ f (physicalShapeColumns ef gainF i)) x)
    (bill : (∑ i : Fin q,b^(k+1)*‖iteratedFDeriv ℝ (k+1)
      (normalizedNormalShapeRow μ f (physicalShapeColumns ef gainF i)) x‖) ≤ R*b) :
    let ins := fun i : Fin q => (nativePhysicalRowAssembly (q:=q) jg).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin q=>ShapeOperator.RowForm (Eu n)) i)
    b^k*‖iteratedFDeriv ℝ (k+1) (physicalMaterialShapeRow jg μ f ef gainF) x‖ ≤
       (∑ i : Fin q,‖ins i‖)*R := by
  classical
  intro ins
  let rows := fun i : Fin q => normalizedNormalShapeRow μ f (physicalShapeColumns ef gainF i)
  let bound := ∑ i : Fin q,‖ins i‖
  have recon : physicalMaterialShapeRow jg μ f ef gainF = fun y => ∑ i : Fin q,ins i (rows i y) := by
    funext y
    exact (nativePhysicalRowAssembly_actual jg μ f ef gainF y).symm.trans
      (ContinuousLinearMap.sum_comp_single (R:=ℝ) (φ:=fun _ : Fin q => ShapeOperator.RowForm (Eu n))
        (nativePhysicalRowAssembly (q:=q) jg) (fun i => rows i y)).symm
  have regular (i : Fin q) : ContDiffAt ℝ (k+1 : ℕ) (fun y=>ins i (rows i y)) x :=
    ((ins i).contDiff.contDiffAt.comp x (smooth i)).of_le (by simp)
  have colBound (i : Fin q) : ‖ins i‖≤bound :=
    Finset.single_le_sum (f:=fun i=>‖ins i‖) (fun i _ => (ins i).opNorm_nonneg) (Finset.mem_univ i)
  have shrink : (∑i : Fin q,b^k*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) ≤ R := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    rw [Finset.sum_mul]
    calc
      _ = ∑ i : Fin q,b^(k+1)*‖iteratedFDeriv ℝ (k+1) (rows i) x‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _ ≤ _ := bill
  rw [recon,iteratedFDeriv_fun_sum_apply (fun i _=>regular i)]
  calc
    _ ≤ b^k*(∑i : Fin q,‖iteratedFDeriv ℝ (k+1) (fun y=>ins i (rows i y)) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hb.le _)
    _ ≤ ∑ i : Fin q,bound*(b^k*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi := (ins i).norm_iteratedFDeriv_comp_left (smooth i) (by simp : (k+1:ℕ)≤(∞:ℕ∞ω))
      calc
        _ ≤ b^k*(‖ins i‖*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) := mul_le_mul_of_nonneg_left hi (pow_nonneg hb.le _)
        _ ≤ b^k*(bound*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (colBound i) (norm_nonneg _)) (pow_nonneg hb.le _)
        _ = _ := by ring
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left shrink (Finset.sum_nonneg (fun i _ => (ins i).opNorm_nonneg))

#print axioms native_material_row_shifted_price

private abbrev sampledDerivativeJetNorm {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) (g : A → B) (x : A) : ℝ :=
  ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖

private theorem native_named_row_buffer_transport
    (jg : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (J : ℕ) (L a Hu μ : ℝ)
    (ha : 0<a) (hμ : 0<μ) (hμ1 : μ≤1)
    (O K : Set (Eu n)) (op : IsOpen O) (comp : IsCompact K) (sub : K⊆O)
    (f : Eu n→Eu (criticalDim n)) (ef : Eu n→Eu q→L[ℝ]Eu (criticalDim n))
    (gain gaugeOp : Eu n→Eu q→L[ℝ]Eu q)
    (rf : ContDiffOn ℝ ∞ f O) (ref₀ : ContDiffOn ℝ ∞ ef O)
    (gainReg : ContDiffOn ℝ ∞ gain O) (gaugeReg : ContDiffOn ℝ ∞ gaugeOp O)
    (normal : ∀ x∈O,∀ u,ef x u∈firstJetNormal (fderiv ℝ f x)) :
    ∃ C≥0,∀ (b : ℝ),0<b→b≤1→∀(fbar : Eu n→Eu (criticalDim n)),
    let u := μ⁻¹ • (fbar-f)
    let moved := carrierTransportedFrame f fbar ef
    let test := fun x=>(gaugeOp x).comp (physicalMaterialShapeRow jg μ fbar moved gain x)
    ContDiffOn ℝ ∞ fbar O →
    (∀ x∈K,fderiv ℝ f x∈firstJets L a ∧ ‖fderiv ℝ u x‖≤a/48) →
    (∀ k≤J+1,∀ x∈K,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu) →
    ∀ k≤J,∀ x∈K,b^k*sampledDerivativeJetNorm k test x≤C := by
  classical
  let g := fun z=>(gain z).comp (gaugeOp z).adjoint
  have radj : ContDiffOn ℝ ∞ (fun z=>(gaugeOp z).adjoint) O :=
    (starL' ℝ : (Eu q→L[ℝ]Eu q) ≃L[ℝ] (Eu q→L[ℝ]Eu q)).toContinuousLinearMap.contDiff.comp_contDiffOn gaugeReg
  have rg : ContDiffOn ℝ ∞ g O := gainReg.clm_comp radj
  have rH := (rf.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp)
  have rν (i:Fin q) : ContDiffOn ℝ ∞ (physicalShapeColumns ef g i) O :=
    ref₀.clm_apply (rg.clm_apply contDiffOn_const)
  have rrow := terminalSource_components op μ f ef g rf ref₀ rg (fun z hz v=>normal z hz _)
  obtain ⟨Hf,_,hH⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit=>K) (fun _=>comp) (fun _:Unit=>ShapeResponse.rawHessian f)
    (fun _ z hz=>rH.contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨F₀,hF,eF⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit=>K) (fun _=>comp) (fun _:Unit=>ef) (fun _ z hz=>ref₀.contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨E₀,hE,eG⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit=>K) (fun _=>comp) (fun _:Unit=>g) (fun _ z hz=>rg.contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨cols,_,eν⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Fin q=>K) (fun _=>comp) (physicalShapeColumns ef g) (fun i z hz=>(rν i).contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨Rold,_,eOld⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Fin q=>K) (fun _=>comp) (fun i=>normalizedNormalShapeRow μ f (physicalShapeColumns ef g i))
    (fun i z hz=>(rrow i).contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨R,_,hR,_,useAt⟩ := exists_terminal_sampled_transport_prices (n:=n) (q:=q)
    (J+1) L a Hf Hu F₀ E₀ cols Rold ha hF hE
  let ins := fun i : Fin q=>(nativePhysicalRowAssembly (q:=q) jg).comp
    (ContinuousLinearMap.single ℝ (fun _:Fin q=>ShapeOperator.RowForm (Eu n)) i)
  refine ⟨(∑i:Fin q,‖ins i‖)*R,mul_nonneg (Finset.sum_nonneg (fun i _ => (ins i).opNorm_nonneg)) hR,?_⟩
  intro b hb hOne fbar u moved test rfb first hu k hk z hz
  unfold sampledDerivativeJetNorm
  have wu (k₀:ℕ) (s₀:ℝ) (hs₀:0≤s₀) : b^(k₀-1)*s₀≤s₀ :=
    mul_le_of_le_one_left hs₀ (pow_le_one₀ hb.le hOne)
  obtain ⟨U,openU,keep,inside,regMoved,nMoved,rows,_⟩ :=
    useAt b μ b ⟨b,hb⟩ le_rfl hOne le_rfl hμ hμ1 O K op sub f fbar rf
      ((rfb.sub rf).const_smul μ⁻¹) (fun y hy=>(first y hy).1) (fun y hy=>(first y hy).2)
      ef g ref₀ rg normal
      (fun i hi y hy=>⟨(wu i _ (norm_nonneg _)).trans (hH () i hi y hy),hu i hi y hy,
        (wu i _ (norm_nonneg _)).trans (eF () i hi y hy),(wu i _ (norm_nonneg _)).trans (eG () i hi y hy)⟩)
      (fun t i hi y hy=>⟨(wu i _ (norm_nonneg _)).trans (eν t i hi y hy),
        (wu i _ (norm_nonneg _)).trans (eOld t i hi y hy)⟩)
  have newCols := terminalSource_components openU μ fbar moved g (rfb.mono inside) regMoved (rg.mono inside) nMoved
  have eq : EqOn test (physicalMaterialShapeRow jg μ fbar moved g) O :=
    fun y hy=>native_physical_named_row_read jg μ fbar moved gain gaugeOp y (rfb.contDiffAt (op.mem_nhds hy))
  rw [norm_iteratedFDeriv_fderiv,((eq.eventuallyEq_of_mem (op.mem_nhds (sub hz))).iteratedFDeriv ℝ (k+1)).eq_of_nhds]
  exact native_material_row_shifted_price jg μ fbar moved g z b R hb k
    (fun i=>(newCols i).contDiffAt (openU.mem_nhds (keep hz))) (rows (k+1) (by omega) (by omega) z hz)

#print axioms native_named_row_buffer_transport

private theorem native_translated_parameter_row_price
    {Mark T : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (J : ℕ) (O K : Set (Eu n)) (openO : IsOpen O) (compactK : IsCompact K)
    (inside : K ⊆ O) (common : Eu n → Mark) (smoothCommon : ContDiffOn ℝ ∞ common O) :
    ∃ Clift ≥ (0:ℝ), ∀ liftY : Eu n → Mark,
      (∃ offset : Mark, liftY=(fun _ : Eu n => offset)+common) →
      ∀ β : ℝ, 0<β → β≤1 → ∀ (test : Eu n → T) (Crow : ℝ),
      ContDiffOn ℝ ∞ test O →
      (∀ h≤J+1, ∀ y∈K, β^h*‖iteratedFDeriv ℝ h (fderiv ℝ test) y‖≤Crow) →
      ∀ k, 1≤k → k≤J+1 → ∀ y∈K,
        β^k*‖iteratedFDeriv ℝ k
          (fun t : Eu n => (liftY t,(test t,fderiv ℝ test t))) y‖ ≤ max Clift Crow := by
  obtain ⟨Clift,hC,readLift⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit => K) (fun _ => compactK) (fun _:Unit => common)
    (fun _ y hy => smoothCommon.contDiffAt (openO.mem_nhds (inside hy))) 0 (J+1)
  refine ⟨Clift,hC,?_⟩
  intro liftY shift β hb hOne test Crow smoothTest rowPrice k hk hJ y hy
  obtain ⟨offset,shift⟩ := shift
  have cReg := smoothCommon.contDiffAt (openO.mem_nhds (inside hy))
  have tReg := smoothTest.contDiffAt (openO.mem_nhds (inside hy))
  have dtReg := (smoothTest.fderiv_of_isOpen openO (m:=∞) (by simp)).contDiffAt
    (openO.mem_nhds (inside hy))
  have lReg : ContDiffAt ℝ ∞ liftY y := by
    rw [shift]
    exact contDiffAt_const.add cReg
  have shiftJet : iteratedFDeriv ℝ k liftY y=iteratedFDeriv ℝ k common y := by
    rw [shift,iteratedFDeriv_add_apply contDiffAt_const (cReg.of_le (by simp)),
      iteratedFDeriv_const_of_ne (𝕜:=ℝ) (E:=Eu n) (by omega : k≠0) offset,Pi.zero_apply,zero_add]
  have paidLift : β^k*‖iteratedFDeriv ℝ k liftY y‖≤Clift := by
    rw [shiftJet]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.le hOne)).trans
      (readLift () k hJ y hy)
  have paidTest : β^k*‖iteratedFDeriv ℝ k test y‖≤Crow := by
    cases k with
    | zero => omega
    | succ h =>
      have low := rowPrice h (by omega) y hy
      rw [norm_iteratedFDeriv_fderiv] at low
      calc
        _ = (β^h*‖iteratedFDeriv ℝ (h+1) test y‖)*β := by rw [pow_succ]; ring
        _ ≤ Crow := (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hb.le _) (norm_nonneg _)) hOne).trans low
  rw [iteratedFDeriv_prodMk lReg (tReg.prodMk dtReg) (by simp : (k:ℕ∞ω)≤∞),
    iteratedFDeriv_prodMk tReg dtReg (by simp : (k:ℕ∞ω)≤∞)]
  simp only [ContinuousMultilinearMap.opNorm_prod,mul_max_of_nonneg _ _ (pow_nonneg hb.le k)]
  exact max_le (paidLift.trans (le_max_left _ _))
    ((max_le paidTest (rowPrice k hJ y hy)).trans (le_max_right _ _))

#print axioms native_translated_parameter_row_price

private theorem native_normal_synthesis_basis (μ : ℝ) (f : Eu n → Eu (criticalDim n))
    (ν : Fin q → Eu n → Eu (criticalDim n)) (x : Eu n) (i : Fin q) :
    normalRowSynthesis μ f ν x (EuclideanSpace.basisFun (Fin q) ℝ i)=
      normalizedNormalShapeRow μ f (ν i) x := by
  rw [normalRowSynthesis_apply,Finset.sum_eq_single i]
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) i * normalizedNormalShapeRow μ f (ν i) x a b = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · intro k _ hki
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) k * normalizedNormalShapeRow μ f (ν k) x a b = 0
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, hki]
  · simp

private theorem native_physical_rows_of_synthesis_one_jet
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ)
    (f fbar : Eu n → Eu (criticalDim n))
    (ν moved : Fin q → Eu n → Eu (criticalDim n)) (x : Eu n) (C : ℝ) (hC : 0≤C)
    (paid : ∀ v : Eu q, ‖v‖≤1 →
      DifferentiableAt ℝ (fun y => (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y) v) x ∧
      ‖(normalRowSynthesis μ fbar moved x-normalRowSynthesis μ f ν x) v‖≤C ∧
      ‖fderiv ℝ (fun y => (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y) v) x‖≤C) :
    let old := fun y => nativePhysicalRowAssembly j
      (fun i => normalizedNormalShapeRow μ f (ν i) y)
    let updated := fun y => nativePhysicalRowAssembly j
      (fun i => normalizedNormalShapeRow μ fbar (moved i) y)
    DifferentiableAt ℝ (updated-old) x ∧
      ‖updated x-old x‖≤‖nativePhysicalRowAssembly (q:=q) j‖*C ∧
      ‖fderiv ℝ (updated-old) x‖≤‖nativePhysicalRowAssembly (q:=q) j‖*C := by
  intro old updated
  let H := fun y i => normalizedNormalShapeRow μ fbar (moved i) y-normalizedNormalShapeRow μ f (ν i) y
  have read (i : Fin q) : (fun y => H y i)=fun y =>
      (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y)
        (EuclideanSpace.basisFun (Fin q) ℝ i) := by
    funext y
    rw [ContinuousLinearMap.sub_apply,native_normal_synthesis_basis,native_normal_synthesis_basis]
  have components (i : Fin q) : DifferentiableAt ℝ (fun y => H y i) x ∧
      ‖H x i‖≤C ∧ ‖fderiv ℝ (fun y => H y i) x‖≤C := by
    have got := paid (EuclideanSpace.basisFun (Fin q) ℝ i) (by simp)
    refine ⟨?_,?_,?_⟩
    · rw [read i]
      exact got.1
    · rw [congrFun (read i) x]
      exact got.2.1
    · rw [read i]
      exact got.2.2
  let DH : Eu n →L[ℝ] (Fin q → ShapeOperator.RowForm (Eu n)) :=
    ContinuousLinearMap.pi fun i => fderiv ℝ (fun y => H y i) x
  have derivative : HasFDerivAt H DH x := hasFDerivAt_pi.mpr fun i => (components i).1.hasFDerivAt
  have values : ‖H x‖≤C := (pi_norm_le_iff_of_nonneg hC).mpr fun i => (components i).2.1
  have derivatives : ‖DH‖≤C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro v hv
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    change ‖fderiv ℝ (fun y => H y i) x v‖≤C
    have bound := ((fderiv ℝ (fun y => H y i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (components i).2.2 (norm_nonneg v))
    simpa only [hv,mul_one] using bound
  let A := nativePhysicalRowAssembly (q:=q) j
  have same : updated-old=A ∘ H := by
    funext y
    exact (A.map_sub _ _).symm
  have all := A.hasFDerivAt.comp x derivative
  refine ⟨?_,?_,?_⟩
  · rw [same]
    exact all.differentiableAt
  · change ‖(updated-old) x‖≤_
    rw [same]
    exact (A.le_opNorm (H x)).trans (mul_le_mul_of_nonneg_left values (norm_nonneg A))
  · rw [same,all.fderiv]
    exact (A.opNorm_comp_le DH).trans (mul_le_mul_of_nonneg_left derivatives (norm_nonneg A))

private theorem native_transported_shape_columns
    (f fbar : Eu n → Eu (criticalDim n)) (μ : ℝ) (hμ : μ≠0)
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q) :
    let u := μ⁻¹ • (fbar-f)
    (fun i => ShapeResponse.transportedColumn f u μ (physicalShapeColumns frame strength i))=
      physicalShapeColumns (carrierTransportedFrame f fbar frame) strength := by
  intro u
  have update : f+μ • u=fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ,one_smul]
    abel
  exact congrArg (fun g => physicalShapeColumns
    (carrierTransportedFrame f g frame) strength) update

private theorem native_comparison_row_sampling_radius
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ δ>0, δ≤1 ∧ δ≤a/6 ∧
      ∀ (f fbar : Eu n → Eu (criticalDim n)) (μ : ℝ), 0<μ → μ≤1 →
      ∀ (O : Set (Eu n)), IsOpen O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ i,ContDiffOn ℝ 1 (ν i) O) →
      (∀ i y,y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈O, fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → sampledThirdNorm f x≤R →
      ‖fderiv ℝ u x‖≤δ → ‖ShapeResponse.rawHessian u x‖≤δ →
      sampledThirdNorm u x≤δ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      ‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η := by
  obtain ⟨K,hK,buy⟩ := native_comparison_synthesis_one_jet (n:=n) (q:=q) B a R ha
  let assembly := nativePhysicalRowAssembly (q:=q) j
  let cost := ‖assembly‖*K
  have cn : 0≤cost := mul_nonneg assembly.opNorm_nonneg hK.le
  let δ := min 1 (min (a/6) (η/(2*(cost+1))))
  have hd : 0<δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have dOne : δ≤1 := min_le_left _ _
  have da : δ≤a/6 := (min_le_right _ _).trans (min_le_left _ _)
  have small : cost*δ<η := by
    have cap : δ≤η/(2*(cost+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have paid := (le_div_iff₀ (show 0<2*(cost+1) by positivity)).mp cap
    nlinarith only [paid,hd,cn,hη]
  refine ⟨δ,hd,dOne,da,?_⟩
  intro f fbar μ hμ hμOne O opened u rf ru frame strength ν rν normal x hx first
    oldSecond oldThird smallFirst smallSecond smallThird cols old updated oldReg
  have entries := buy f fbar μ δ hμ hμOne hd.le dOne da O opened rf ru ν rν normal x hx
    first oldSecond oldThird smallFirst smallSecond smallThird cols
  have whole := native_physical_rows_of_synthesis_one_jet j μ f fbar ν
    (fun i => ShapeResponse.transportedColumn f u μ (ν i)) x (K*δ)
    (mul_nonneg hK.le hd.le) entries
  have moved := native_transported_shape_columns f fbar μ hμ.ne' frame strength
  change (fun i => ShapeResponse.transportedColumn f u μ (ν i))=
    physicalShapeColumns (carrierTransportedFrame f fbar frame) strength at moved
  have movedAt (i : Fin q) : ShapeResponse.transportedColumn f u μ (ν i) =
      physicalShapeColumns (carrierTransportedFrame f fbar frame) strength i := congrFun moved i
  simp only [movedAt] at whole
  change DifferentiableAt ℝ (updated-old) x ∧ ‖updated x-old x‖≤‖assembly‖*(K*δ) ∧
    ‖fderiv ℝ (updated-old) x‖≤‖assembly‖*(K*δ) at whole
  have fee : ‖assembly‖*(K*δ)<η := by simpa only [cost,mul_assoc] using small
  have updatedReg : DifferentiableAt ℝ updated x := by
    simpa only [sub_add_cancel] using whole.1.add oldReg
  refine ⟨whole.2.1.trans_lt fee,?_⟩
  rw [← fderiv_sub updatedReg oldReg]
  exact whole.2.2.trans_lt fee

section Physical

variable {«ι» M : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace ((CriticalEmbedding.E n)) M] [IsManifold 𝓘(ℝ,(CriticalEmbedding.E n)) ∞ M]
local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

private theorem native_raw_stage_width_cap
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {v : ℝ // 0<v}} {hs : (s:ℝ)≤1}
    {B : ℕ → TransferBlock} {metric : CriticalEmbedding.Reference.Draft.Metric n M}
    {Fstar : M→Y} {σ : ℝ} (r : ℕ) (mult K η : ℝ) (hm : 0<mult) (hK : 0≤K) (hη : 0<η) :
    let cap := fixedSourceThreshold (mult*(1+K)) (physicalFeedbackMargin r) (min 1 η)
    0<cap ∧ cap<1 ∧ ∀ (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard A c s hs B metric Fstar σ r p → (B r).ε=blockExponent r/2048 →
      p.amplitude≤cap → ∀ x : ℝ,blockExponent r≤x →
      let h := p.amplitude
      let β := p.width*h^(B r).ε
      let ell := Real.sqrt (h^x)
      let d := mult*ell
      0<d ∧ d≤β ∧ (1+K)*(d/β)≤min 1 η := by
  intro cap
  have hk : 0≤mult*(1+K) := mul_nonneg hm.le (by linarith)
  obtain ⟨pos,one,buy⟩ := fixedSourceThreshold_spec hk (physicalFeedbackMargin_pos r) (lt_min zero_lt_one hη)
  refine ⟨pos,one,?_⟩
  intro p std exp small x hx h β ell d
  have hh : 0<h := p.positive
  have hb : 0<β := mul_pos p.width_pos (Real.rpow_pos_of_pos hh _)
  have he : 0<ell := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hd : 0<d := mul_pos hm he
  have hβ : β=h^(p.incomingExponent+(B r).ε) := (Real.rpow_add hh _ _).symm
  have hroot : ell=h^(x/2) := by
    change Real.sqrt (h^x)=_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have ratio : ell/β≤h^(physicalFeedbackMargin r) := by
    rw [hroot,hβ,←Real.rpow_sub hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh p.small.le (by linarith only [std.feedback_margin exp,hx])
  have load := buy h 1 hh small zero_lt_one le_rfl 1 le_rfl (mult*(1+K)) hk le_rfl
  have weighted : (1+K)*(d/β)≤min 1 η := calc
    _ = (mult*(1+K))*(ell/β) := by dsimp only [d]; ring
    _ ≤ (mult*(1+K))*h^(physicalFeedbackMargin r) := mul_le_mul_of_nonneg_left ratio hk
    _ ≤ _ := by
      rw [mul_comm (mult*(1+K))]
      simpa only [one_mul,pow_one] using load
  have ratioOne : d/β≤1 := (le_mul_of_one_le_left (div_nonneg hd.le hb.le) (by linarith : 1≤1+K)).trans
    (weighted.trans (min_le_left _ _))
  exact ⟨hd,(div_le_one hb).mp ratioOne,weighted⟩

#print axioms native_raw_stage_width_cap


/-- A single finite-order price for the actual placed mean, purchased after
that mean and before the observing width. -/
private theorem native_placed_mean_observation_prices
    (A : BufferedScalarAtlas «ι» n M) (center : «ι» → X) (scale : {r : ℝ // 0 < r})
    (Pglobal : Convergence.QuarticMeanField n M) (m : ℕ) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ δ : ℝ, 0 ≤ δ →
      let cap := max p (∑ j : Fin (m+3), δ^j.val * p)
      ∀ i z, z ∈ A.observationSet center scale i →
        let obs := A.nativeCharts center scale i
        Endpoint.meanObservationPrice (Pglobal.field ∘ (obs.symm : X → M)) z m δ ≤ cap ∧
        Convergence.NativePacketBound obs z (m+2) δ Pglobal.field cap := by
  classical
  let obs := A.nativeCharts center scale
  let body := A.observationSet center scale
  let fieldAt := fun i => Pglobal.field ∘ ((obs i).symm : X → M)
  have compact (i : «ι») : IsCompact (body i) :=
    nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) (center i) scale
  have inside (i : «ι») : body i ⊆ (obs i).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (center i) scale
  have smoothAt (i : «ι») (z : X) (hz : z ∈ body i) : ContDiffAt ℝ ∞ (fieldAt i) z :=
    (Pglobal.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (center i) scale) (inside i hz))).contDiffAt
  obtain ⟨p,hp,jet⟩ := Convergence.exists_compact_coefficient_jet_price body compact fieldAt smoothAt 0 (m+3)
  refine ⟨p,hp,?_⟩
  intro δ hδ cap i z hz
  have point : ‖fieldAt i z‖ ≤ p := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using jet i 0 (Nat.zero_le _) z hz
  have fee : Endpoint.meanObservationPrice (fieldAt i) z m δ ≤ cap := by
    apply max_le_max point
    apply Finset.sum_le_sum
    intro l _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ _)
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [Nat.add_zero] using jet i (l.val+1) (by have hl := l.isLt; omega) z hz
  have measured := Endpoint.nativePacketBound_meanObservation Pglobal (obs i) z (inside i hz) m δ hδ
  exact ⟨fee,measured.1.trans fee,fun k hk => (measured.2 k hk).trans fee⟩

#print axioms native_placed_mean_observation_prices

private theorem sampled_displacement_all_orders (A : BufferedScalarAtlas «ι» n M)
    (t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0 ≤ Hu ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius → ∀ (F W : M → Y)
      (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let u := μ⁻¹ • (fbar-f)
      ∀ x ∈ A.observationSet c s i,
        (‖fderiv ℝ u x‖ ≤ t ∧ ‖ShapeResponse.rawHessian u x‖ ≤ t ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ t) ∧
        ∀ k ≤ N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu := by
  obtain ⟨ρ,hρ,hρ1,raw⟩ := A.exists_common_lowPosition_radius (F := Y) ht
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro m N
  obtain ⟨C,hC,high⟩ := exists_smoothed_displacement_first_array_gain A m (N+1)
  refine ⟨max C t,hC.trans (le_max_left ..),?_⟩
  intro c s hs μ b hμ hb hb1 hbuf F W hW low «D» i pair Fbar f fbar u x hx
  let E := A.nativeCharts c s i
  let SW := A.smoothMap c s m b W
  let U := SW ∘ (E.symm : X → M)
  have smooth := A.smoothMap_contMDiff c s m b hW
  have reg : ContDiffAt ℝ ∞ U x := ((smooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
    (nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hx))).contDiffAt
  have eq : pair.1 = SW := (A.smoothMap_eq_physical c s m hb W).symm
  have centered : u = U-fun _ ↦ U 0 := by
    change μ⁻¹ • (nativePosition (installedPosition F pair.1 ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s -
      nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) = _
    rw [eq]
    funext y
    change μ⁻¹ • ((s : ℝ)⁻¹ • ((F (E.symm y)+((s : ℝ)*μ) • SW (E.symm y))-
      (F ((A.chart i).symm (c i))+((s : ℝ)*μ) • SW ((A.chart i).symm (c i))))-
      (s : ℝ)⁻¹ • (F (E.symm y)-F ((A.chart i).symm (c i)))) = U y-U 0
    have origin : E.symm (0 : X) = (A.chart i).symm (c i) := by
      change (A.chart i).symm (c i+(s : ℝ) • (0:X)) = _
      rw [smul_zero,add_zero]
    change _ = SW (E.symm y)-SW (E.symm (0:X))
    rw [origin,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,
      smul_smul,smul_smul,← mul_inv_rev,inv_mul_cancel₀ (mul_ne_zero s.property.ne' hμ.ne'),one_smul]
  have jets (j : ℕ) (hj : 1 ≤ j) : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j U x := by
    have sj : ContDiffAt ℝ j U x := reg.of_le (by simp)
    rw [centered,iteratedFDeriv_sub_apply sj contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (U 0),
      Pi.zero_apply,sub_zero]
  have li := (raw c s hs m b hb hbuf W hW low).2
  have lowTable := (A.lowPosition_norm_le_iff c s SW smooth ht.le).mp li.le
  have pay (j : ℕ) (hj : 1 ≤ j) (top : j ≤ 3) : ‖iteratedFDeriv ℝ j u x‖ ≤ t := by
    rw [jets j hj]
    exact lowTable i j top x hx
  have h₁ : ‖fderiv ℝ u x‖ ≤ t := by simpa only [norm_iteratedFDeriv_one] using pay 1 (by decide) (by decide)
  have bounds := ShapeResponse.raw_jet_norms u x
  have h₂ := bounds.1.le.trans (pay 2 (by decide) (by decide))
  have h₃ := bounds.2.le.trans (pay 3 (by decide) (by decide))
  refine ⟨⟨h₁,h₂,h₃⟩,?_⟩
  intro k hk
  cases k with
  | zero =>
    simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using h₂.trans (le_max_right C t)
  | succ l =>
    have gain := high c s hs b hb hb1 hbuf W hW (l+2) (by omega) (by omega) i x hx
    have H : ‖iteratedFDeriv ℝ (l+1) (ShapeResponse.rawHessian u) x‖ = ‖iteratedFDeriv ℝ (l+3) U x‖ := by
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv,jets (l+3) (by omega)]
    rw [H]
    have fee := (mul_le_mul_of_nonneg_left (low.trans hρ1) hC).trans_eq (mul_one C)
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one] using gain.trans (fee.trans (le_max_left C t))
-- This identity holds on the whole chart-coordinate type, so every
-- derivative field below is transported as a function, not at one point.
private theorem native_centered_position_eq
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (i : «ι») :
    nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s =
      nativeReferenceMap A c s F i - fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) := by
  funext y
  exact smul_sub (s:ℝ)⁻¹ _ _

private theorem native_divided_displacement_first_eq
    (f fbar : Eu n → Eu (criticalDim n)) (v vbar : Eu (criticalDim n)) (μ : ℝ) :
    fderiv ℝ (μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v))) =
      fderiv ℝ (μ⁻¹ • (fbar-f)) := by
  have centered : μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v)) =
      fun y => (μ⁻¹ • (fbar-f)) y-μ⁻¹ • (vbar-v) := by
    funext y
    change μ⁻¹ • ((fbar y-vbar)-(f y-v))=μ⁻¹ • (fbar y-f y)-μ⁻¹ • (vbar-v)
    rw [←smul_sub]
    congr 1
    abel
  funext y
  rw [centered,fderiv_sub_const]

private theorem native_reference_smooth_on_chart
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F)
    (i : «ι») (O : Set (Eu n)) (inside : O⊆(A.nativeCharts c s i).target) :
    ContDiffOn ℝ ∞ (nativeReferenceMap A c s F i) O := by
  intro y hy
  have coordinate := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) (inside hy)
  exact (((hF.contMDiffAt.comp y coordinate).contDiffAt).const_smul ((s:ℝ)⁻¹)).contDiffWithinAt

-- First select the row tolerance, then use the original smoothed
-- displacement theorem to buy its actual low-position radius. The
-- resulting radius precedes the state, its amplitude and its width.
-- R remains an honest early material price: its old-map/column entries
-- below must be paid by that same material, not by a later compactness choice.
private theorem native_actual_state_row_sampling_radius
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O → fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨δ,hd,_,_,rowPrice⟩ := native_comparison_row_sampling_radius
    (q:=q) j B a R η ha hη
  obtain ⟨ρ,hρ,hρOne,orderPrice⟩ := sampled_displacement_all_orders A δ hd
  refine ⟨ρ,hρ,hρOne,?_⟩
  intro m N
  obtain ⟨Hu,hHu,samplePrice⟩ := orderPrice m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF p low «D» i pair Fbar f fbar u O opened inside
    frame strength ν regular normal x hx xO first oldSecond oldThird cols old updated oldReg
  have hFbar : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fbar :=
    physicalComparison_contMDiff A s μ m b F p.position hF p.smooth «D»
  have rf : ContDiffOn ℝ ∞ f O := native_reference_smooth_on_chart A c s F hF i O inside
  have rb : ContDiffOn ℝ ∞ fbar O := native_reference_smooth_on_chart A c s Fbar hFbar i O inside
  have ru : ContDiffOn ℝ ∞ u O := (rb.sub rf).const_smul μ⁻¹
  let f₀ := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let fb₀ := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let u₀ := μ⁻¹ • (fb₀-f₀)
  have oldCenter : f₀=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have newCenter : fb₀=fbar-fun _ => (s:ℝ)⁻¹ • Fbar ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s Fbar i
  have firstEq : fderiv ℝ u₀=fderiv ℝ u := by
    dsimp only [u₀]
    rw [oldCenter,newCenter]
    exact native_divided_displacement_first_eq f fbar _ _ μ
  have hessianEq : ShapeResponse.rawHessian u₀=ShapeResponse.rawHessian u := by
    unfold ShapeResponse.rawHessian
    rw [firstEq]
  have sampled := samplePrice c s hs μ b hμ hb hbOne hbuf F p.position p.smooth low «D» i x hx
  change (‖fderiv ℝ u₀ x‖≤δ ∧ ‖ShapeResponse.rawHessian u₀ x‖≤δ ∧
    ‖fderiv ℝ (ShapeResponse.rawHessian u₀) x‖≤δ) ∧
    (∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u₀) x‖≤Hu) at sampled
  rw [firstEq,hessianEq] at sampled
  refine ⟨?_,sampled.2⟩
  exact rowPrice f fbar μ hμ hμOne O opened (rf.of_le (by simp)) (ru.of_le (by simp))
    frame strength regular normal x xO first oldSecond oldThird
    sampled.1.1 sampled.1.2.1 sampled.1.2.2 cols oldReg

-- Consume the same low-class purchase already used by the installation.
-- Its constants are retained; the only new choice is a smaller positive
-- radius, still before all subsequent states, widths and references.
/-- The original low-class book and the actual terminal material prices
select one positive low radius before every smoothing and derivative order.
The same state and demand give the comparison class, the complete physical
row and its true first derivative, at every original observed point. -/
theorem exists_same_low_class_shape_sampling
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (L α ρ₀ R η : ℝ) (hα : 0<α) (hρ₀ : 0<ρ₀) (hρ₀One : ρ₀≤1)
    (book : UniformPhysicalComparisonLowJets g A (1/2) L α ρ₀)
    (oneR : 1≤R) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤ρ₀ ∧ ρ≤1 ∧
      ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      (∀ x v,|originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c s (1/2) F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)),
      PhysicalComparisonLowJets A c s m b μ L α F p.position «D» ∧
      ∀ (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨ρ₁,hρ₁,_,orderBuy⟩ := native_actual_state_row_sampling_radius
    (q:=q) A j L α R η hα hη
  let ρ := min ρ₀ ρ₁
  have ρpos : 0<ρ := lt_min hρ₀ hρ₁
  have ρold : ρ≤ρ₀ := min_le_left _ _
  have ρnew : ρ≤ρ₁ := min_le_right _ _
  refine ⟨ρ,ρpos,ρold,ρold.trans hρ₀One,?_⟩
  intro m N
  obtain ⟨Hu,hHu,buy⟩ := orderBuy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF relative source p low «D»
  have physical := book F hF relative c s hs source μ hμ hμOne
    p.position p.smooth (low.trans ρold) m b hb hbuf «D»
  refine ⟨physical,?_⟩
  intro i pair Fbar f fbar u O opened inside frame strength ν regular normal x hx xO cols old updated oldReg
  let fc := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered : fc=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have df : fderiv ℝ fc=fderiv ℝ f := by
    funext y
    rw [centered]
    change fderiv ℝ (fun z => f z - (s:ℝ)⁻¹ • F ((A.chart i).symm (c i))) y = _
    rw [fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc=ShapeResponse.rawHessian f := congrArg (fderiv ℝ) df
  have first : fderiv ℝ f x∈firstJets L α := by
    have raw := physical.referenceFirst i x hx
    change fderiv ℝ fc x∈firstJets L α at raw
    simpa only [df] using raw
  have rawNorms := ShapeResponse.raw_jet_norms fc x
  have oldJets := source i x hx
  have halfR : (1:ℝ)/2≤R := (by norm_num : (1:ℝ)/2≤1).trans oneR
  have two : ‖ShapeResponse.rawHessian f x‖≤R := by
    rw [←ddf]
    exact rawNorms.1.le.trans (oldJets.1.trans halfR)
  have three : ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R := by
    rw [←ddf]
    exact rawNorms.2.le.trans (oldJets.2.trans halfR)
  exact buy c s hs μ b hμ hμOne hb hbOne hbuf F hF p (low.trans ρnew) «D» i
    O opened inside frame strength regular normal x hx xO first two three cols oldReg


end Physical

section PerformedReferenceMaterials

universe vMat uMat
variable {J m : ℕ} {M : Type uMat} {«ι» : Type vMat}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]

/-- The same applied last waveform and its already purchased frame budget
pay the old map and all physical columns on the original samples. The
reference's absolute second and third rows are those of the performed history. -/
theorem performed_reference_material_rows
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {v : ℝ // 0 < v})
    (F : ℕ → M → E (criticalDim n)) (i : «ι») {z : E n}
    {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {sl : ℕ → ℝ}
    {T : TerminalFourierData Reg Res Mode (E n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (E n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q m
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    {F₀ E₀ Vr R : ℝ} (ops : TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr)
    (one : 1 ≤ J) (oneR : 1 ≤ R) (readerR : Vr ≤ R)
    (low : NativeReferenceSecondThird A c s (1/2) (F (m+1)))
    (O Z : Set (E n)) (observed : Z ⊆ A.observationSet c s i)
    (dom : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) O app.window.domain)
    (seen : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) Z app.window.observations) :
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (m+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let ν := physicalShapeColumns frame strength
    (∀ x ∈ Z, ‖ShapeResponse.rawHessian f x‖ ≤ R ∧ ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) ∧
    (∀ j, ContDiffOn ℝ ∞ (ν j) O) ∧
    (∀ j, ∀ x ∈ O, ν j x ∈ firstJetNormal (fderiv ℝ f x)) ∧
    ∀ j, ∀ x ∈ Z, ‖ν j x‖ ≤ R ∧ ‖fderiv ℝ (ν j) x‖ ≤ R := by
  classical
  intro shift f frame strength ν
  let fc := nativePosition (F (m+1) ∘ ((A.chart i).symm : E n → M)) (c i) s
  let off := (s : ℝ)⁻¹ • F (m+1) ((A.chart i).symm (c i))
  have centered : fc = fun y ↦ f y - off := by funext y; exact smul_sub _ _ _
  have df : fderiv ℝ fc = fderiv ℝ f := by funext x; rw [centered, fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc = ShapeResponse.rawHessian f :=
    congrArg (fderiv ℝ) df
  have dShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have col := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed ops.reader
  obtain ⟨_, _, arrays⟩ := lastWave_native_arrays app
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have jet := low i x (observed hx)
    have norms := ShapeResponse.raw_jet_norms fc x
    have halfR : (1:ℝ)/2 ≤ R := (by norm_num : (1:ℝ)/2 ≤ 1).trans oneR
    simpa only [ddf] using And.intro (norms.1.le.trans (jet.1.trans halfR))
      (norms.2.le.trans (jet.2.trans halfR))
  · intro j
    exact (ops.frameReg.comp dShift.contDiffOn dom).clm_apply
      ((ops.strengthReg.comp dShift.contDiffOn dom).clm_apply contDiffOn_const)
  · intro j x hx
    rw [← df, (arrays x (dom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro j x hx
    let v := terminalCarrierColumn app.window app.frame j
    have h₀ := (col j).2.2 0 (Nat.zero_le _) (shift x) (seen hx)
    have h₁ := (col j).2.2 1 one (shift x) (seen hx)
    change ‖v (shift x)‖ ≤ R ∧ ‖fderiv ℝ (fun y ↦ v (lastWaveOffset app.window.center (c i) s + y)) x‖ ≤ R
    rw [fderiv_comp_add_left]
    constructor
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_zero] using h₀
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] using h₁

end PerformedReferenceMaterials


section AppliedMeanChart

-- A chart translation changes only the value of the position field.
-- Use a lambda here so that the derivative rule sees a constant offset.
private theorem native_centered_first_eq
    {g f : Eu n → Eu (criticalDim n)} {v : Eu (criticalDim n)}
    (h : g = f - fun _ => v) : fderiv ℝ g = fderiv ℝ f := by
  funext y
  rw [h]
  change fderiv ℝ (fun z => f z - v) y = _
  rw [fderiv_sub_const]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ((CriticalEmbedding.E n)) M] [IsManifold 𝓘(ℝ,(CriticalEmbedding.E n)) ∞ M]

private def native_rescaled_mean_chart
    {F «G» : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)} {σ τ : ℝ}
    («D» : NormalMeanChart S q F e σ) (a : ℝ) (ha : a≠0) (globalMap : «G»=a • F)
    (scale : τ=a*σ) : NormalMeanChart S q «G» e τ := by
  let f := F ∘ (e.symm : Eu n → M)
  have scaled : «G» ∘ (e.symm : Eu n → M)=a • f := by rw [globalMap] <;> rfl
  have range (L : Eu n →L[ℝ] Eu (criticalDim n)) :
      LinearMap.range (a • L).toLinearMap=LinearMap.range L.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨a • v,L.map_smul a v⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨a⁻¹ • v,?_⟩
      change a • L (a⁻¹ • v)=L v
      rw [map_smul,smul_smul,mul_inv_cancel₀ ha,one_smul]
  have sameNormal (x : Eu n) : firstJetNormal (fderiv ℝ (a • f) x)=firstJetNormal (fderiv ℝ f x) := by
    rw [fderiv_const_smul_field a]
    change (LinearMap.range (a • (fderiv ℝ f x)).toLinearMap)ᗮ=_
    exact congrArg (fun V : Submodule ℝ (Eu (criticalDim n)) ↦ Vᗮ) (range (fderiv ℝ f x))
  have second (x v w : Eu n) : nativeSecondFormArray (a • f) x v w=a • nativeSecondFormArray f x v w := by
    change (firstJetNormal (fderiv ℝ (a • f) x)).starProjection (fderiv ℝ (fderiv ℝ (a • f)) x v w)=_
    rw [sameNormal,fderiv_const_smul_field a,fderiv_const_smul_field a]
    exact map_smul _ a (fderiv ℝ (fderiv ℝ f) x v w)
  refine {
    domain := «D».domain, openDomain := «D».openDomain, inside := «D».inside
    support := «D».support, compact := «D».compact, buffered := «D».buffered
    stress := «D».stress, metric := «D».metric, frame := «D».frame, row := «D».row, forcing := «D».forcing
    metricSmooth := «D».metricSmooth, rowSmooth := «D».rowSmooth, frameSmooth := «D».frameSmooth
    forcingSmooth := «D».forcingSmooth, positive := «D».positive, onto := «D».onto, vanishes := «D».vanishes
    normal := ?_, shape := ?_ }
  · intro x hx v
    change «D».frame x v ∈ firstJetNormal (fderiv ℝ («G» ∘ (e.symm : Eu n → M)) x)
    rw [scaled,sameNormal]
    exact «D».normal x hx v
  · intro x hx v w
    change «D».row x («D».stress.symm (symmetricSquareProduct (Eu n) v w)) =
      τ⁻¹ • («D».frame x).adjoint (nativeSecondFormArray («G» ∘ (e.symm : Eu n → M)) x v w)
    have factor : (a*σ)⁻¹*a=σ⁻¹ := by simp [mul_inv_rev,mul_assoc,ha]
    rw [scaled,second,map_smul,smul_smul,scale,factor]
    exact «D».shape x hx v w

private theorem native_transported_mean_domain
    {F₀ F₁ : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)} {μ : ℝ}
    (old : NormalMeanChart S q F₀ e μ) (Z : Set (Eu n))
    (sample : Z ⊆ old.domain) (body : old.support ⊆ Z)
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 < β)
    (rf : ContDiffOn ℝ ∞ (F₀ ∘ (e.symm : Eu n → M)) old.domain)
    (rb : ContDiffOn ℝ ∞ (F₁ ∘ (e.symm : Eu n → M)) old.domain)
    (rframe : ContDiffOn ℝ ∞ frame old.domain) (re : ContDiffOn ℝ ∞ strength old.domain) :
    let f := F₀ ∘ (e.symm : Eu n → M)
    let fbar := F₁ ∘ (e.symm : Eu n → M)
    let updated := carrierTransportedFrame f fbar frame
    let newRow := physicalMaterialShapeRow old.stress μ fbar updated strength
    (∀ x ∈ Z, ∀ v, a*‖v‖ ≤ ‖fderiv ℝ f x v‖) →
    (∀ x ∈ Z, ‖fderiv ℝ fbar x-fderiv ℝ f x‖ ≤ a/48) →
    (∀ x ∈ Z, ∀ v : Eu q, β*‖v‖ ≤ ‖normalRowSynthesis μ fbar (physicalShapeColumns updated strength) x v‖) →
    ∃ newChart : NormalMeanChart S q F₁ e μ,
      Z ⊆ newChart.domain ∧ newChart.domain ⊆ old.domain ∧ newChart.support=old.support ∧ newChart.stress=old.stress ∧
      newChart.metric=old.metric ∧ newChart.forcing=old.forcing ∧ newChart.row=newRow ∧
      newChart.frame=fun y ↦ (updated y).comp (strength y) := by
  classical
  intro f fbar updated newRow floor gap synthesis
  let g := fderiv ℝ f
  let d := fun x ↦ fderiv ℝ fbar x-g x
  have rg : ContDiffOn ℝ ∞ g old.domain := rf.fderiv_of_isOpen old.openDomain (m:=∞) (by simp)
  have rd : ContDiffOn ℝ ∞ d old.domain := (rb.fderiv_of_isOpen old.openDomain (m:=∞) (by simp)).sub rg
  have hmargin : ContinuousOn (fun x ↦ a/12-‖d x‖) old.domain := continuousOn_const.sub rd.continuousOn.norm
  obtain ⟨U,_,openU,keepU,inOld,_,_,guard⟩ :=
    exists_terminal_operator_buffer old.openDomain sample old.compact body g g
      (fun x ↦ a/12-‖d x‖) rg.continuousOn rg.continuousOn hmargin ha ha
      (show 0<a/24 by positivity) floor floor (fun x hx ↦ by
        have h : ‖d x‖ ≤ a/48 := gap x hx
        linarith)
  have proj : ContDiffOn ℝ ∞ (fun x ↦ (firstJetNormal (g x)).starProjection) U := by
    intro x hx
    exact (UniformPolar.contDiffAt_normalProjection (g x) (a/2) (half_pos ha)
      (guard x hx).1).comp_contDiffWithinAt x ((rg.mono inOld) x hx)
  let pair := fun x ↦ (g x,d x)
  have fields : ContDiffOn ℝ ∞ pair U := (rg.mono inOld).prodMk (rd.mono inOld)
  have rem : ContDiffOn ℝ ∞ (UniformPolar.transportRemainder ∘ pair) U := by
    intro x hx
    have det := (guard x hx).2.2
    have tiny : ‖d x‖ ≤ (a/2)/6 := by
      change (a/24)/2 ≤ a/12-‖d x‖ at det
      linarith
    exact (UniformPolar.contDiffAt_transportRemainder (g x) (d x) (a/2) (half_pos ha)
      (guard x hx).1 tiny).comp_contDiffWithinAt x (fields x hx)
  have rawPolar : (fun x ↦ actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection (firstJetNormal (g x)).starProjection) =
      (fun x ↦ UniformPolar.transportRemainder (pair x)+(firstJetNormal (g x)).starProjection) := by
    funext x
    have sum : g x+d x=fderiv ℝ fbar x := by dsimp only [d]; abel
    simp only [UniformPolar.transportRemainder,pair,sum,sub_add_cancel]
  have movedReg : ContDiffOn ℝ ∞ updated U := by
    change ContDiffOn ℝ ∞ (fun x ↦ (actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection
      (firstJetNormal (g x)).starProjection).comp (frame x)) U
    have reg : ContDiffOn ℝ ∞ (fun x ↦ actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection
        (firstJetNormal (g x)).starProjection) U := by
      rw [rawPolar]
      exact rem.add proj
    exact reg.clm_comp (rframe.mono inOld)
  have movedNormal : ∀ x ∈ U, ∀ v, updated x (strength x v) ∈ firstJetNormal (fderiv ℝ fbar x) := by
    intro x _ v
    change actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have cols := terminalSource_components openU μ fbar updated strength (rb.mono inOld)
    movedReg (re.mono inOld) movedNormal
  have rowReg := physicalMaterialShapeRow_smooth old.stress μ fbar updated strength cols
  have synReg : ContDiffOn ℝ ∞ (normalRowSynthesis μ fbar (physicalShapeColumns updated strength)) U := by
    apply ContDiffOn.sum (s := Finset.univ)
    intro i _
    let coord : Eu q →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap
    exact (ContinuousLinearMap.smulRightL ℝ (Eu q) (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) coord).contDiff.comp_contDiffOn (cols i)
  let syn := normalRowSynthesis μ fbar (physicalShapeColumns updated strength)
  obtain ⟨Ω,_,op,keep,sub,_,_,openFloor⟩ := exists_terminal_operator_buffer openU keepU old.compact
    body syn syn (fun _ ↦ (1:ℝ)) synReg.continuousOn synReg.continuousOn continuousOn_const
    hβ hβ zero_lt_one synthesis synthesis (fun _ _ ↦ le_rfl)
  have inside := sub.trans inOld
  have source : PhysicalShapeRowSource μ (β/2) fbar updated strength Ω :=
    ⟨half_pos hβ,fun x hx ↦ rb.contDiffAt (old.openDomain.mem_nhds (inside hx)),fun x hx ↦ (openFloor x hx).1⟩
  let newChart : NormalMeanChart S q F₁ e μ := {
    domain := Ω
    openDomain := op
    inside := inside.trans old.inside
    support := old.support
    compact := old.compact
    buffered := body.trans keep
    stress := old.stress
    metric := old.metric
    row := newRow
    frame := fun y ↦ (updated y).comp (strength y)
    forcing := old.forcing
    metricSmooth := old.metricSmooth.mono inside
    rowSmooth := rowReg.mono sub
    frameSmooth := (movedReg.mono sub).clm_comp (re.mono inside)
    forcingSmooth := old.forcingSmooth.mono inside
    positive := fun y hy ↦ old.positive y (inside hy)
    onto := source.material_onto old.stress
    vanishes := fun y hy ↦ old.vanishes y (inside hy)
    normal := fun x hx ↦ movedNormal x (sub hx)
    shape := fun x hx ↦ physicalMaterialShapeRow_read old.stress μ fbar updated strength (source.regular x hx) }
  exact ⟨newChart,keep,inside,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {«ι» : Type*} [Fintype «ι»] {J steps : ℕ}
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private abbrev nativeComparisonFirstAtRadius
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (L a r : ℝ) : Prop :=
  ∀ (m : ℕ) (c : «ι» → Eu n) (s : {t : ℝ // 0<t}), (s:ℝ)≤1 →
  ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
  ∀ (F : M → Eu (criticalDim n)), ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
  (∀ x v, |originalResidual g F x v v| ≤ (1/2:ℝ)*g.inner x v v) →
  NativeReferenceSecondThird A c s (1/2) F →
  ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r →
  ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)) (i : «ι»),
  let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
  let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
  let f := nativeReferenceMap A c s F i
  let fbar := nativeReferenceMap A c s Fbar i
  ∀ x∈A.observationSet c s i,
    fderiv ℝ f x∈firstJets L a ∧ ‖fderiv ℝ (μ⁻¹ • (fbar-f)) x‖≤a/48

#print axioms nativeComparisonFirstAtRadius

private theorem native_performed_comparison_mean_chart_at_column_bounds
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (L a rBase R κ η : ℝ)
    (ha : 0<a) (hr : 0<rBase) (hr1 : rBase≤1) (book : UniformPhysicalComparisonLowJets g A (1/2) L a rBase)
    (oneR : 1≤R) (hk : 0<κ) (hη : 0<η) :
    ∃ r : ℝ, 0<r ∧ (r≤rBase ∧ nativeComparisonFirstAtRadius g A L a r) ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ {J steps : ℕ} {Ord Res Ax Mode Site Reg Donor Copy : Type*}
      [Fintype Reg] [Fintype Donor] [Fintype Copy]
      {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)]
      [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)],
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    (∀ k : Fin q, ∀ y ∈ app.window.observations,
      ‖terminalCarrierColumn app.window app.frame k y‖ ≤ R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖ ≤ R) →
    ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain →
    ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let f := nativeReferenceMap A c s Fstar i
    let fbar := nativeReferenceMap A c s Fbar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let moved := carrierTransportedFrame f fbar frame
    ∀ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (Z : Set (Eu n)),
    old.stress=j → EqOn old.frame (fun y ↦ (frame y).comp (strength y)) old.domain →
    old.support⊆Z → Z⊆old.domain → Z⊆A.observationSet c s i → MapsTo shift old.domain app.window.domain → MapsTo shift Z app.window.observations →
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  obtain ⟨δ,hδ,hδa,payFloor⟩ := exists_terminal_sampled_comparison_floor (n:=n) (q:=q) L a R (κ/2) ha (half_pos hk)
  obtain ⟨rMotion,hMotion,_,buyMotion⟩ := sampled_displacement_all_orders A δ hδ
  obtain ⟨rRow,hRow,inBase,_,buyRows⟩ := exists_same_low_class_shape_sampling (q:=q) g A j L a rBase R η ha hr hr1 book oneR hη
  have firstAt : nativeComparisonFirstAtRadius g A L a (min rRow rMotion) := by
    intro m c s hs μ b hm hm1 hb hb1 buffer F hF relative source p hp «D» i pair Fbar f fbar x hx
    have low : ‖p.low A c s‖≤rBase := hp.trans ((min_le_left rRow rMotion).trans inBase)
    have physical := book F hF relative c s hs source μ hm hm1 p.position p.smooth low m b hb buffer «D»
    let fc := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
    let bc := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
    have fcEq := native_centered_position_eq A c s F i
    have bcEq := native_centered_position_eq A c s Fbar i
    have df : fderiv ℝ fc=fderiv ℝ f := native_centered_first_eq fcEq
    have cd : fderiv ℝ (μ⁻¹ • (bc-fc))=fderiv ℝ (μ⁻¹ • (fbar-f)) := by
      rw [bcEq,fcEq]
      exact native_divided_displacement_first_eq f fbar _ _ μ
    obtain ⟨_,_,motion⟩ := buyMotion m 0
    have measured := (motion c s hs μ b hm hb hb1 buffer F p.position p.smooth
      (hp.trans (min_le_right rRow rMotion)) «D» i x hx).1
    have hsmall : ‖fderiv ℝ (μ⁻¹ • (bc-fc)) x‖≤δ := measured.1
    constructor
    · rw [←df]
      exact physical.referenceFirst i x hx
    · rw [←cd]
      exact hsmall.trans hδa
  refine ⟨min rRow rMotion,lt_min hRow hMotion,⟨(min_le_left ..).trans inBase,firstAt⟩,?_⟩
  intro m N
  obtain ⟨Hu,hHu,rows⟩ := buyRows m N
  obtain ⟨_,_,motion⟩ := buyMotion m 0
  refine ⟨Hu,hHu,?_⟩
  intro J steps Ord Res Ax Mode Site Reg Donor Copy instReg instDonor instCopy W instNorm instInner instComplete
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e points frameSmooth strengthSmooth hF relative source tol gain gainTol read tolSmall model p hp
    b hb hb1 buffer «D» pair Fbar f fbar shift frame strength moved oldPhysical Z hj frameRead body sample observed dom seen
  let old : NormalMeanChart S q ((s:ℝ)⁻¹ • Fstar) e μ :=
    native_rescaled_mean_chart oldPhysical (s:ℝ)⁻¹ (inv_ne_zero s.property.ne') rfl
      (by rw [←mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul])
  have stressEq : old.stress=j := hj
  have frames : EqOn old.frame (fun y ↦ (frame y).comp (strength y)) old.domain := frameRead
  have hm : 0<μ := app.shape.valid.μ_pos
  have hm1 : μ≤1 := app.shape.valid.μ_le
  obtain ⟨physical,rowAt⟩ := rows c s hs μ b hm hm1 hb hb1 buffer Fstar hF relative source p (hp.trans (min_le_left ..)) «D»
  have fReg := native_reference_smooth_on_chart A c s Fstar hF i old.domain old.inside
  have fbReg := native_reference_smooth_on_chart A c s Fbar physical.comparisonSmooth i old.domain old.inside
  let u := μ⁻¹ • (fbar-f)
  have uReg : ContDiffOn ℝ ∞ u old.domain := (fbReg.sub fReg).const_smul μ⁻¹
  let fc := nativePosition (Fstar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let bc := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have fcEq := native_centered_position_eq A c s Fstar i
  have bcEq := native_centered_position_eq A c s Fbar i
  have df : fderiv ℝ fc=fderiv ℝ f := native_centered_first_eq fcEq
  have df₂ : fderiv ℝ (fderiv ℝ fc)=fderiv ℝ (fderiv ℝ f) := congrArg (fderiv ℝ) df
  have shReg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have rf₀ : ContDiffOn ℝ ∞ frame old.domain := frameSmooth.comp shReg.contDiffOn dom
  have re₀ : ContDiffOn ℝ ∞ strength old.domain := strengthSmooth.comp shReg.contDiffOn dom
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  have colsReg (k : Fin q) : ContDiffOn ℝ ∞ (physicalShapeColumns frame strength k) old.domain :=
    rf₀.clm_apply (re₀.clm_apply contDiffOn_const)
  have colsNormal (k : Fin q) (x) (hx : x∈old.domain) :
      physicalShapeColumns frame strength k x ∈ firstJetNormal (fderiv ℝ f x) := by
    rw [←df,(arrays x (dom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have hess (x) (hx : x∈Z) : ‖ShapeResponse.rawHessian f x‖≤R ∧
      ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R := by
    have hff : ShapeResponse.rawHessian fc=ShapeResponse.rawHessian f := df₂
    have low := source i x (observed hx)
    have eqs := ShapeResponse.raw_jet_norms fc x
    have hR : (1/2:ℝ)≤R := (by norm_num : (1/2:ℝ)≤1).trans oneR
    simpa only [hff] using And.intro (eqs.1.le.trans (low.1.trans hR)) (eqs.2.le.trans (low.2.trans hR))
  have colBound (k : Fin q) (x) (hx : x∈Z) : ‖physicalShapeColumns frame strength k x‖≤R ∧
      ‖fderiv ℝ (physicalShapeColumns frame strength k) x‖≤R := by
    let v := terminalCarrierColumn app.window app.frame k
    change ‖v (shift x)‖≤R ∧ ‖fderiv ℝ (fun y ↦ v (lastWaveOffset app.window.center (c i) s+y)) x‖≤R
    rw [fderiv_comp_add_left]
    exact points k (shift x) (seen hx)
  have first (x) (hx : x∈Z) : fderiv ℝ f x∈firstJets L a := by
    rw [←df]
    exact physical.referenceFirst i x (observed hx)
  have oldFloor (x) (hx : x∈Z) (v : Eu q) : (κ/2)*‖v‖ ≤ ‖normalRowSynthesis μ f (physicalShapeColumns frame strength) x v‖ := by
    have paid := lastWave_reference_floor app read tolSmall model x (seen hx) v
    change (κ/2)*‖v‖ ≤ ‖normalRowSynthesis μ fc (physicalShapeColumns frame strength) x v‖ at paid
    simpa only [normalRowSynthesis_apply,normalizedNormalShapeRow,nativeSecondFormArray,df,df₂] using paid
  have cd : fderiv ℝ (μ⁻¹ • (bc-fc))=fderiv ℝ u := by
    rw [bcEq,fcEq]
    exact native_divided_displacement_first_eq f fbar _ _ μ
  have cd₂ : ShapeResponse.rawHessian (μ⁻¹ • (bc-fc))=ShapeResponse.rawHessian u := congrArg (fderiv ℝ) cd
  have small (x) (hx : x∈Z) : ‖fderiv ℝ u x‖≤δ ∧ ‖ShapeResponse.rawHessian u x‖≤δ ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖≤δ := by
    have bill := (motion c s hs μ b hm hb hb1 buffer Fstar p.position p.smooth (hp.trans (min_le_right ..)) «D» i x (observed hx)).1
    change ‖fderiv ℝ (μ⁻¹ • (bc-fc)) x‖≤δ ∧ ‖ShapeResponse.rawHessian (μ⁻¹ • (bc-fc)) x‖≤δ ∧ ‖fderiv ℝ (ShapeResponse.rawHessian (μ⁻¹ • (bc-fc))) x‖≤δ at bill
    simpa only [cd,cd₂] using bill
  have newFloor := payFloor f fbar μ hm hm1 old.domain Z old.openDomain sample fReg uReg
    (fun x hx ↦ ⟨first x hx,hess x hx⟩) small frame strength colsReg colsNormal colBound oldFloor
  have gap (x) (hx : x∈Z) : ‖fderiv ℝ fbar x-fderiv ℝ f x‖≤a/48 := by
    have nb := old.openDomain.mem_nhds (sample hx)
    have d₁ := (fbReg.contDiffAt nb).differentiableAt (by simp)
    have d₀ := (fReg.contDiffAt nb).differentiableAt (by simp)
    have eq : μ • fderiv ℝ u x=fderiv ℝ fbar x-fderiv ℝ f x := by
      change μ • fderiv ℝ (μ⁻¹ • (fbar-f)) x=_
      rw [fderiv_const_smul (d₁.sub d₀) μ⁻¹,fderiv_sub d₁ d₀,smul_smul,mul_inv_cancel₀ hm.ne',one_smul]
    rw [←eq,norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm1).trans ((small x hx).1.trans hδa)
  obtain ⟨updated,inD,subD,sameSupport,sameStress,sameMetric,sameForcing,sameRow,sameFrame⟩ :=
    native_transported_mean_domain (F₁:=(s:ℝ)⁻¹ • Fbar) old Z sample body frame strength a ((κ/2)/2) ha (half_pos (half_pos hk)) fReg fbReg
      rf₀ re₀ (fun x hx ↦ (first x hx).2) gap newFloor
  rw [stressEq] at sameRow
  have oldEq : EqOn old.row (physicalMaterialShapeRow j μ f frame strength) old.domain := by
    intro x hx
    have actual : PhysicalRowReading old.stress μ f frame strength old.row x := by
      intro v w
      simpa only [frames hx] using old.shape x hx v w
    rw [←stressEq]
    exact actual.eq_material (fReg.contDiffAt (old.openDomain.mem_nhds hx))
  let physicalChart : NormalMeanChart S q Fbar e ((s:ℝ)*μ) :=
    native_rescaled_mean_chart updated (s:ℝ) s.property.ne'
      (by rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]) rfl
  refine ⟨physicalChart,inD,subD,sameSupport,sameStress,sameMetric,sameForcing,sameFrame,sameRow,?_⟩
  intro x hx
  change (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧ _
  have hnear := oldEq.eventuallyEq_of_mem (old.openDomain.mem_nhds (sample hx))
  have reg := ((old.rowSmooth.contDiffAt (old.openDomain.mem_nhds (sample hx))).differentiableAt (by simp)).congr_of_eventuallyEq hnear.symm
  have paid := rowAt i old.domain old.openDomain old.inside frame strength (fun t ↦ (colsReg t).of_le (by simp)) colsNormal x (observed hx) (sample hx) (fun t ↦ colBound t x hx) reg
  rw [sameRow,hnear.eq_of_nhds,hnear.fderiv_eq]
  exact paid


/-- The applied terminal waveform and the original low-class book select
one radius before all smoothing orders. The resulting mean chart belongs
to the actual comparison map at physical amplitude s*μ. Its metric,
forcing and compact support are retained from the original chart. -/
theorem exists_performed_comparison_normal_mean_chart
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (L a rBase R κ η : ℝ)
    (ha : 0<a) (hr : 0<rBase) (hr1 : rBase≤1) (book : UniformPhysicalComparisonLowJets g A (1/2) L a rBase)
    (oneR : 1≤R) (hk : 0<κ) (hη : 0<η) :
    ∃ r : ℝ, 0<r ∧ r≤rBase ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ∀ (F₀ E₀ Vr : ℝ), TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr → 1≤J → Vr≤R →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let f := nativeReferenceMap A c s Fstar i
    let fbar := nativeReferenceMap A c s Fbar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let moved := carrierTransportedFrame f fbar frame
    ∀ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (Z : Set (Eu n)),
    old.stress=j → EqOn old.frame (fun y ↦ (frame y).comp (strength y)) old.domain →
    old.support⊆Z → Z⊆old.domain → Z⊆A.observationSet c s i → MapsTo shift old.domain app.window.domain → MapsTo shift Z app.window.observations →
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  obtain ⟨r,hr',rle,atOrder⟩ := native_performed_comparison_mean_chart_at_column_bounds
    (q:=q) g A j L a rBase R κ η ha hr hr1 book oneR hk hη
  refine ⟨r,hr',rle.1,?_⟩
  intro m N
  obtain ⟨Hu,hHu,applyAt⟩ := atOrder m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e F₀ E₀ Vr ops one bound
  have points (k : Fin q) (y) (hy : y ∈ app.window.observations) :
      ‖terminalCarrierColumn app.window app.frame k y‖≤R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖≤R := by
    have jb := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
      app.shape.valid.openDomain app.shape.valid.observed ops.reader k
    constructor
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_zero] using jb.2.2 0 (Nat.zero_le _) y hy
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using jb.2.2 1 one y hy
  exact applyAt (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) c s hs F i z debit sl T data mat hist sh C amp fee err prev app points
    ops.frameReg ops.strengthReg

private theorem native_compact_nominal_dual_floor
    {I : Type*} [Finite I] {P : I → Type*} [∀ i, TopologicalSpace (P i)]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (K : ∀ i, Set (P i)) (compact : ∀ i, IsCompact (K i))
    (row : ∀ i, P i → S →L[ℝ] Eu q) (continuousRow : ∀ i, ContinuousOn (row i) (K i))
    (onto : ∀ i x, x∈K i → Surjective (row i x)) :
    ∃ α : ℝ, 0<α ∧ ∀ i x, x∈K i → ∀ A : S →L[ℝ] Eu q, ‖A-row i x‖≤α → ∀ v : Eu q, α*‖v‖ ≤ ‖(innerSL ℝ v).comp A‖ := by
  classical
  let rows : Set (S →L[ℝ] Eu q) := ⋃ i, (row i) '' K i
  have hc : IsCompact rows := isCompact_iUnion fun i ↦ (compact i).image_of_continuousOn (continuousRow i)
  let test := fun z : (S →L[ℝ] Eu q) × Eu q ↦ ‖(innerSL ℝ z.2).comp z.1‖
  let compose := ContinuousLinearMap.compL ℝ S (Eu q) ℝ
  have innerContinuous : Continuous (fun z : (S →L[ℝ] Eu q) × Eu q ↦ innerSL ℝ z.2) := (innerSL ℝ (E:=Eu q)).continuous.comp continuous_snd
  have cont : Continuous test := ((compose.continuous.comp innerContinuous).clm_apply continuous_fst).norm
  have positive (z : (S →L[ℝ] Eu q) × Eu q) (hz : z∈rows ×ˢ Metric.sphere (0:Eu q) 1) : 0<test z := by
    obtain ⟨A,v⟩ := z
    obtain ⟨i,x,hx,he⟩ := Set.mem_iUnion.mp hz.1
    have hA : Surjective A := he ▸ onto i x hx
    obtain ⟨s,hs⟩ := hA v
    have unit : ‖v‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    apply norm_pos_iff.mpr
    intro zero
    have ev := congrArg (fun L : StrongDual ℝ S ↦ L s) zero
    change inner ℝ v (A s)=0 at ev
    rw [hs,real_inner_self_eq_norm_sq,unit] at ev
    norm_num at ev
  obtain ⟨t,ht,lower⟩ := (hc.prod (isCompact_sphere (0:Eu q) 1)).exists_forall_le' cont.continuousOn positive
  refine ⟨t/2,half_pos ht,?_⟩
  intro i x hx A gap v
  let B := row i x
  have paid : t*‖v‖ ≤ ‖(innerSL ℝ v).comp B‖ := by
    by_cases hv : v=0
    · simpa only [hv,norm_zero,mul_zero] using (norm_nonneg ((innerSL ℝ (0:Eu q)).comp B))
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖=1 := norm_smul_inv_norm hv
    have hb : B∈rows := Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩
    have h := lower (B,u) ⟨hb,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩
    change t ≤ ‖(innerSL ℝ u).comp B‖ at h
    have scale : (innerSL ℝ u).comp B = ‖v‖⁻¹ • (innerSL ℝ v).comp B := by
      ext s
      exact real_inner_smul_left v (B s) _
    have nv := norm_pos_iff.mpr hv
    rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nv),←div_eq_inv_mul] at h
    exact (le_div_iff₀ nv).mp h
  let ξ := innerSL ℝ v
  have normGap : ‖B-A‖≤t/2 := by rw [norm_sub_rev]; exact gap
  have delta : ‖ξ.comp (B-A)‖≤‖v‖*(t/2) := (ξ.opNorm_comp_le _).trans (by
    rw [show ‖ξ‖=‖v‖ from innerSL_apply_norm ℝ v]
    exact mul_le_mul_of_nonneg_left normGap (norm_nonneg _))
  have split : ξ.comp B=ξ.comp (B-A)+ξ.comp A := by
    apply ContinuousLinearMap.ext
    intro s
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_sub,sub_add_cancel]
  have tri := norm_add_le (ξ.comp (B-A)) (ξ.comp A)
  rw [←split] at tri
  change t*‖v‖ ≤ ‖ξ.comp B‖ at paid
  change t/2*‖v‖ ≤ ‖ξ.comp A‖
  nlinarith only [paid,tri,delta]

private theorem terminal_model_stress_pairing
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : HeldShapeTensor n q) (v : Eu q) :
    (innerSL ℝ v).comp (terminalTensorStressRead j T) =
      integerFeedbackStressRead j (normalHessianPair v T) := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand (z : Eu q) : inner ℝ v z = ∑ i, v i * z i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply] <;> ring
  have tensor : normalHessianPair v T = ∑ i, v i • normalHessianPair (e i) T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    change inner ℝ v (T x y) = ∑ i, v i * inner ℝ (e i) (T x y)
    simpa only [e, EuclideanSpace.basisFun_inner] using expand (T x y)
  apply ContinuousLinearMap.ext
  intro u
  change inner ℝ v (terminalTensorStressRead j T u) = _
  rw [expand, tensor, map_sum] <;>
    simp only [map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      e, terminalTensorStressRead_coordinate, smul_eq_mul]

private theorem terminal_tensor_floor_from_full_stress
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (α : ℝ) (hα : 0 < α) :
    let κ := α / (1 + ‖integerFeedbackStressRead j‖)
    0 < κ ∧ ∀ T : HeldShapeTensor n q,
      (∀ v : Eu q, α * ‖v‖ ≤ ‖(innerSL ℝ v).comp (terminalTensorStressRead j T)‖) →
      ∀ v : Eu q, κ * ‖v‖ ≤ ‖normalHessianPair v T‖ := by
  intro κ
  let R := integerFeedbackStressRead j
  have positive : 0 < 1 + ‖R‖ := by positivity
  refine ⟨div_pos hα positive, ?_⟩
  intro T floor v
  have bound := floor v
  rw [terminal_model_stress_pairing j T v] at bound
  have h := bound.trans (R.le_opNorm (normalHessianPair v T))
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (show ‖R‖ ≤ 1 + ‖R‖ by linarith) (norm_nonneg _))
  calc
    κ * ‖v‖ = (α * ‖v‖) / (1 + ‖R‖) := by dsimp only [κ, R]; ring
    _ ≤ ‖normalHessianPair v T‖ := (div_le_iff₀ positive).mpr (by simpa only [mul_comm (1 + ‖R‖)] using h')

/-- The fixed paid/weak output split used by the complete packet. -/
private def native_packet_order_split {h m r : ℕ}
    (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
    Eu h ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m ⊕ Unit) × Eu r) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (labels.trans (Equiv.sumAssoc (Fin m) Unit (Fin r)).symm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp (p:=2) (𝕜:=ℝ)
      (α:=fun _ : (Fin m ⊕ Unit) ⊕ Fin r => ℝ))

/-- The exact named output isometry, retaining the original weak bases. -/
private def native_named_packet_change {h m r N : ℕ}
    (olds news : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (W : Submodule ℝ (Eu N))
    (oldB newB : Eu r ≃ₗᵢ[ℝ] W) : Eu h ≃ₗᵢ[ℝ] Eu h :=
  ((native_packet_order_split olds).trans (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m ⊕ Unit)))
    (oldB.trans newB.symm))).trans (native_packet_order_split news).symm

open CriticalEmbedding.Coefficients.NativeStress in
/-- The same complete packet in two named normal coordinates differs by
one Euclidean output isometry. This isometry is fixed before the two
component operators and every stress on which they are evaluated. -/
private theorem native_complete_packet_output_isometry {N m h r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (Eu N)) (oldB newB : Eu r ≃ₗᵢ[ℝ] W) :
    ∃ U : Eu h ≃ₗᵢ[ℝ] Eu h, (∀ («G» : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) (t : V),
      U ((EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator oldNames oldB «G» R t)) =
        (EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator newNames newB «G» R t)) ∧
      U=native_named_packet_change oldNames newNames W oldB newB := by
  classical
  let read (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
      Eu h ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m ⊕ Unit) × Eu r) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (labels.trans (Equiv.sumAssoc (Fin m) Unit (Fin r)).symm)).trans
      (PiLp.sumPiLpEquivProdLpPiLp (p := 2) (𝕜 := ℝ)
        (α := fun _ : (Fin m ⊕ Unit) ⊕ Fin r => ℝ))
  let middle := LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m ⊕ Unit))) (oldB.trans newB.symm)
  refine ⟨((read oldNames).trans middle).trans (read newNames).symm, ?_,rfl⟩
  intro «G» R t
  let out (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : Eu r ≃ₗᵢ[ℝ] W) :=
    (EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator labels b «G» R t)
  let u := read oldNames (out oldNames oldB)
  let v := read newNames (out newNames newB)
  have normal (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : Eu r ≃ₗᵢ[ℝ] W) :
      (read labels (out labels b)).snd = b.symm (R t) := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    funext k
    change out labels b (labels.symm (.inr (.inr k))) = _
    simpa [out, completePacketOperator, labels.apply_symm_apply, EuclideanSpace.basisFun_inner] using
      (b.symm.inner_map_map (b ((EuclideanSpace.basisFun (Fin r) ℝ) k)) (R t)).symm
  apply (read newNames).injective
  change read newNames ((read newNames).symm (middle u)) = v
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (EuclideanSpace.equiv (Fin m ⊕ Unit) ℝ).injective
    funext k
    rcases k with k | ⟨⟩
    · change out oldNames oldB (oldNames.symm (.inl k)) =
        out newNames newB (newNames.symm (.inl k))
      simp [out, completePacketOperator]
    · change out oldNames oldB (oldNames.symm (.inr (.inl ()))) =
        out newNames newB (newNames.symm (.inr (.inl ())))
      simp [out, completePacketOperator]
  · change newB.symm (oldB u.snd) = v.snd
    dsimp only [u, v]
    rw [normal oldNames oldB, normal newNames newB, oldB.apply_symm_apply]

#print axioms native_complete_packet_output_isometry

private theorem terminal_dual_floor_of_output_isometry
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (α : ℝ) (nominal actual : S →L[ℝ] Eu q)
    (U : Eu q ≃ₗᵢ[ℝ] Eu q)
    (pay : ∀ A : S →L[ℝ] Eu q, ‖A - nominal‖ ≤ α →
      ∀ w : Eu q, α * ‖w‖ ≤ ‖(innerSL ℝ w).comp A‖)
    (fit : ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp actual - nominal‖ ≤ α) :
    ∀ v : Eu q, α * ‖v‖ ≤ ‖(innerSL ℝ v).comp actual‖ := by
  intro v
  have bound := pay _ fit (U v)
  have same : (innerSL ℝ (U v)).comp
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp actual) =
      (innerSL ℝ v).comp actual := by
    apply ContinuousLinearMap.ext
    intro z
    change inner ℝ (U v) (U (actual z)) = inner ℝ v (actual z)
    exact U.inner_map_map v (actual z)
  simpa only [U.norm_map, same] using bound

private theorem surjective_nominal_tensor_floor_in_output_coordinates
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q)
    (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (onto : ∀ l x, x∈core l → Surjective (nominal l x)) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧ ∀ l x, x∈core l →
      ∀ (T : HeldShapeTensor n q) (U : Eu q ≃ₗᵢ[ℝ] Eu q),
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp (terminalTensorStressRead j T)
        - nominal l x‖≤α →
      ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  classical
  obtain ⟨α,hα,payDual⟩ := native_compact_nominal_dual_floor core compact nominal regular onto
  obtain ⟨hκ,payTensor⟩ := terminal_tensor_floor_from_full_stress (q:=q) j α hα
  refine ⟨α,hα,α/(1+‖integerFeedbackStressRead j‖),hκ,?_⟩
  intro l x hx T U fit
  exact payTensor T (terminal_dual_floor_of_output_isometry α
    (nominal l x) (terminalTensorStressRead j T) U (payDual l x hx) fit)

private theorem selected_nominal_tensor_floor
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (pivot : Piece → S →L[ℝ] Eu q) (pivotOnto : ∀ l, Surjective (pivot l))
    (selected : ∀ l x, x∈core l → (GlobalEmbedding.Upgrade.rankQBlockA (pivot l) (nominal l x)).IsInvertible) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧ ∀ l x, x∈core l → ∀ T : HeldShapeTensor n q,
      ‖terminalTensorStressRead j T - nominal l x‖≤α →
      ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  classical
  have onto (l : Piece) (x : Mark l) (hx : x∈core l) : Surjective (nominal l x) := by
    have top : (pivot l).range=⊤ := LinearMap.range_eq_top.mpr (pivotOnto l)
    have rank := GlobalEmbedding.Upgrade.rankQSchur_finrank_range (pivot l) (nominal l x) (selected l x hx)
    have full : Module.finrank ℝ (pivot l).range=Module.finrank ℝ (Eu q) := by simp [top]
    rw [full] at rank
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact (Submodule.finrank_le _).antisymm (by omega)
  obtain ⟨α,hα,payDual⟩ := native_compact_nominal_dual_floor core compact nominal regular onto
  obtain ⟨hκ,payTensor⟩ := terminal_tensor_floor_from_full_stress (q:=q) j α hα
  refine ⟨α,hα,α/(1+‖integerFeedbackStressRead j‖),hκ,?_⟩
  intro l x hx T close
  exact payTensor T (payDual l x hx (terminalTensorStressRead j T) close)

/-- The row of the performed reference map is the physical row of the same
applied waveform when both use the same center. -/
private theorem native_same_center_performed_physical_row
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (c : «ι» → Eu n) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (hc : app.window.center = c i) :
    let f := nativeReferenceMap A c s (F (steps+1)) i
    ∀ y∈app.window.domain, physicalMaterialShapeRow j app.window.μ f (terminalCarrierFrame app.window app.frame)
      (terminalHeldStrength app.frame app.window.C) y=terminalPhysicalShape j app.window app.frame y ∧
      ∀ v : Eu q, terminalCarrierFrame app.window app.frame y v ∈ firstJetNormal (fderiv ℝ f y) := by
  intro f
  let fc := nativePosition (F (steps+1) ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered := native_centered_position_eq A c s (F (steps+1)) i
  have df : fderiv ℝ fc = fderiv ℝ f := native_centered_first_eq centered
  have off : lastWaveOffset app.window.center (c i) s = 0 := by
    simp only [lastWaveOffset,hc,sub_self,smul_zero]
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  intro y hy
  have h := arrays y (show lastWaveOffset app.window.center (c i) s + y ∈ app.window.domain by
    rwa [off,zero_add])
  let g := app.window.old+app.window.Z
  have jets : fderiv ℝ f y = fderiv ℝ g y ∧
      fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := by
    change fderiv ℝ fc y = fderiv ℝ g (lastWaveOffset app.window.center (c i) s+y) ∧
      fderiv ℝ (fderiv ℝ fc) y = fderiv ℝ (fderiv ℝ g) (lastWaveOffset app.window.center (c i) s+y) at h
    simpa only [df,off,zero_add] using h
  constructor
  · ext σ k
    change integerFeedbackStressRead j
        (normalizedNormalShapeRow app.window.μ f (terminalCarrierColumn app.window app.frame k) y) σ =
      integerFeedbackStressRead j
        (normalizedNormalShapeRow app.window.μ g (terminalCarrierColumn app.window app.frame k) y) σ
    simp only [normalizedNormalShapeRow,nativeSecondFormArray,jets.1,jets.2]
  · intro v
    rw [jets.1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ g y)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _

#print axioms native_same_center_performed_physical_row

/-- The polar carries the entire old orthonormal frame onto the new normal.
The actual terminal reader on that normal returns all its gained coordinates. -/
theorem native_terminal_full_normal_coordinates
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f) (cap : w.μ*(p.firsts:ℝ) ≤ p.elliptic/6)
    (y : Eu n) (hy : y ∈ w.domain) :
    ∀ z ∈ firstJetNormal (fderiv ℝ (w.old+w.Z) y), ∃ u : Eu q,
      terminalCarrierFrame w f y u = z ∧ ‖u‖ = ‖z‖ ∧
      ∀ i, (terminalCarrierReader w f y z) i = f.gain w.C i y * u i := by
  let scaledDerivative := fderiv ℝ (w.μ⁻¹ • w.Z) y
  let A := fderiv ℝ w.old y
  let K₀ := firstJetNormal A
  let K₁ := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  have size : ‖scaledDerivative‖ ≤ p.firsts := by
    simpa only [scaledDerivative,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      h.firstDisplacement.2 0 (Nat.zero_le _) y hy
  have small := (mul_le_mul_of_nonneg_left size h.valid.μ_pos.le).trans cap
  have update : w.old+w.μ • (w.μ⁻¹ • w.Z) = w.old+w.Z := by
    rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  have df := (h.nativeOldSmooth.contDiffAt (h.valid.openDomain.mem_nhds hy)).differentiableAt (by simp)
  have du := (h.displacementSmooth.contDiffAt (h.valid.openDomain.mem_nhds hy)).differentiableAt (by simp)
  have derivative : fderiv ℝ (w.old+w.Z) y = A + w.μ • scaledDerivative := by
    rw [← update]
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  have gap : ‖K₁.starProjection - K₀.starProjection‖ < 1 := by
    change ‖(firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection - K₀.starProjection‖ < 1
    have project := congrArg (fun L : Eu n →L[ℝ] Eu k => (firstJetNormal L).starProjection) derivative
    rw [project]
    have pos := p.elliptic_pos
    have estimate := normal_projection_gap A scaledDerivative p.elliptic w.μ pos h.valid.μ_pos.le (h.lower y hy)
      (show w.μ * ‖scaledDerivative‖ ≤ p.elliptic/2 by linarith)
    have bound := mul_le_mul_of_nonneg_right small (show 0 ≤ 3/p.elliptic by positivity)
    have half : (p.elliptic/6)*(3/p.elliptic) = 1/2 := by field_simp [pos.ne'] <;> ring
    exact (estimate.trans bound).trans_lt (by rw [half]; norm_num)
  let polar := actualNormalPolarEquiv K₁ K₀ gap
  have mem (v : Eu q) : f.frame y v ∈ K₀ := by
    change f.frame y v ∈ firstJetNormal (fderiv ℝ w.old y)
    rw [← h.frameImage y hy]
    exact ⟨v,rfl⟩
  let old (v : Eu q) : K₀ := ⟨f.frame y v,mem v⟩
  have moved (v : Eu q) : terminalCarrierFrame w f y v = (polar (old v) : Eu k) := by
    change actualPolarOperator K₁.starProjection K₀.starProjection (old v : Eu k) = _
    rw [← actualNormalPolarEquiv_operator K₁ K₀ gap]
    simp [polar,ContinuousLinearMap.comp_apply]
  intro z hz
  let t : K₀ := polar.symm ⟨z,hz⟩
  have ht : (t : Eu k) ∈ LinearMap.range (f.frame y).toLinearMap := by
    rw [h.frameImage y hy]
    exact t.property
  obtain ⟨u,hu⟩ := ht
  have oldEq : old u = t := Subtype.ext hu
  have hu' : terminalCarrierFrame w f y u = z := by
    rw [moved,oldEq]
    exact congrArg Subtype.val (polar.apply_symm_apply ⟨z,hz⟩)
  have pair (v : Eu q) : inner ℝ (terminalCarrierFrame w f y v) z = inner ℝ v u := by
    rw [← hu',moved,moved]
    change inner ℝ (polar (old v)) (polar (old u)) = _
    rw [polar.inner_map_map]
    exact (f.frame y).inner_map_map v u
  refine ⟨u,hu',?_,?_⟩
  · rw [← hu',moved]
    change ‖u‖ = ‖polar (old u)‖
    rw [polar.norm_map]
    exact ((f.frame y).norm_map u).symm
  · intro i
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    rw [← EuclideanSpace.basisFun_inner (terminalCarrierReader w f y z) i]
    change inner ℝ e (terminalCarrierReader w f y z) = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have col : (terminalCarrierReader w f y).adjoint e = terminalCarrierFrame w f y (f.gain w.C i y • e) := by
      have v : (terminalCarrierReader w f y).adjoint e = terminalCarrierFrame w f y
          (terminalHeldStrength f w.C y e) := by
        simpa only [e,EuclideanSpace.basisFun_apply,terminalCarrierColumn] using
          terminalCarrier_reader_column w f h.valid.μ_pos i y
      exact v.trans (congrArg (terminalCarrierFrame w f y) (terminalHeldStrength_basis f w.C y i))
    rw [col,pair,real_inner_smul_left,EuclideanSpace.basisFun_inner]

/-- The paid modeled tensor and its residual measure every coordinate of
this actual normalized ambient second fundamental form in the terminal frame. -/
theorem native_terminal_full_normal_shape_reading
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f) (cap : w.μ*(p.firsts:ℝ) ≤ p.elliptic/6)
    (y : Eu n) (hy : y ∈ w.domain) (a b : Eu n) :
    ∃ u : Eu q, terminalCarrierFrame w f y u = w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b ∧
      ‖u‖ = ‖w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b‖ ∧
      ∀ i, ((shapeResidual w f y + terminalShapeModel w f y) a b) i = f.gain w.C i y * u i := by
  let z := fderiv ℝ (fderiv ℝ (w.old+w.Z)) y a b
  let N := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  have normal : w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b ∈ N :=
    N.smul_mem _ (N.orthogonalProjectionOnto z).property
  obtain ⟨u,move,norm,coords⟩ := native_terminal_full_normal_coordinates h cap y hy _ normal
  refine ⟨u,move,norm,?_⟩
  have absorb : terminalCarrierReader w f y (N.starProjection z) = terminalCarrierReader w f y z :=
    congrArg (fun B : Eu k →L[ℝ] Eu q => B z) (terminalCarrierReader_comp_normalProjection w f h.valid.μ_pos y)
  have eq : (shapeResidual w f y + terminalShapeModel w f y) a b =
      terminalCarrierReader w f y (w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b) := by
    change (w.μ⁻¹ • terminalCarrierReader w f y z - terminalShapeModel w f y a b) +
      terminalShapeModel w f y a b = terminalCarrierReader w f y (w.μ⁻¹ • N.starProjection z)
    rw [sub_add_cancel,map_smul,absorb]
  intro i
  rw [eq]
  exact coords i

#print axioms native_terminal_full_normal_shape_reading

/-- Recover the ambient second fundamental form of the map actually performed by
this history from the full model plus residual, on its original centered room. -/
theorem native_performed_full_normal_shape_recovery
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0 < r})
    (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (hc : app.window.center = c i) (cap : app.window.μ*(sh.firsts:ℝ) ≤ sh.elliptic/6) :
    let w := app.window
    let fr := app.frame
    let ref := nativeReferenceMap A c s (F (steps+1)) i
    ∀ y ∈ w.domain, ∀ a b : Eu n,
      w.μ⁻¹ • nativeSecondFormArray ref y a b = terminalCarrierFrame w fr y
        (nativeHeldReciprocal fr w.C y ((shapeResidual w fr y + terminalShapeModel w fr y) a b)) := by
  classical
  intro w fr ref y hy a b
  let fc := nativePosition (F (steps+1) ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered := native_centered_position_eq A c s (F (steps+1)) i
  have df : fderiv ℝ fc = fderiv ℝ ref := native_centered_first_eq centered
  have off : lastWaveOffset app.window.center (c i) s = 0 := by
    simp only [lastWaveOffset,hc,sub_self,smul_zero]
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  have jets := arrays y (show lastWaveOffset app.window.center (c i) s + y ∈ app.window.domain by
    simpa only [off,zero_add] using hy)
  let g := w.old+w.Z
  change fderiv ℝ fc y = fderiv ℝ g (lastWaveOffset app.window.center (c i) s+y) ∧
    fderiv ℝ (fderiv ℝ fc) y = fderiv ℝ (fderiv ℝ g) (lastWaveOffset app.window.center (c i) s+y) at jets
  simp only [off,zero_add,df] at jets
  have same : nativeSecondFormArray ref y a b = nativeSecondFormArray g y a b := by
    simp only [nativeSecondFormArray,jets.1,jets.2]
  let B := (shapeResidual w fr y + terminalShapeModel w fr y) a b
  obtain ⟨u,rep,_,coord⟩ := native_terminal_full_normal_shape_reading app.shape cap y hy a b
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand (v : Eu q) : (∑ i, v i • e i) = v := e.sum_repr v
  have gained : B = terminalHeldStrength fr w.C y u := by
    calc
      B = ∑ l, B l • e l := (expand B).symm
      _ = ∑ l, u l • terminalHeldStrength fr w.C y (e l) := by
        apply Finset.sum_congr rfl
        intro l _
        change ((shapeResidual w fr y + terminalShapeModel w fr y) a b) l • e l = _
        rw [coord l]
        simp only [e,terminalHeldStrength_basis,smul_smul,mul_comm]
      _ = terminalHeldStrength fr w.C y (∑ l, u l • e l) := by rw [map_sum]; simp only [map_smul]
      _ = terminalHeldStrength fr w.C y u := congrArg _ (expand u)
  change w.μ⁻¹ • nativeSecondFormArray ref y a b = terminalCarrierFrame w fr y (nativeHeldReciprocal fr w.C y B)
  rw [same,gained,native_held_strength_reciprocal fr w.C app.shape.valid.C_ge y
    (fun l => app.shape.cutoff_range l y hy)]
  exact rep.symm

#print axioms native_performed_full_normal_shape_recovery

open CriticalEmbedding.Installation.DonorGramJets (nativeScale)

/-- The compact interval belongs to the held coefficient before any terminal
waveform is selected.  The same price applies to every admissible gain field. -/
theorem exists_native_held_inverse_jet_price (J : ℕ) (C B : ℝ) (large : 1 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (O S : Set (Eu n)) (g : Eu n → ℝ), IsOpen O → S ⊆ O →
      (∀ y ∈ O, C⁻¹ ≤ g y) → JetBudget J nativeScale O S g B →
      JetBudget J nativeScale O S (fun y => (g y)⁻¹) R :=
  OldFrame.exists_gain_inverse_jet_price (n:=n) J C B large

private theorem native_terminal_linear_jet_price {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℕ} {O S : Set (Eu n)} (opened : IsOpen O) (seen : S ⊆ O)
    (L : E →L[ℝ] F) {g : Eu n → E} {b : ℝ} (jets : JetBudget J nativeScale O S g b) :
    JetBudget J nativeScale O S (L ∘ g) (‖L‖*b) := by
  refine ⟨L.contDiff.comp_contDiffOn jets.1,mul_nonneg (norm_nonneg _) jets.2.1,?_⟩
  intro k hk y hy
  have h := L.norm_iteratedFDeriv_comp_left (jets.1.contDiffAt (opened.mem_nhds (seen hy)))
    (by exact_mod_cast hk : (k:ℕ∞ω) ≤ J)
  have paid : ‖iteratedFDeriv ℝ k g y‖ ≤ b := by simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using jets.2.2 k hk y hy
  simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using h.trans (mul_le_mul_of_nonneg_left paid (norm_nonneg L))

/-- Post-composition reads both tangent slots of the original tensor. -/
private theorem native_terminal_tensor_jet_price {k l J : ℕ} {O S : Set (Eu n)} (op : IsOpen O) (sub : S ⊆ O)
    {L : Eu n → Eu k →L[ℝ] Eu l} {T : Eu n → Eu n →L[ℝ] Eu n →L[ℝ] Eu k} {a b : ℝ}
    (left : JetBudget J nativeScale O S L a) (right : JetBudget J nativeScale O S T b) :
    JetBudget J nativeScale O S (fun y => readTensor (L y) (T y)) ((2:ℝ)^J*a*b) := by
  let lift := (ContinuousLinearMap.compL ℝ (Eu n) (Eu n →L[ℝ] Eu k) (Eu n →L[ℝ] Eu l)).comp
    (ContinuousLinearMap.compL ℝ (Eu n) (Eu k) (Eu l))
  have norm : ‖lift‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact (mul_le_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) (ContinuousLinearMap.norm_compL_le _ _ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact JetBudget.bilinear op sub lift norm left right

private theorem native_terminal_jet_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] {J : ℕ} {O S : Set (Eu n)} (op : IsOpen O) (sub : S ⊆ O)
    (g : I → Eu n → E) (P : I → ℝ) (jets : ∀ i, JetBudget J nativeScale O S (g i) (P i)) :
    JetBudget J nativeScale O S (fun y => ∑ i, g i y) (∑ i, P i) := by
  classical
  refine ⟨ContDiffOn.sum (s := Finset.univ) (fun i _ => (jets i).1),Finset.sum_nonneg (fun i _ => (jets i).2.1),?_⟩
  intro k hk y hy
  have order : (k:ℕ∞ω) ≤ J := by exact_mod_cast hk
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((jets i).1.contDiffAt (op.mem_nhds (sub hy))).of_le order)]
  simp only [DonorGramJets.nativeScale,one_pow,one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using (jets i).2.2 k hk y hy)

/-- The synthesis bill is fixed by the order, the held strength and the two
material ceilings. Its formula contains no realized window or label type. -/
noncomputable def nativeTerminalSynthesisJetPrice (n k q J : ℕ) (C cut read : ℝ) (large : 1 ≤ C) : ℝ :=
  OldFrame.synthesisJetPrice n k q J C cut read large

/-- Price the actual inverse on the new normal by the gained columns of its
own reader. The two reciprocal factors undo the gain in both analysis and
synthesis. All prices precede the window and the terminal slope. -/
theorem native_terminal_synthesis_jet_budget {n k q J : ℕ} (C cut read : ℝ)
    (large : 1 ≤ C) (cutNN : 0 ≤ cut)
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d : ℕ} (w : Window Reg Id Donor Copy n d k) (fr : OldFrame n k q) (fixed : w.C = C) :
      IsOpen w.domain → w.observations ⊆ w.domain → 0 < w.μ →
      (∀ i y, y ∈ w.domain → fr.kind i = .ordinary → 0 ≤ fr.cutoff i y ∧ fr.cutoff i y ≤ 1) →
      (∀ i, fr.kind i = .ordinary → JetBudget J nativeScale w.domain w.observations (fr.cutoff i) cut) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
      JetBudget J nativeScale w.domain w.observations
        (fun y => (terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y))
        (nativeTerminalSynthesisJetPrice n k q J C cut read large) := by
  classical
  let inverse := exists_native_held_inverse_jet_price (n:=n) J C (1+cut) large
  let R := inverse.choose
  have buyInv := inverse.choose_spec.2
  let insert (i : Fin q) : Eu k →L[ℝ] (Eu q →L[ℝ] Eu k) :=
    ContinuousLinearMap.smulRightL ℝ (Eu q) (Eu k) (EuclideanSpace.proj i)
  let price := fun i : Fin q => ‖insert i‖ * ((2:ℝ)^J*R*((2:ℝ)^J*R*read))
  intro op sub positive cutRange cutoff reader
  let inv := fun i y => (fr.gain w.C i y)⁻¹
  let col := terminalCarrierColumn w fr
  let atom := fun i y => insert i (inv i y • (inv i y • col i y))
  have largeW : 1 ≤ w.C := fixed.symm ▸ large
  have reciprocal (i : Fin q) : JetBudget J nativeScale w.domain w.observations (inv i) R := by
    apply buyInv w.domain w.observations (fr.gain w.C i) op sub
    · intro y hy
      rw [← fixed]
      exact native_held_gain_lower fr w.C largeW y i (cutRange i y hy)
    · exact oldFrame_gain_budget fr w.C largeW i op sub cutNN (cutoff i)
  have cols := terminal_carrier_column_budget w fr J positive op sub reader
  have atoms (i : Fin q) : JetBudget J nativeScale w.domain w.observations (atom i) (price i) :=
    native_terminal_linear_jet_price op sub (insert i)
      (JetBudget.smul op sub (reciprocal i) (JetBudget.smul op sub (reciprocal i) (cols i)))
  have total := native_terminal_jet_sum op sub atom price atoms
  have same : EqOn (fun y => (terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y))
      (fun y => ∑ i, atom i y) w.domain := by
    intro y hy
    ext v : 1
    change terminalCarrierFrame w fr y (nativeHeldReciprocal fr w.C y v) = (∑ i, atom i y) v
    unfold nativeHeldReciprocal OldFrame.reciprocalReader
    rw [ContinuousLinearMap.sum_apply,map_sum,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    have gainPos := (inv_pos.mpr (zero_lt_one.trans_le largeW)).trans_le
      (native_held_gain_lower fr w.C largeW y i (cutRange i y hy))
    have column : col i y = terminalCarrierFrame w fr y (fr.gain w.C i y • e) := by
      have eq := congrArg (terminalCarrierFrame w fr y) (terminalHeldStrength_basis fr w.C y i)
      simpa only [col,terminalCarrierColumn,e,EuclideanSpace.basisFun_apply] using eq
    change terminalCarrierFrame w fr y (inner ℝ e v • ((fr.gain w.C i y)⁻¹ • e)) =
      v i • ((fr.gain w.C i y)⁻¹ • ((fr.gain w.C i y)⁻¹ • col i y))
    have cancel (x : Eu k) :
        (fr.gain w.C i y)⁻¹ • (fr.gain w.C i y • x) = x := by
      rw [smul_smul,inv_mul_cancel₀ gainPos.ne',one_smul]
    have coeff : inner ℝ e v = v i := by
      simpa only [e] using EuclideanSpace.basisFun_inner v i
    rw [column,coeff]
    simp only [map_smul,cancel]
  refine ⟨total.1.congr (fun _ hy => same hy),total.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact total.2.2 j hj y hy

/-- The same early Hessian purchase pays the actual leading acceleration.
Both the Hessian and its difference from this acceleration use that purchase. -/
private theorem native_main_acceleration_jet_price
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {sh : ShapePrices} {init : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {fr : OldFrame n k q}
    (h : ShapeInputs J K Ω init sh w fr) (φ : Id → Eu n → ℝ) (phase : w.main.phase = φ)
    (compact : IsCompact K) (opened : IsOpen Ω) (included : K ⊆ Ω) (reg : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) :
    let paid := exists_packet_hessian_prices (pD:=k) (pF:=d) (pReg:=Reg) J φ K Ω compact opened included reg
      sh.mainMask sh.mainTransport sh.mainAccel sh.mainMask.property sh.mainTransport.property sh.mainAccel.property
    JetBudget J nativeScale w.domain w.observations (packetAcceleration w.main w.center w.scale) (2*paid.choose) := by
  intro paid
  let H := fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale))
  let acc := packetAcceleration w.main w.center w.scale
  have width : (w.scale:ℝ) ≤ w.t := by
    rw [h.ratio]
    exact (le_div_iff₀ h.previousWidth.property).mpr (mul_le_of_le_one_right w.scale.property.le h.width_le_one)
  obtain ⟨remainder,hess,_⟩ := paid.choose_spec.2 w.main w.mainPrices w.center w.scale w.domain w.observations w.t
    phase h.valid.openDomain h.valid.observed h.valid.material h.valid.compactMaterial width h.valid.t_nonneg
    h.valid.t_le h.valid.regularMain h.mainBound
  have delta : JetBudget J nativeScale w.domain w.observations (H-acc) (paid.choose*w.t) := remainder
  have diff := JetBudget.const_smul h.valid.openDomain h.valid.observed (-1:ℝ) delta
  have total := JetBudget.add h.valid.openDomain h.valid.observed hess diff
  have eq : H + (-1:ℝ) • (H - acc) = acc := by
    simp only [neg_one_smul]
    abel
  change JetBudget J nativeScale w.domain w.observations (H+(-1:ℝ) • (H-acc))
    (paid.choose+|(-1:ℝ)| * (paid.choose*w.t)) at total
  rw [eq] at total
  apply total.le
  have le := mul_le_of_le_one_right paid.choose_spec.1.le h.valid.t_le
  rw [abs_neg,abs_one,one_mul]
  linarith

private theorem native_smulRight_norm_le {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : ‖ContinuousLinearMap.smulRightL ℝ X V‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg v))
  intro x
  change ‖f x • v‖ ≤ (‖f‖*‖v‖)*‖x‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg v)).trans_eq (by ring)

/-- In a fitted row the ordinary gain cancels, the spare vanishes and the
pulse has precisely its physical scalar weight. All slots use the original
material phase covectors. -/
private theorem native_fitted_row_jet_price {J k : ℕ} {O S : Set (Eu n)}
    (op : IsOpen O) (sub : S ⊆ O) (fr : OldFrame n k q) (C : ℝ) (large : 1 ≤ C)
    (cut : ∀ i y, y ∈ O → fr.kind i = .ordinary → 0 ≤ fr.cutoff i y ∧ fr.cutoff i y ≤ 1)
    (point : Eu n → Eu n) (i : Fin q) {«D» pulse : ℝ}
    (ph : JetBudget J nativeScale O S (fun y => fderiv ℝ (fr.phase i) (point y)) «D»)
    (radial : fr.kind i = .pulse → JetBudget J nativeScale O S
      (fun y => fr.pulseAmplitude i y * ‖fr.pulseAcceleration i y‖) pulse) :
    JetBudget J nativeScale O S (fr.rowModel C i point)
      ((2:ℝ)^J*«D»*((2:ℝ)^J*«D»*(max 1 pulse))) := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  let coeff := fun y => fr.gain C i y * fr.modelWeight C i y
  have constant (t : ℝ) : JetBudget J nativeScale O S (fun _ : Eu n => t) |t| := by
    refine ⟨contDiffOn_const,abs_nonneg _,?_⟩
    intro j hj y hy
    cases j with
    | zero => simp [Real.norm_eq_abs]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),abs_nonneg]
  have scalar : JetBudget J nativeScale O S coeff (max 1 pulse) := by
    cases tag : fr.kind i with
    | ordinary =>
      have eq : EqOn coeff (fun _ : Eu n => (1:ℝ)) O := by
        intro y hy
        have nz := (inv_pos.mpr (zero_lt_one.trans_le large)).trans_le (native_held_gain_lower fr C large y i (cut i y hy))
        simp only [coeff,OldFrame.modelWeight,tag,mul_inv_cancel₀ nz.ne']
      have one : JetBudget J nativeScale O S (fun _ : Eu n => (1:ℝ)) (max 1 pulse) :=
        (constant 1).le (by simpa using (le_max_left (1:ℝ) pulse))
      refine ⟨one.1.congr (fun _ hy => eq hy),one.2.1,?_⟩
      intro a ha y hy
      rw [((eq.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ a).eq_of_nhds]
      exact one.2.2 a ha y hy
    | pulse => simpa only [coeff,OldFrame.gain,OldFrame.modelWeight,tag,one_mul] using (radial tag).le (le_max_right 1 pulse)
    | spare =>
      have z : |(0:ℝ)| ≤ max 1 pulse := by simpa using (zero_le_one.trans (le_max_left (1:ℝ) pulse))
      simpa only [coeff,OldFrame.gain,OldFrame.modelWeight,tag,one_mul] using (constant 0).le z
  let line : ℝ →L[ℝ] Eu q := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have unit : ‖line‖ ≤ 1 := by
    apply line.opNorm_le_bound zero_le_one
    intro t
    change ‖t • e‖ ≤ 1*‖t‖
    rw [norm_smul,(EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one i,mul_one,one_mul]
  have amp := (native_terminal_linear_jet_price op sub line scalar).le
    (mul_le_of_le_one_left scalar.2.1 unit)
  have once := JetBudget.bilinear op sub (ContinuousLinearMap.smulRightL ℝ (Eu n) (Eu q)) native_smulRight_norm_le ph amp
  exact JetBudget.bilinear op sub (ContinuousLinearMap.smulRightL ℝ (Eu n) (Eu n →L[ℝ] Eu q)) native_smulRight_norm_le ph once

/-- Pull an original scalar or covector budget through the chosen native affine
coordinates. No new radius is selected. -/
private theorem native_terminal_pull_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {Ω O S : Set (Eu n)} (c : Eu n) (s r : {v : ℝ // 0 < v}) (width : (s:ℝ) ≤ r)
    (mapped : MapsTo (fun y : Eu n => c+(s:ℝ) • y) O Ω) {field : Eu n → V} {P : ℝ}
    (paid : JetBudget J r Ω ((fun y : Eu n => c+(s:ℝ) • y) '' S) field P) :
    JetBudget J nativeScale O S (field ∘ fun y => c+(s:ℝ) • y) P := by
  have affine : ContDiff ℝ J (fun y : Eu n => c+(s:ℝ) • y) := contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨paid.1.comp affine.contDiffOn mapped,paid.2.1,?_⟩
  intro j hj y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling field c (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at scale
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j (fun z => field (c+(s:ℝ) • z)) y‖ ≤ P
  rw [one_pow,one_mul,scale,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width j) (norm_nonneg _)).trans
    (paid.2.2 j hj _ ⟨y,hy,rfl⟩)

/-- Price a fixed physical material phase on its compact chart set before
choosing any center or width. -/
private theorem native_terminal_phase_covector_price (J : ℕ) (K Ω : Set (Eu n)) (compact : IsCompact K)
    (op : IsOpen Ω) (sub : K ⊆ Ω) (phase : Eu n → ℝ) (regular : ContDiffOn ℝ ∞ phase Ω) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (c : Eu n) (s : {v : ℝ // 0 < v}) (O S : Set (Eu n)), (s:ℝ) ≤ 1 →
      MapsTo (fun y : Eu n => c+(s:ℝ) • y) O Ω → MapsTo (fun y : Eu n => c+(s:ℝ) • y) S K →
      JetBudget J nativeScale O S (fun y => fderiv ℝ phase (c+(s:ℝ) • y)) P := by
  have diff := regular.fderiv_of_isOpen op (m:=∞) (by simp)
  obtain ⟨P,hP,price⟩ := Convergence.exists_compact_coefficient_jet_price (fun _ : Unit => K)
    (fun _ => compact) (fun _ : Unit => fderiv ℝ phase) (fun _ y hy => diff.contDiffAt (op.mem_nhds (sub hy))) 0 J
  refine ⟨P,hP,?_⟩
  intro c s O S width mapped seen
  apply native_terminal_pull_field c s nativeScale width mapped
  refine ⟨diff.of_le (by simp),hP,?_⟩
  intro j hj y hy
  obtain ⟨z,hz,rfl⟩ := hy
  simpa only [DonorGramJets.nativeScale,one_pow,one_mul,Nat.add_zero] using price () j hj _ (seen hz)

/-- The room price depends on its original compact phase data, held strength and purchased
reader and radial ceilings. Every use of the price supplies the displayed regularity. -/
noncomputable def nativeFundedFullNormalJetPrice (Reg : Type*) [Fintype Reg]
    {I : Type*} [Fintype I] {n q : ℕ} (J : ℕ) (K Ω : Set (Eu n))
    (mainPhase : I → Eu n → ℝ) (rowPhase : Fin q → Eu n → ℝ) (sh : ShapePrices)
    (held read residual radial : ℝ) : ℝ :=
  if ok : IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧ 1 ≤ held ∧
      (∀ l, ContDiffOn ℝ ∞ (mainPhase l) Ω) ∧ ∀ l, ContDiffOn ℝ ∞ (rowPhase l) Ω then
    let main := (exists_packet_hessian_prices (pD:=criticalDim n) (pF:=criticalDim n) (pReg:=Reg)
      J mainPhase K Ω ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.2.1 sh.mainMask sh.mainTransport sh.mainAccel
      sh.mainMask.property sh.mainTransport.property sh.mainAccel.property).choose
    let phase := fun l => (native_terminal_phase_covector_price J K Ω ok.1 ok.2.1 ok.2.2.1
      (rowPhase l) (ok.2.2.2.2.2 l)).choose
    let back := nativeTerminalSynthesisJetPrice n (criticalDim n) q J held 2 read ok.2.2.2.1
    (2:ℝ)^J*back*(residual+((∑ l, (2:ℝ)^J*phase l*((2:ℝ)^J*phase l*(max 1 radial)))+
      (2:ℝ)^J*(sh.reader:ℝ)*(2*main)))
  else 0

/-- Save the full ambient tensor at the actual receiver with its stated price. -/
def NativeFundedFullNormalRoomJet {n : ℕ} (J : ℕ) (V : Set (Eu n))
    (μ : ℝ) (ref : Eu n → Eu (criticalDim n)) (price : ℝ) : Prop :=
  JetBudget J nativeScale V V (fun y => μ⁻¹ • nativeSecondFormArray ref y) price

/-- The preterminal fitted rows, the actual four-part residual and the complete
reader pay the normalized ambient tensor of the performed reference. Its
leading packet, reciprocal gains and transported columns are paid internally. -/
theorem native_performed_full_normal_shape_jet_budget
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0 < r})
    (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (hc : app.window.center = c i) (cap : app.window.μ*(sh.firsts:ℝ) ≤ sh.elliptic/6)
    (cut read residual pulse : ℝ) (cutNN : 0 ≤ cut)
    (phaseRegular : ∀ l, ContDiffOn ℝ ∞ (app.frame.phase l) mat.openSet) :
    let w := app.window
    let fr := app.frame
    let ref := nativeReferenceMap A c s (F (steps+1)) i
    let phase := materialPhase T data
    let main := exists_packet_hessian_prices (pD:=criticalDim n) (pF:=criticalDim n) (pReg:=Reg) J phase
      mat.compact mat.openSet mat.isCompact mat.isOpen mat.included mat.phases sh.mainMask sh.mainTransport sh.mainAccel
      sh.mainMask.property sh.mainTransport.property sh.mainAccel.property
    let back := nativeTerminalSynthesisJetPrice n (criticalDim n) q J w.C cut read app.shape.valid.C_ge
    let covectorPrice := fun l => (native_terminal_phase_covector_price J mat.compact mat.openSet mat.isCompact mat.isOpen
      mat.included (fr.phase l) (phaseRegular l)).choose
    let physical := fun (g : Eu n → ℝ) (P : ℝ) => ∃ raw : Eu n → ℝ,
      EqOn g (raw ∘ w.point) w.domain ∧ JetBudget J app.shape.previousWidth mat.openSet (w.point '' w.observations) raw P
    (∀ l, fr.kind l = .ordinary → physical (fr.cutoff l) cut) →
    (∀ l, fr.kind l = .pulse → physical (fun y => fr.pulseAmplitude l y * ‖fr.pulseAcceleration l y‖) pulse) →
    JetBudget J nativeScale w.domain w.observations (shapeResidual w fr) residual →
    JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
    JetBudget J nativeScale w.domain w.observations (fun y => w.μ⁻¹ • nativeSecondFormArray ref y)
      ((2:ℝ)^J*back*(residual+((∑ l, (2:ℝ)^J*covectorPrice l*((2:ℝ)^J*covectorPrice l*(max 1 pulse)))+(2:ℝ)^J*(sh.reader:ℝ)*(2*main.choose)))) := by
  classical
  intro w fr ref phase main back covectorPrice physical cutRows pulseRows delta measured
  have op := app.shape.valid.openDomain
  have sub := app.shape.valid.observed
  have pull {g : Eu n → ℝ} {P : ℝ} (row : physical g P) : JetBudget J nativeScale w.domain w.observations g P := by
    obtain ⟨raw,eq,paid⟩ := row
    have width : (w.scale:ℝ) ≤ app.shape.previousWidth :=
      (div_le_one app.shape.previousWidth.property).mp (by rw [← app.shape.ratio]; exact app.shape.valid.t_le)
    have val := native_terminal_pull_field w.center w.scale app.shape.previousWidth width app.shape.valid.material paid
    refine ⟨val.1.congr (fun _ hy => eq hy),val.2.1,?_⟩
    intro j hj y hy
    rw [((eq.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact val.2.2 j hj y hy
  have phases (l : Fin q) : JetBudget J nativeScale w.domain w.observations
      (fun y => fderiv ℝ (fr.phase l) (w.point y)) (covectorPrice l) :=
    (native_terminal_phase_covector_price J mat.compact mat.openSet mat.isCompact mat.isOpen mat.included
      (fr.phase l) (phaseRegular l)).choose_spec.2 w.center w.scale w.domain w.observations
      app.shape.valid.scale_le app.shape.valid.material app.shape.valid.compactMaterial
  have shapePhase : w.main.phase = phase := by
    change app.window.main.phase = materialPhase T data
    rw [app.geometry.actual]
    funext l y
    cases l <;> rfl
  have leading := native_main_acceleration_jet_price app.shape phase shapePhase
    mat.isCompact mat.isOpen mat.included mat.phases
  let row := fun l => (2:ℝ)^J*covectorPrice l*((2:ℝ)^J*covectorPrice l*(max 1 pulse))
  have old : JetBudget J nativeScale w.domain w.observations (fr.model w.C w.point) (∑ l, row l) :=
    native_terminal_jet_sum op sub (fun l => fr.rowModel w.C l w.point) row (fun l => native_fitted_row_jet_price
      op sub fr w.C app.shape.valid.C_ge app.shape.cutoff_range w.point l (phases l) (fun tag => pull (pulseRows l tag)))
  have refModel : JetBudget J nativeScale w.domain w.observations (terminalShapeModel w fr)
      ((∑ l, (2:ℝ)^J*covectorPrice l*((2:ℝ)^J*covectorPrice l*(max 1 pulse)))+(2:ℝ)^J*(sh.reader:ℝ)*(2*main.choose)) :=
    JetBudget.add op sub old (native_terminal_tensor_jet_price op sub app.shape.oldReading leading)
  have backPrice := native_terminal_synthesis_jet_budget (J:=J) w.C cut read app.shape.valid.C_ge cutNN w fr rfl
    op sub app.shape.valid.μ_pos app.shape.cutoff_range (fun l tag => pull (cutRows l tag)) measured
  have built := native_terminal_tensor_jet_price op sub backPrice (JetBudget.add op sub delta refModel)
  let T₀ := fun y => readTensor ((terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y))
    ((shapeResidual w fr+terminalShapeModel w fr) y)
  have same : EqOn (fun y => w.μ⁻¹ • nativeSecondFormArray ref y) T₀ w.domain := by
    intro y hy
    ext a b : 2
    exact native_performed_full_normal_shape_recovery A c s F i app hc cap y hy a b
  refine ⟨built.1.congr (fun _ hy => same hy),built.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact built.2.2 j hj y hy

#print axioms exists_native_held_inverse_jet_price
#print axioms native_terminal_synthesis_jet_budget
#print axioms native_performed_full_normal_shape_jet_budget



private theorem native_performed_reference_mean_chart_at_regular_fields
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (c : «ι» → Eu n) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (frameSmooth : ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain)
    (strengthSmooth : ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain)
    {κ shapeTol gainPrice gainTol : ℝ} (positive : 0 < κ)
    (read : TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol)
    (half : shapeTol ≤ κ/2)
    (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ (F (steps+1)))
    (O Z K : Set (Eu n)) (openO : IsOpen O) (sample : Z ⊆ O)
    (target : O ⊆ (A.nativeCharts c s i).target) (compact : IsCompact K) (body : K ⊆ Z)
    (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S)
    (metricReg : ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O)
    (metricPos : ∀ y ∈ O, ∀ u : S, u ≠ 0 → 0 < metric y u u)
    (forceReg : ContDiffOn ℝ ∞ forcing O) (off : ∀ y ∈ O, y ∉ K → forcing y = 0) :
    let shift := fun y => lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (steps+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    (∀ y ∈ app.window.observations, ∀ v : Eu q,
      κ * ‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
    ∃ (chart : NormalMeanChart S q (F (steps+1)) (A.nativeCharts c s i) ((s:ℝ)*app.window.μ))
      (ρ : ℝ), 0 < ρ ∧ thickening ρ K ⊆ chart.domain ∧ Z ⊆ chart.domain ∧ chart.domain ⊆ O ∧
      chart.support = K ∧ chart.stress = j ∧ chart.metric = metric ∧ chart.forcing = forcing ∧
      chart.frame = (fun y => (frame y).comp (strength y)) ∧
      chart.row = physicalMaterialShapeRow j app.window.μ f frame strength := by
  classical
  intro shift f frame strength dom seen model
  let μ := app.window.μ
  let Fstar := F (steps+1)
  let fc := nativePosition (Fstar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered := native_centered_position_eq A c s Fstar i
  have df : fderiv ℝ fc = fderiv ℝ f := native_centered_first_eq centered
  have ddf := congrArg (fderiv ℝ) df
  have rf := native_reference_smooth_on_chart A c s Fstar hF i O target
  have shiftReg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have rf₀ : ContDiffOn ℝ ∞ frame O := frameSmooth.comp shiftReg.contDiffOn dom
  have re : ContDiffOn ℝ ∞ strength O := strengthSmooth.comp shiftReg.contDiffOn dom
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  have normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ f y) := by
    intro y hy v
    rw [← df, (arrays y (dom hy)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift y))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have cols := terminalSource_components openO μ f frame strength rf rf₀ re normal
  let syn := normalRowSynthesis μ f (physicalShapeColumns frame strength)
  have floor (y) (hy : y∈Z) (v : Eu q) : (κ/2)*‖v‖ ≤ ‖syn y v‖ := by
    have paid := lastWave_reference_floor app read half model y (seen hy) v
    change (κ/2)*‖v‖ ≤ ‖normalRowSynthesis μ fc (physicalShapeColumns frame strength) y v‖ at paid
    simpa only [syn, normalRowSynthesis_apply, normalizedNormalShapeRow, nativeSecondFormArray,
      df, ddf] using paid
  have synReg : ContDiffOn ℝ ∞ syn O := by
    apply ContDiffOn.sum (s := Finset.univ)
    intro h _
    let coord : Eu q →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj h).comp (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap
    exact (ContinuousLinearMap.smulRightL ℝ (Eu q) (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) coord).contDiff.comp_contDiffOn (cols h)
  obtain ⟨Ω,ρ,op,keep,sub,hρ,pad,pay⟩ := exists_terminal_operator_buffer openO sample compact body
    syn syn (fun _ => (1:ℝ)) synReg.continuousOn synReg.continuousOn continuousOn_const
    (half_pos positive) (half_pos positive) zero_lt_one floor floor (fun _ _ => le_rfl)
  have src : PhysicalShapeRowSource μ ((κ/2)/2) f frame strength Ω :=
    ⟨half_pos (half_pos positive), fun y hy => rf.contDiffAt (openO.mem_nhds (sub hy)),
      fun y hy => (pay y hy).1⟩
  let rawChart : NormalMeanChart S q ((s:ℝ)⁻¹ • Fstar) (A.nativeCharts c s i) μ := {
    domain := Ω
    openDomain := op
    inside := sub.trans target
    support := K
    compact := compact
    buffered := body.trans keep
    stress := j
    metric := metric
    row := physicalMaterialShapeRow j μ f frame strength
    frame := fun y => (frame y).comp (strength y)
    forcing := forcing
    metricSmooth := metricReg.mono sub
    rowSmooth := (physicalMaterialShapeRow_smooth j μ f frame strength cols).mono sub
    frameSmooth := (rf₀.mono sub).clm_comp (re.mono sub)
    forcingSmooth := forceReg.mono sub
    positive := fun y hy => metricPos y (sub hy)
    onto := src.material_onto j
    vanishes := fun y hy => off y (sub hy)
    normal := fun y hy => normal y (sub hy)
    shape := fun y hy => physicalMaterialShapeRow_read j μ f frame strength (src.regular y hy) }
  let chart : NormalMeanChart S q Fstar (A.nativeCharts c s i) ((s:ℝ)*μ) :=
    native_rescaled_mean_chart rawChart (s:ℝ) s.property.ne'
      (by rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]) rfl
  exact ⟨chart,ρ,hρ,pad,keep,sub,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms native_performed_reference_mean_chart_at_regular_fields

/-- Build the original mean chart from the same performed last waveform.
The metric and forcing are the supplied physical fields, and the support is
their original compact body. The model floor supplies the actual row rank. -/
theorem exists_performed_reference_normal_mean_chart
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (c : «ι» → Eu n) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    {F₀ E₀ Vr : ℝ} (ops : TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr)
    {κ shapeTol gainPrice gainTol : ℝ} (positive : 0 < κ)
    (read : TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol)
    (half : shapeTol ≤ κ/2)
    (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ (F (steps+1)))
    (O Z K : Set (Eu n)) (openO : IsOpen O) (sample : Z ⊆ O)
    (target : O ⊆ (A.nativeCharts c s i).target) (compact : IsCompact K) (body : K ⊆ Z)
    (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S)
    (metricReg : ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O)
    (metricPos : ∀ y ∈ O, ∀ u : S, u ≠ 0 → 0 < metric y u u)
    (forceReg : ContDiffOn ℝ ∞ forcing O) (off : ∀ y ∈ O, y ∉ K → forcing y = 0) :
    let shift := fun y => lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (steps+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    (∀ y ∈ app.window.observations, ∀ v : Eu q,
      κ * ‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
    ∃ (chart : NormalMeanChart S q (F (steps+1)) (A.nativeCharts c s i) ((s:ℝ)*app.window.μ))
      (ρ : ℝ), 0 < ρ ∧ thickening ρ K ⊆ chart.domain ∧ Z ⊆ chart.domain ∧ chart.domain ⊆ O ∧
      chart.support = K ∧ chart.stress = j ∧ chart.metric = metric ∧ chart.forcing = forcing ∧
      chart.frame = (fun y => (frame y).comp (strength y)) ∧
      chart.row = physicalMaterialShapeRow j app.window.μ f frame strength := by
  exact native_performed_reference_mean_chart_at_regular_fields A j c s F i app
    ops.frameReg ops.strengthReg positive read half hF O Z K openO sample target compact body
    metric forcing metricReg metricPos forceReg off

/-- The rank of the originally selected blocks buys a common model floor
before the low-class book or any subsequent performed history. Actual models
are compared to the same compact family at every observation. -/
theorem exists_performed_comparison_normal_mean_chart_of_nominal_cores
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (pivot : Piece → S →L[ℝ] Eu q) (pivotOnto : ∀ l, Surjective (pivot l))
    (selected : ∀ l x, x∈core l → (GlobalEmbedding.Upgrade.rankQBlockA (pivot l) (nominal l x)).IsInvertible) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧
    ∀ (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
      (L a rBase R η : ℝ), 0<a → 0<rBase → rBase≤1 →
      UniformPhysicalComparisonLowJets g A (1/2) L a rBase → 1≤R → 0<η →
    ∃ r : ℝ, 0<r ∧ r≤rBase ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ∀ (F₀ E₀ Vr : ℝ), TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr → 1≤J → Vr≤R →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∃ l x, x∈core l ∧ ‖terminalModelShape j app.window app.frame y - nominal l x‖≤α) →
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let f := nativeReferenceMap A c s Fstar i
    let fbar := nativeReferenceMap A c s Fbar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let moved := carrierTransportedFrame f fbar frame
    ∀ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (Z : Set (Eu n)),
    old.stress=j → EqOn old.frame (fun y ↦ (frame y).comp (strength y)) old.domain →
    old.support⊆Z → Z⊆old.domain → Z⊆A.observationSet c s i → MapsTo shift old.domain app.window.domain → MapsTo shift Z app.window.observations →
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  obtain ⟨α,hα,κ,hκ,cert⟩ := selected_nominal_tensor_floor j core compact nominal regular pivot pivotOnto selected
  refine ⟨α,hα,κ,hκ,?_⟩
  intro g A L a rBase R η ha hr hr1 book oneR hη
  obtain ⟨r,hradius,within,buy⟩ := exists_performed_comparison_normal_mean_chart
    (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) (q:=q) g A j L a rBase R κ η ha hr hr1 book oneR hκ hη
  refine ⟨r,hradius,within,?_⟩
  intro m N
  obtain ⟨Hu,hHu,window⟩ := buy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e F₀ E₀ Vr
    ops one bound hF relative source tol gain gainTol read tolSmall fit
  exact window c s hs F i z debit sl T data mat hist sh C amp fee err prev app
    F₀ E₀ Vr ops one bound hF relative source tol gain gainTol read tolSmall (fun y hy => by
      obtain ⟨l,x,hx,close⟩ := fit y hy
      exact cert l x hx (terminalShapeModel app.window app.frame y) close)

private theorem native_performed_normal_mean_charts_of_full_nominal
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (onto : ∀ l x, x∈core l → Function.Surjective (nominal l x)) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧
    ∀ (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
      (L a rBase R η : ℝ), 0<a → 0<rBase → rBase≤1 →
      UniformPhysicalComparisonLowJets g A (1/2) L a rBase → 1≤R → 0<η →
    ∃ r : ℝ, 0<r ∧ (r≤rBase ∧ nativeComparisonFirstAtRadius g A L a r) ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ {J steps : ℕ} {Ord Res Ax Mode Site Reg Donor Copy : Type*}
      [Fintype Reg] [Fintype Donor] [Fintype Copy]
      {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)]
      [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)],
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain →
    ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain →
    (∀ k : Fin q, ∀ y∈app.window.observations,
      ‖terminalCarrierColumn app.window app.frame k y‖≤R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖≤R) →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∃ (l : Piece) (x : Mark l) (U : Eu q ≃ₗᵢ[ℝ] Eu q),
      x∈core l ∧ ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp (terminalModelShape j app.window app.frame y) - nominal l x‖≤α) →
    let f := nativeReferenceMap A c s Fstar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    ∀ (O Z K : Set (Eu n)), IsOpen O → Z⊆O → O⊆e.target → IsCompact K → K⊆Z → Z⊆A.observationSet c s i →
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    ∀ (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S),
    ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O →
    (∀ y ∈ O, ∀ v : S, v ≠ 0 → 0 < metric y v v) →
    ContDiffOn ℝ ∞ forcing O → (∀ y ∈ O, y ∉ K → forcing y = 0) →
    ∃ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (pad : ℝ), 0<pad ∧ thickening pad K ⊆ old.domain ∧
      Z⊆old.domain ∧ old.domain⊆O ∧ old.support=K ∧ old.stress=j ∧ old.metric=metric ∧ old.forcing=forcing ∧
      old.frame=(fun y ↦ (frame y).comp (strength y)) ∧ old.row=physicalMaterialShapeRow j μ f frame strength ∧
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let fbar := nativeReferenceMap A c s Fbar i
    let moved := carrierTransportedFrame f fbar frame
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  obtain ⟨α,hα,κ,hκ,cert⟩ := surjective_nominal_tensor_floor_in_output_coordinates
    j core compact nominal regular onto
  refine ⟨α,hα,κ,hκ,?_⟩
  intro g A L a rBase R η ha hr hr1 book oneR hη
  obtain ⟨r,hradius,within,buy⟩ := native_performed_comparison_mean_chart_at_column_bounds
    (q:=q) g A j L a rBase R κ η ha hr hr1 book oneR hκ hη
  refine ⟨r,hradius,within,?_⟩
  intro m N
  obtain ⟨Hu,hHu,window⟩ := buy m N
  refine ⟨Hu,hHu,?_⟩
  intro J steps Ord Res Ax Mode Site Reg Donor Copy instReg instDonor instCopy W instNorm instInner instComplete
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e frameSmooth strengthSmooth
    points hF relative source tol gain gainTol read tolSmall fit
  have model (y) (hy : y∈app.window.observations) :
      ∀ v : Eu q, κ*‖v‖≤‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖ := by
    obtain ⟨l,x,U,hx,close⟩ := fit y hy
    change ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (terminalTensorStressRead j (terminalShapeModel app.window app.frame y)) - nominal l x‖ ≤ α at close
    exact cert l x hx (terminalShapeModel app.window app.frame y) U close
  intro f shift frame strength O Z K openO sample target compactK body observed dom seen
    metric forcing metricReg metricPos forceReg off
  obtain ⟨old,pad,hpad,padded,keep,inside,supp,hj,hm,hf,frameEq,rowEq⟩ :=
    native_performed_reference_mean_chart_at_regular_fields A j c s F i app frameSmooth strengthSmooth
      hκ read tolSmall hF O Z K
      openO sample target compactK body metric forcing metricReg metricPos forceReg off dom seen model
  refine ⟨old,pad,hpad,padded,keep,inside,supp,hj,hm,hf,frameEq,rowEq,?_⟩
  intro p hp b hb hb1 buffer «D» pair Fbar fbar moved
  exact window (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) c s hs F i z debit sl T data mat hist sh C amp fee err prev app
    points frameSmooth strengthSmooth hF relative source tol gain gainTol read tolSmall model
    p hp b hb hb1 buffer «D» old Z hj (fun y _ => congrFun frameEq y)
    (by simpa only [supp] using body) keep observed (fun y hy => dom (inside hy)) seen

/-- Construct both physical mean charts using one selected nominal family,
one model floor and one low-class radius. The reference chart is built from
the actual waveform and the given forcing, then used for every permitted
smoothed comparison with its entire compact support retained. -/
theorem exists_performed_normal_mean_charts_of_nominal_cores
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (pivot : Piece → S →L[ℝ] Eu q) (pivotOnto : ∀ l, Surjective (pivot l))
    (selected : ∀ l x, x∈core l → (GlobalEmbedding.Upgrade.rankQBlockA (pivot l) (nominal l x)).IsInvertible) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧
    ∀ (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
      (L a rBase R η : ℝ), 0<a → 0<rBase → rBase≤1 →
      UniformPhysicalComparisonLowJets g A (1/2) L a rBase → 1≤R → 0<η →
    ∃ r : ℝ, 0<r ∧ r≤rBase ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ∀ (F₀ E₀ Vr : ℝ), TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr → 1≤J → Vr≤R →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∃ l x, x∈core l ∧ ‖terminalModelShape j app.window app.frame y - nominal l x‖≤α) →
    let f := nativeReferenceMap A c s Fstar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    ∀ (O Z K : Set (Eu n)), IsOpen O → Z⊆O → O⊆e.target → IsCompact K → K⊆Z → Z⊆A.observationSet c s i →
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    ∀ (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S),
    ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O →
    (∀ y ∈ O, ∀ v : S, v ≠ 0 → 0 < metric y v v) →
    ContDiffOn ℝ ∞ forcing O → (∀ y ∈ O, y ∉ K → forcing y = 0) →
    ∃ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (pad : ℝ), 0<pad ∧ thickening pad K ⊆ old.domain ∧
      Z⊆old.domain ∧ old.domain⊆O ∧ old.support=K ∧ old.stress=j ∧ old.metric=metric ∧ old.forcing=forcing ∧
      old.frame=(fun y ↦ (frame y).comp (strength y)) ∧ old.row=physicalMaterialShapeRow j μ f frame strength ∧
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let fbar := nativeReferenceMap A c s Fbar i
    let moved := carrierTransportedFrame f fbar frame
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  have onto (l : Piece) (x : Mark l) (hx : x∈core l) : Surjective (nominal l x) := by
    have top : (pivot l).range=⊤ := LinearMap.range_eq_top.mpr (pivotOnto l)
    have rank := GlobalEmbedding.Upgrade.rankQSchur_finrank_range (pivot l) (nominal l x) (selected l x hx)
    have full : Module.finrank ℝ (pivot l).range=Module.finrank ℝ (Eu q) := by simp [top]
    rw [full] at rank
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact (Submodule.finrank_le _).antisymm (by omega)
  obtain ⟨α,hα,κ,hκ,all⟩ := native_performed_normal_mean_charts_of_full_nominal
    (M:=M) («ι»:=«ι») (q:=q) j core compact nominal regular onto
  refine ⟨α,hα,κ,hκ,?_⟩
  intro g A L a rBase R η ha hr hr1 book oneR hη
  obtain ⟨r,hradius,within,buy⟩ := all g A L a rBase R η ha hr hr1 book oneR hη
  refine ⟨r,hradius,within.1,?_⟩
  intro m N
  obtain ⟨Hu,hHu,window⟩ := buy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e F₀ E₀ Vr
    ops one bound hF relative source tol gain gainTol read tolSmall fit
  have col := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed ops.reader
  have points (k : Fin q) (y : Eu n) (hy : y∈app.window.observations) :
      ‖terminalCarrierColumn app.window app.frame k y‖≤R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖≤R := by
    constructor
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_zero]
        using (col k).2.2 0 (Nat.zero_le _) y hy
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one]
        using (col k).2.2 1 one y hy
  refine window (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) c s hs F i z debit sl T data mat hist sh C amp fee err prev app
    ops.frameReg ops.strengthReg points hF relative source tol gain gainTol read tolSmall ?_
  intro y hy
  obtain ⟨l,x,hx,close⟩ := fit y hy
  let U := LinearIsometryEquiv.refl ℝ (Eu q)
  refine ⟨l,x,U,hx,?_⟩
  have idComp (row : S →L[ℝ] Eu q) :
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp row = row := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [idComp]
  exact close

end AppliedMeanChart

end CriticalEmbedding.Installation.TerminalSampledShape
end

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 400
namespace CriticalEmbedding.Installation.TerminalSampledShape
section NativeGauge

open Set Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04
open scoped Topology ContDiff InnerProductSpace ComplexOrder Matrix.Norms.Elementwise

section SampleGauge

variable {V : Type*} {S : Type*} {N : Type*} {«ι» : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [Fintype «ι»] [DecidableEq «ι»]

/-- An output change preserves the physical sample when the derivative
agrees on the true kernel of the same row. -/
private theorem native_sample_output_change
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v:S, v≠0 → 0<g v v) (e : Basis «ι» ℝ V)
    (C C' : S →L[ℝ] N) («D» D' : V →L[ℝ] S →L[ℝ] N)
    (L : N ≃L[ℝ] N) (onto : Function.Surjective C) (rows : ∀ v, C' v=L (C v))
    (kerJet : ∀ t v, v∈C.ker → D' t v=L («D» t v))
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (h : NativePhysicalSampleAt j g e C «D» ξ b Q H) :
    nativePhysicalPair j g e C' D' ξ b Q = nativePhysicalPair j g e C «D» ξ b Q ∧
      nativePhysicalRatio j g e C' D' ξ b Q H = nativePhysicalRatio j g e C «D» ξ b Q H ∧
      NativePhysicalSampleAt j g e C' D' ξ b Q H := by
  have onto' : Function.Surjective C' := by
    intro w
    obtain ⟨v,rfl⟩ := L.surjective w
    obtain ⟨q,rfl⟩ := onto v
    exact ⟨q,rows q⟩
  have kerEq (v : S) : v∈C'.ker ↔ v∈C.ker := by
    change C' v=0 ↔ C v=0
    rw [rows v]
    constructor
    · intro hv
      apply L.injective
      simpa only [map_zero] using hv
    · intro hv
      rw [hv,map_zero]
  have ri (w : N) : metricRowRightInverse g C' (L w)=metricRowRightInverse g C w := by
    obtain ⟨v,rfl⟩ := onto w
    have hp := metricKernelProjection_change g g positive positive C C' onto onto'
      (ContinuousLinearEquiv.refl ℝ S) L (fun _ _ => rfl) rows v
    change v-metricRowRightInverse g C (C v) = v-metricRowRightInverse g C' (C' v) at hp
    rw [rows v] at hp
    simpa only [sub_sub_cancel] using (congrArg (fun a:S => v-a) hp).symm
  have tbl (k : Fin 2) : fullShapeJetTable j g e (C',D') ξ (b k) Q =
      fullShapeJetTable j g e (C,«D») ξ (b k) Q := by
    apply Prod.ext
    · rfl
    · funext i a
      change mixedStressCovector j ξ (b k) (metricRowRightInverse g C' (D' (e i) (Q a))) =
        mixedStressCovector j ξ (b k) (metricRowRightInverse g C («D» (e i) (Q a)))
      rw [kerJet (e i) (Q a) (h.2.1 a).1,ri]
  have pair : nativePhysicalPair j g e C' D' ξ b Q = nativePhysicalPair j g e C «D» ξ b Q :=
    congrArg (fun t : Fin 2 → Matrix «ι» (Fin 2) ℝ × Matrix «ι» (Fin 2) ℝ =>
      (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))) (funext tbl)
  refine ⟨pair,rfl,?_⟩
  unfold NativePhysicalSampleAt
  rw [pair]
  refine ⟨?_,fun k => ⟨(kerEq _).mpr (h.2.1 k).1,(h.2.1 k).2⟩,h.2.2⟩
  intro k
  apply (mem_mixedStressPencil_ker_iff j C' ξ (b k)).mpr
  intro v hv
  exact ((mem_mixedStressPencil_ker_iff j C ξ (b k)).mp (h.1 k)) v ((kerEq v).mp hv)

/-- A genuine kernel covector has the same physical reading in either
positive auxiliary metric, on the same surjective row and full jet. -/
private theorem native_sample_from_cell_in_chart_metric
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g₀ g₁ : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S, v≠0 → 0<g₀ v v) (pos₁ : ∀ v:S, v≠0 → 0<g₁ v v)
    (e : Basis «ι» ℝ V) (C : S →L[ℝ] N) («D» : V →L[ℝ] S →L[ℝ] N)
    (sur : Function.Surjective C) (ξ : StrongDual ℝ V)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (sample : NativePhysicalSampleAt j g₀ e C «D» ξ b Q H) :
    NativePhysicalSampleAt j g₁ e C «D» ξ b Q H := by
  have table (k : Fin 2) : fullShapeJetTable j g₁ e (C,«D») ξ (b k) Q=fullShapeJetTable j g₀ e (C,«D») ξ (b k) Q := by
    have eq := metricRowCoefficient_independent g₁ g₀ pos₁ pos₀ C sur
      (mixedStressCovector j ξ (b k)) ((mem_mixedStressPencil_ker_iff j C ξ (b k)).mp (sample.1 k))
    unfold fullShapeJetTable fullShapeJetTableFor
    rw [eq]
  have tables : nativePhysicalPair j g₁ e C «D» ξ b Q = nativePhysicalPair j g₀ e C «D» ξ b Q :=
    congrArg (fun T : Fin 2 → Matrix «ι» (Fin 2) ℝ × Matrix «ι» (Fin 2) ℝ =>
      (openedRightTable (fun k => (T k).1),openedRightTable (fun k => (T k).2))) (funext table)
  unfold NativePhysicalSampleAt
  rw [tables]
  exact sample

/-- Pull back the purchased cell along the current material and full shape jet.
Its guard, continued point and entire original sampling estimate are retained. -/
private theorem native_purchased_cell_on_current_jet
    {X : Type*} [TopologicalSpace X] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : Type*} {B : Type*} {κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype κ] [DecidableEq κ] {r : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g₀ : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S, v≠0 → 0<g₀ v v) (e : Basis «ι» ℝ V)
    {C₀ : S →L[ℝ] N} {D₀ : V →L[ℝ] S →L[ℝ] N}
    (s : NativeCubicCenter r j g₀ e C₀ D₀ P B κ)
    (c : NativeMarkedCell r A P V S N «ι») (opened : IsOpen c.guard)
    (μ : MeasureTheory.Measure (NativeMarkSource r c.d)) (K : Set (NativeMarkSource r c.d))
    (O : Set X) (op : IsOpen O) (x : X) (hx : x∈O)
    (raw : X → A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) (cont : ContinuousOn raw O)
    (g : X → S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ y∈O, ∀ v:S, v≠0 → 0<g y v v)
    (onto : ∀ y∈O, Function.Surjective (raw y).2.1)
    (paid : c.works j g₀ e s μ K (raw x)) :
    let inc := fun t : X × NativeMarkSource r c.d => (raw t.1,t.2)
    let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
    let ξ := fun t => s.chart (1,c.angle (inc t))
    let rate := fun t : X × NativeMarkSource r c.d => nativePhysicalRatio j (g t.1) e (raw t.1).2.1 (raw t.1).2.2
      (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t))
    IsOpen guard ∧ (x,c.sectionPoint (raw x))∈guard ∧
      (∀ t∈guard, NativePhysicalSampleAt j (g t.1) e (raw t.1).2.1 (raw t.1).2.2
        (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t))) ∧
      NativeFiberSampling μ rate x (c.sectionPoint (raw x)) guard K c.scale c.constant c.cutoff := by
  intro inc guard ξ rate
  have samples := paid.2.2.2.2.2.2.2.2.2.2.2.1
  have fee := paid.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_,⟨hx,paid.1⟩,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have incContinuous : ContinuousAt inc t :=
      ((cont.continuousAt (op.mem_nhds ht.1)).comp continuousAt_fst).prodMk continuousAt_snd
    exact inter_mem ((op.preimage continuous_fst).mem_nhds ht.1) (incContinuous (opened.mem_nhds ht.2))
  · intro t ht
    exact native_sample_from_cell_in_chart_metric j g₀ (g t.1) pos₀ (pos t.1 ht.1) e
      (raw t.1).2.1 (raw t.1).2.2 (onto t.1 ht.1) (ξ t)
      (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t)) (samples (inc t) ht.2).1
  · intro a ha hcap
    obtain ⟨maps,bill⟩ := fee a ha hcap
    exact ⟨fun θ hθ => ⟨hx,maps hθ⟩,bill⟩

#print axioms native_sample_from_cell_in_chart_metric
#print axioms native_purchased_cell_on_current_jet

private theorem native_fiber_sampling_change_output
    {X Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g : X → S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (paid actual : X → S →L[ℝ] N) (dPaid dActual : X → V →L[ℝ] S →L[ℝ] N)
    (ξ : X×Z → StrongDual ℝ V) (b : X×Z → Fin 2 → StrongDual ℝ V)
    (Q : X×Z → Fin 2 → S) (H : X×Z → Matrix «ι» «ι» ℂ)
    (μ : MeasureTheory.Measure Z) (K : Set Z) («G» : Set (X×Z))
    (x : X) (o : Z) (scale fee : ℝ) (cutoff : ℕ)
    (changeAt : ∀ t∈«G», (∀ v:S,v≠0 → 0<g t.1 v v) ∧ Function.Surjective (paid t.1) ∧
      ∃ U:N ≃L[ℝ] N, (∀ v,actual t.1 v=U (paid t.1 v)) ∧
        ∀ h v,v∈(paid t.1).ker → dActual t.1 h v=U (dPaid t.1 h v))
    (samples : ∀ t∈«G»,NativePhysicalSampleAt j (g t.1) e (paid t.1) (dPaid t.1)
      (ξ t) (b t) (Q t) (H t))
    (bought : NativeFiberSampling μ (fun t => nativePhysicalRatio j (g t.1) e (paid t.1)
      (dPaid t.1) (ξ t) (b t) (Q t) (H t)) x o «G» K scale fee cutoff) :
    (∀ t∈«G»,nativePhysicalPair j (g t.1) e (actual t.1) (dActual t.1) (ξ t) (b t) (Q t) =
        nativePhysicalPair j (g t.1) e (paid t.1) (dPaid t.1) (ξ t) (b t) (Q t) ∧
      NativePhysicalSampleAt j (g t.1) e (actual t.1) (dActual t.1)
        (ξ t) (b t) (Q t) (H t)) ∧
    NativeFiberSampling μ (fun t => nativePhysicalRatio j (g t.1) e (actual t.1)
      (dActual t.1) (ξ t) (b t) (Q t) (H t)) x o «G» K scale fee cutoff := by
  have rateEq :
      (fun t : X×Z => nativePhysicalRatio j (g t.1) e (actual t.1) (dActual t.1)
        (ξ t) (b t) (Q t) (H t)) =
      (fun t : X×Z => nativePhysicalRatio j (g t.1) e (paid t.1) (dPaid t.1)
        (ξ t) (b t) (Q t) (H t)) := rfl
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨pos,onto,U,rows,jets⟩ := changeAt t ht
    have same := native_sample_output_change j (g t.1) pos e (paid t.1) (actual t.1)
      (dPaid t.1) (dActual t.1) U onto rows jets (ξ t) (b t) (Q t) (H t) (samples t ht)
    exact ⟨same.1,same.2.2⟩
  · rw [rateEq]
    exact bought

#print axioms native_fiber_sampling_change_output


/-- The same purchased fiber law and full physical pair on the actual row. -/
private theorem native_purchased_cell_on_physical_jet
    {X : Type*} [TopologicalSpace X] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : Type*} {B : Type*} {κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype κ] [DecidableEq κ] {r : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g₀ : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S, v≠0 → 0<g₀ v v) (e : Basis «ι» ℝ V)
    {C₀ : S →L[ℝ] N} {D₀ : V →L[ℝ] S →L[ℝ] N}
    (s : NativeCubicCenter r j g₀ e C₀ D₀ P B κ)
    (c : NativeMarkedCell r A P V S N «ι») (opened : IsOpen c.guard)
    (μ : MeasureTheory.Measure (NativeMarkSource r c.d)) (K : Set (NativeMarkSource r c.d))
    (O : Set X) (op : IsOpen O) (x : X) (hx : x∈O)
    (raw : X → A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) (cont : ContinuousOn raw O)
    (g : X → S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ y∈O, ∀ v:S, v≠0 → 0<g y v v)
    (onto : ∀ y∈O, Function.Surjective (raw y).2.1)
    (paid : c.works j g₀ e s μ K (raw x))
    (actual : X → S→L[ℝ]N) (dActual : X → V→L[ℝ]S→L[ℝ]N)
    (undo : ∀ y∈O,∃ U : N ≃L[ℝ] N,
      (∀ σ,actual y σ=U ((raw y).2.1 σ)) ∧
      ∀ d σ,σ∈(raw y).2.1.ker → dActual y d σ=U ((raw y).2.2 d σ)) :
    let inc := fun t : X × NativeMarkSource r c.d => (raw t.1,t.2)
    let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
    let ξ := fun t => s.chart (1,c.angle (inc t))
    let right := fun t => c.right (inc t)
    let left := fun t => c.left (inc t)
    let hess := fun t => c.hessian (inc t)
    IsOpen guard ∧ (x,c.sectionPoint (raw x))∈guard ∧
      (∀ t∈guard,nativePhysicalPair j (g t.1) e (actual t.1) (dActual t.1)
          (ξ t) (right t) (left t) =
        nativePhysicalPair j (g t.1) e (raw t.1).2.1 (raw t.1).2.2
          (ξ t) (right t) (left t) ∧
        NativePhysicalSampleAt j (g t.1) e (actual t.1) (dActual t.1)
          (ξ t) (right t) (left t) (hess t)) ∧
      NativeFiberSampling μ
        (fun t => nativePhysicalRatio j (g t.1) e (actual t.1) (dActual t.1)
          (ξ t) (right t) (left t) (hess t))
        x (c.sectionPoint (raw x)) guard K c.scale c.constant c.cutoff := by
  intro inc guard ξ right left hess
  obtain ⟨openGuard,hit,samples,fee⟩ := native_purchased_cell_on_current_jet
    j g₀ pos₀ e s c opened μ K O op x hx raw cont g pos onto paid
  have actualSamples := native_fiber_sampling_change_output
    j g e (fun y => (raw y).2.1) actual (fun y => (raw y).2.2) dActual
    ξ right left hess μ K guard x (c.sectionPoint (raw x)) c.scale c.constant c.cutoff
    (fun t ht => ⟨pos t.1 ht.1,onto t.1 ht.1,undo t.1 ht.1⟩) samples fee
  exact ⟨openGuard,hit,actualSamples.1,actualSamples.2⟩

#print axioms native_purchased_cell_on_physical_jet



end SampleGauge

variable {V : Type*} {S : Type*} {N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- The metric row right inverse is smooth for finite normed coordinates. -/
private theorem native_metric_row_right_inverse_smooth
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S,v≠0 → 0<g v v)
    (C : S →L[ℝ] N) (onto : Function.Surjective C) :
    ContDiffAt ℝ ∞ (metricRowRightInverse g) C := by
  have hT : ContDiff ℝ ∞ (fun B : S →L[ℝ] N => metricRowTranspose B) := by
    apply contDiff_clm_apply_iff.mpr
    intro ℓ
    exact (contDiff_const (c:=ℓ)).clm_comp contDiff_id
  have hGm : ContDiff ℝ ∞ (metricRowGram g (W:=N)) :=
    contDiff_id.clm_comp (contDiff_const.clm_comp hT)
  have hi := (metricRowGram_isInvertible g pos C onto).contDiffAt_map_inverse.comp C hGm.contDiffAt
  exact contDiffAt_const.clm_comp (hT.contDiffAt.clm_comp hi)

/-- The derivative of an output field contributes zero on the row kernel. -/
private theorem native_kernel_jet_of_output_germ
    (C «G» : V → S →L[ℝ] N) (L : V → N →L[ℝ] N) (x : V)
    (hC : DifferentiableAt ℝ C x) (hL : DifferentiableAt ℝ L x)
    (align : «G» =ᶠ[𝓝 x] fun y => (L y).comp (C y)) :
    ∀ t v, v∈(C x).ker → fderiv ℝ «G» x t v=L x (fderiv ℝ C x t v) := by
  have hd := (hL.hasFDerivAt.clm_comp hC.hasFDerivAt).congr_of_eventuallyEq align
  intro t v hv
  have formula : fderiv ℝ «G» x t v = L x (fderiv ℝ C x t v) + fderiv ℝ L x t (C x v) :=
    congrArg (fun T : V→L[ℝ] S→L[ℝ] N => T t v) hd.fderiv
  have z : C x v=0 := hv
  simpa only [z,map_zero,add_zero] using formula

/-- Smooth row fields determine a smooth output action from their pointwise
local output equivalences; no smooth choice of those equivalences is needed. -/
private theorem native_kernel_jet_of_local_output_maps
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S, v≠0 → 0<g v v)
    (C «G» : V→S→L[ℝ] N) (x : V) (hC : DifferentiableAt ℝ C x)
    (hG : DifferentiableAt ℝ «G» x) (onto : Function.Surjective (C x))
    (maps : ∀ᶠ y in 𝓝 x, ∃ U : N ≃L[ℝ] N, ∀ v, «G» y v=U (C y v)) :
    ∃ U : N ≃L[ℝ] N, (∀ v,«G» x v=U (C x v)) ∧
      ∀ t v, v∈(C x).ker → fderiv ℝ «G» x t v=U (fderiv ℝ C x t v) := by
  let R := fun y => metricRowRightInverse g (C y)
  let A := fun y => («G» y).comp (R y)
  have smoothR := native_metric_row_right_inverse_smooth g pos (C x) onto
  have dR : DifferentiableAt ℝ R x := (smoothR.differentiableAt (by simp)).comp x hC
  have dA : DifferentiableAt ℝ A x := (hG.hasFDerivAt.clm_comp dR.hasFDerivAt).differentiableAt
  have ontoNearby : ∀ᶠ y in 𝓝 x, Function.Surjective (C y) :=
    hC.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have agree : «G» =ᶠ[𝓝 x] fun y => (A y).comp (C y) := by
    filter_upwards [ontoNearby,maps] with y hy m
    obtain ⟨U,read⟩ := m
    have right : Function.RightInverse (R y) (C y) := metricRowRightInverse_rightInverse g pos (C y) hy
    apply ContinuousLinearMap.ext
    intro v
    change «G» y v = «G» y (R y (C y v))
    rw [read v,read (R y (C y v)),right (C y v)]
  obtain ⟨U,read⟩ := maps.self_of_nhds
  have right : Function.RightInverse (R x) (C x) := metricRowRightInverse_rightInverse g pos (C x) onto
  have atx (w:N) : A x w=U w := by
    change «G» x (R x w)=U w
    rw [read (R x w),right w]
  refine ⟨U,read,?_⟩
  intro t v hv
  exact (native_kernel_jet_of_output_germ C «G» A x hC dA agree t v hv).trans (atx _)

/-- Use the derivative of the actual changed row field, including the
derivative of its output change, in the original full jet test. -/
private theorem native_changed_row_test_jet
    (model gathered current : V → S →L[ℝ] N) (change : V → N →L[ℝ] N) (x : V)
    (fast : V →L[ℝ] S →L[ℝ] N) (η fee : ℝ)
    (dm : DifferentiableAt ℝ model x) (dc : DifferentiableAt ℝ current x)
    (du : DifferentiableAt ℝ change x) (unit : ‖change x‖ ≤ 1)
    (duOne : ‖fderiv ℝ change x‖ ≤ 1)
    (same : gathered =ᶠ[𝓝 x] fun z => (change z).comp (model z))
    (gap : _root_.dist (current x,fderiv ℝ current x) (model x,fderiv ℝ model x) < 2*η)
    (frozen : ‖fderiv ℝ gathered x-fast‖ ≤ fee) :
    let test := fun z : V => (change z).comp (current z)
    DifferentiableAt ℝ test x ∧
      _root_.dist (test x,fderiv ℝ test x) (gathered x,fast) < 4*η+fee ∧
      ∀ t σ, σ∈(current x).ker → fderiv ℝ test x t σ=change x (fderiv ℝ current x t σ) := by
  intro test
  let d0 := current x-model x
  let d1 := fderiv ℝ current x-fderiv ℝ model x
  have hTest := du.hasFDerivAt.clm_comp dc.hasFDerivAt
  have hGather := (du.hasFDerivAt.clm_comp dm.hasFDerivAt).congr_of_eventuallyEq same
  have ct (A : S→L[ℝ]N) : ‖(change x).comp A‖ ≤ ‖A‖ :=
    ((change x).opNorm_comp_le A).trans
      ((mul_le_mul_of_nonneg_right unit (norm_nonneg A)).trans_eq (one_mul _))
  have valueEq : test x-gathered x=(change x).comp d0 := by
    rw [same.self_of_nhds]
    apply ContinuousLinearMap.ext
    intro σ
    exact (map_sub (change x) (current x σ) (model x σ)).symm
  have valueLe : ‖test x-gathered x‖ ≤ ‖d0‖ := by
    rw [valueEq]
    exact ct d0
  have dirEq (t : V) : (fderiv ℝ test x-fderiv ℝ gathered x) t =
      (change x).comp (d1 t)+(fderiv ℝ change x t).comp d0 := by
    apply ContinuousLinearMap.ext
    intro σ
    have ht := congrArg (fun R : V→L[ℝ] S→L[ℝ]N => R t σ) hTest.fderiv
    have hg := congrArg (fun R : V→L[ℝ] S→L[ℝ]N => R t σ) hGather.fderiv
    change fderiv ℝ test x t σ-fderiv ℝ gathered x t σ = _
    rw [show fderiv ℝ test x t σ=change x (fderiv ℝ current x t σ)+fderiv ℝ change x t (current x σ) from ht,
      show fderiv ℝ gathered x t σ=change x (fderiv ℝ model x t σ)+fderiv ℝ change x t (model x σ) from hg]
    simp only [d0,d1,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  have derivLe : ‖fderiv ℝ test x-fderiv ℝ gathered x‖ ≤ ‖d1‖+‖d0‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro t
    rw [dirEq]
    have dUnit : ‖fderiv ℝ change x t‖ ≤ ‖t‖ :=
      ((fderiv ℝ change x).le_opNorm t).trans
        ((mul_le_mul_of_nonneg_right duOne (norm_nonneg t)).trans_eq (one_mul _))
    calc
      _ ≤ ‖(change x).comp (d1 t)‖+‖(fderiv ℝ change x t).comp d0‖ := norm_add_le _ _
      _ ≤ ‖d1 t‖+‖t‖*‖d0‖ := add_le_add (ct _) (((fderiv ℝ change x t).opNorm_comp_le d0).trans
        (mul_le_mul_of_nonneg_right dUnit (norm_nonneg d0)))
      _ ≤ ‖d1‖*‖t‖+‖t‖*‖d0‖ := add_le_add (d1.le_opNorm t) le_rfl
      _ = (‖d1‖+‖d0‖)*‖t‖ := by ring
  change max (_root_.dist (current x) (model x)) (_root_.dist (fderiv ℝ current x) (fderiv ℝ model x))<2*η at gap
  simp only [dist_eq_norm] at gap
  have g0 : ‖d0‖ < 2*η := (le_max_left _ _).trans_lt gap
  have g1 : ‖d1‖ < 2*η := (le_max_right _ _).trans_lt gap
  have feeNN : 0≤fee := (norm_nonneg _).trans frozen
  have twoPos : 0<2*η := (norm_nonneg _).trans_lt g0
  refine ⟨hTest.differentiableAt,?_,native_kernel_jet_of_output_germ current test change x dc du Filter.EventuallyEq.rfl⟩
  change max (_root_.dist (test x) (gathered x)) (_root_.dist (fderiv ℝ test x) fast) < _
  simp only [dist_eq_norm]
  apply max_lt
  · linarith only [valueLe,g0,twoPos,feeNN]
  · have dec : fderiv ℝ test x-fast=(fderiv ℝ test x-fderiv ℝ gathered x)+(fderiv ℝ gathered x-fast) := by abel
    rw [dec]
    exact (norm_add_le _ _).trans_lt (by linarith only [derivLe,g0,g1,frozen])

#print axioms native_changed_row_test_jet

/-- Recover a unit stress in the original kernel using its original
positive energy, uniformly over the same compact family of rows. -/
private theorem native_energy_unit_kernel_recovery
    {X S N : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S,v≠0 → 0<g v v)
    (C : X → S →L[ℝ] N) (cc : Continuous C) (onto : ∀ x,Function.Surjective (C x))
    (E : X×S → ℝ) (ce : Continuous E)
    (ep : ∀ x v,v≠0 → 0<E (x,v))
    (scale : ∀ x (v:S) (r:ℝ), E (x,r • v)=r*r*E (x,v))
    (ρ : ℝ) (hρ : 0<ρ) :
    ∃ δ>0,∀ x (F : S→L[ℝ] N),‖F-C x‖≤δ →
      ∀ v∈F.ker,E (x,v)=1 → ∃ u∈(C x).ker,E (x,u)=1 ∧ ‖v-u‖<ρ := by
  classical
  let W := {z : X×S | E z=1}
  have compact : IsCompact W :=
    CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_energy_shell E ce ep scale
  letI : CompactSpace W := isCompact_iff_compactSpace.mp compact
  let k := fun z : W => z.val.1
  let v := fun z : W => z.val.2
  have ck : Continuous k := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp continuous_subtype_val
  let R := fun z : W => metricRowRightInverse g (C (k z))
  have cr : Continuous R := continuous_iff_continuousAt.mpr fun z =>
    (native_metric_row_right_inverse_smooth g pos (C (k z)) (onto _)).continuousAt.comp (cc.comp ck).continuousAt
  let a := fun z : W => C (k z) (v z)
  have ca : Continuous a := (cc.comp ck).clm_apply cv
  let w := fun z => v z-R z (a z)
  have cw : Continuous w := cv.sub (cr.clm_apply ca)
  let e := fun z => E (k z,w z)
  have ee : Continuous e := ce.comp (ck.prodMk cw)
  let u := fun z => (Real.sqrt (e z))⁻¹ • w z
  let good := {z : W | 0<e z ∧ _root_.dist (v z) (u z)<ρ}
  have op : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have cu : ContinuousAt u z :=
      ((Real.continuous_sqrt.comp ee).continuousAt.inv₀ (Real.sqrt_pos.mpr hz.1).ne').smul cw.continuousAt
    exact (ee.continuousAt.eventually (Ioi_mem_nhds hz.1)).and
      ((cv.continuousAt.dist cu).eventually (Iio_mem_nhds hz.2))
  have live (z : W) (zero : a z=0) : z∈good := by
    have eqw : w z=v z := by change v z-R z (a z)=v z; rw [zero,map_zero,sub_zero]
    have eqe : e z=1 := by change E (k z,w z)=1; rw [eqw]; exact z.property
    change 0<e z ∧ _root_.dist (v z) ((Real.sqrt (e z))⁻¹ • w z)<ρ
    simpa only [eqe,Real.sqrt_one,inv_one,eqw,one_smul,dist_self] using
      And.intro (zero_lt_one : (0:ℝ)<1) hρ
  let defect := fun z : W => ‖a z‖/(1+‖v z‖)
  have de : Continuous defect :=
    ca.norm.div (continuous_const.add cv.norm)
      (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg (v z))).ne')
  have floor : ∃ d>0,∀ z∈goodᶜ,d≤defect z := by
    by_cases has : goodᶜ.Nonempty
    · obtain ⟨z,hz,low⟩ := op.isClosed_compl.isCompact.exists_isMinOn has de.continuousOn
      have nz : a z≠0 := fun h => hz (live z h)
      exact ⟨defect z,div_pos (norm_pos_iff.mpr nz) (by positivity),fun t ht => low ht⟩
    · exact ⟨1,zero_lt_one,fun z hz => (has ⟨z,hz⟩).elim⟩
  obtain ⟨d,hd,lower⟩ := floor
  refine ⟨d/2,half_pos hd,?_⟩
  intro x F hnear t ht unit
  let z : W := ⟨(x,t),unit⟩
  have zero : F t=0 := ht
  have price : ‖a z‖≤(d/2)*‖t‖ := by
    have eq : (C x-F) t=a z := by
      change (C x-F) t=C x t
      rw [ContinuousLinearMap.sub_apply,zero,sub_zero]
    rw [←eq]
    exact ((C x-F).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).le.trans hnear) (norm_nonneg t))
  have inside : z∈good := by
    by_contra hn
    have less : defect z≤d/2 := (div_le_iff₀ (by positivity : 0<1+‖t‖)).mpr
      (price.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (half_pos hd).le))
    exact (not_lt_of_ge (lower z hn)) (less.trans_lt (half_lt_self hd))
  have right := metricRowRightInverse_rightInverse g pos (C x) (onto x)
  have wk : w z∈(C x).ker := by
    change C x (t-metricRowRightInverse g (C x) (C x t))=0
    rw [map_sub,right (C x t),sub_self]
  refine ⟨u z,(C x).ker.smul_mem _ wk,?_,?_⟩
  · have h := scale x (w z) ((Real.sqrt (e z))⁻¹)
    have nz := (Real.sqrt_pos.mpr inside.1).ne'
    have sq := Real.sq_sqrt inside.1.le
    change E (x,(Real.sqrt (e z))⁻¹ • w z)=1
    rw [h]
    change (Real.sqrt (e z))⁻¹*(Real.sqrt (e z))⁻¹*e z=1
    field_simp [nz] <;> nlinarith only [sq]
  · simpa only [dist_eq_norm] using inside.2

#print axioms native_energy_unit_kernel_recovery

private theorem native_compact_unit_kernel_graph
    {X S N : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S,v≠0 → 0<g v v)
    (K : Set X) (hk : IsCompact K)
    (C : X→S→L[ℝ] N) (cc : ContinuousOn C K) (onto : ∀ x∈K,Function.Surjective (C x))
    (E : (↥K)×S → ℝ) (ce : Continuous E) (ep : ∀ x (v:S),v≠0 → 0<E (x,v))
    (scale : ∀ x (v:S) (r:ℝ),E (x,r • v)=r*r*E (x,v)) :
    let B := {z : X×S | ∃ hx : z.1∈K,E (⟨z.1,hx⟩,z.2)=1 ∧ C z.1 z.2=0}
    IsCompact B ∧ ∀ ρ>0,∃ δ>0,∀ x (hx : x∈K) (F : S→L[ℝ] N),
      ‖F-C x‖≤δ → ∀ v∈F.ker,E (⟨x,hx⟩,v)=1 →
      ∃ z : B, z.val.1=x ∧ ‖v-z.val.2‖<ρ ∧ _root_.dist (x,v) z.val<ρ := by
  classical
  intro B
  letI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp hk
  let Ck := fun x : K => C x.val
  have cont : Continuous Ck := continuousOn_iff_continuous_restrict.mp cc
  let P := fun z : (↥K)×S => (z.1.val,z.2)
  have hP : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let active := {z : (↥K)×S | E z=1} ∩ {z | Ck z.1 z.2=0}
  have cact : IsCompact active :=
    (CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_energy_shell E ce ep scale).inter_right
      (isClosed_eq ((cont.comp continuous_fst).clm_apply continuous_snd) continuous_const)
  have eq : B=P '' active := by
    ext z
    constructor
    · rintro ⟨hz,he,hz₀⟩
      exact ⟨(⟨z.1,hz⟩,z.2),⟨he,hz₀⟩,rfl⟩
    · rintro ⟨w,⟨he,hz₀⟩,rfl⟩
      exact ⟨w.1.property,he,hz₀⟩
  have compact : IsCompact B := by rw [eq]; exact cact.image hP
  refine ⟨compact,?_⟩
  intro ρ hρ
  obtain ⟨δ,hδ,back⟩ := native_energy_unit_kernel_recovery g pos Ck cont
    (fun x => onto x.val x.property) E ce ep scale ρ hρ
  refine ⟨δ,hδ,?_⟩
  intro x hx F hnear v hv unit
  obtain ⟨u,hu,eu,cost⟩ := back ⟨x,hx⟩ F hnear v hv unit
  refine ⟨⟨(x,u),⟨hx,eu,hu⟩⟩,rfl,cost,?_⟩
  change _root_.dist ((x,v):X×S) (x,u)<ρ
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
  exact cost

#print axioms native_compact_unit_kernel_graph


#print axioms native_metric_row_right_inverse_smooth
#print axioms native_sample_output_change
#print axioms native_kernel_jet_of_output_germ
#print axioms native_kernel_jet_of_local_output_maps
end NativeGauge
end CriticalEmbedding.Installation.TerminalSampledShape
end

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 400

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open DirectedMasterFunding CriticalEmbedding.ThirdBatch07.TerminalMixedGram

private theorem sampled_ratio_bound {m : ℕ} {τ A : ℝ} {t : Fin m → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ i, t i ∈ Ioc (0:ℝ) 1) (hA : 0 < A) :
    0 < A * Installation.FiniteStageMetricBudget.totalRatio τ t ∧
    A * Installation.FiniteStageMetricBudget.totalRatio τ t ≤ A := by
  have pos : 0 < ∏ i, t i := Finset.prod_pos fun i _ => (ht i).1
  have unit : (∏ i, t i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  exact ⟨mul_pos hA (mul_pos hτ.1 pos),
    mul_le_of_le_one_right hA.le ((mul_le_of_le_one_right hτ.1.le unit).trans hτ.2)⟩

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory (𝓘(ℝ,(CriticalEmbedding.E n))) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,(CriticalEmbedding.E n))) ∞ (CriticalEmbedding.E n) (TangentSpace (𝓘(ℝ,(CriticalEmbedding.E n))) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

local notation "sampleProbeValues" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => (IM).prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

open MeasureTheory
open scoped MeasureTheory


local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n:=n) q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open CriticalEmbedding.NewBatch09
local notation "sampleRetainedSite" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "sampleHeightDim" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E (((n-2)*(n-1)/2))) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode (n:=n) q) pulse


variable (hh : ContMDiff (𝓘(ℝ,(CriticalEmbedding.E n))) 𝓘(ℝ,CriticalEmbedding.E (((n-2)*(n-1)/2))) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ((materialPulseInterval 4).2.1.le) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B)
  (q : ((Fin (Module.finrank ℝ (((Fin (4*n)) → FourEnergy →L[ℝ] (ReferenceAmbient n)))) → ℝ))) (u : M → (ReferenceAmbient n))

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁).family (n := n) A) A price η u
local notation "samplePhysicalGraph" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : (OriginalGraphAt g₀ g h₇ height s dist cb db lim f (((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength)).family (n := n) A) A price η u))

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "sampleInitialGraph" => referenceGraph u physicalHeight s
local notation "sampleGraphColumns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "sampleSlopes" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "sampleStage" => realize (n := n) innerData sampleGraphColumns sampleInitialGraph width sampleSlopes pulseWidth αp
variable (doors : ∀ j≤(«D».beforePulse),ProjectionDoor (n := n) ((realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s place.immersive place.door weak ((fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))) (referenceGraph u (inventoryHeight «D» height) s) width ((fun i : Fin «D».beforePulse => A*ratios i)) pulseWidth ((A*rp))) j).F ((realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s place.immersive place.door weak ((fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))) (referenceGraph u (inventoryHeight «D» height) s) width ((fun i : Fin «D».beforePulse => A*ratios i)) pulseWidth ((A*rp))) (j+1)).F)
local notation "sampleHistoryRows" => historyDebit (n := n) innerData sampleGraphColumns sampleInitialGraph width sampleSlopes pulseWidth αp
local notation "slope" => historySlope sampleSlopes αp
local notation "carry" => realize_carries innerData sampleGraphColumns sampleInitialGraph width sampleSlopes pulseWidth αp valid doors bCount
local notation "prior" => sampleStage bCount
local notation "speed" => incomingPulseMark innerData sampleGraphColumns sampleInitialGraph prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "sampleFourierTable" => Th time
local notation:max "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((sampleFourierTable).residualGram H₁ A x v w) +
  ∑ i∈(H₁).axes,formalTrigMean ((sampleFourierTable).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (sampleStage j).F)
local notation "errs" => ActualMetricHistory.stageError moves sampleHistoryRows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width sampleSlopes pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff (𝓘(ℝ,(CriticalEmbedding.E n))) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  sampleFourierTable lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "samplePaidColumns" => criticalHistoryColumns «D» h₇ sampleGraphColumns
local notation "pre" => historyMap (n := n) innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap sampleFourierTable H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => Endpoint.InvoicePrimitives.physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation:max "chartBill" i:arg => Endpoint.InvoicePrimitives.nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => Endpoint.InvoicePrimitives.jetWithNativeTangentLift
  (Endpoint.InvoicePrimitives.receiptCarriedWindow (terminalFourierChartData sampleFourierTable (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))


variable {atlas}
variable (U : PrefixChartCollars atlas («D».beforePulse))
local notation "Pheight" => criticalHeightReadout n h₇
local notation "path" => nativeInstalledHistory (n:=n) innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp Fout

local notation:max "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation:max "prepared" i:arg y:arg start:arg => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation:max "sampleFundedWindow" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)


open SignedPencils.P04 Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar
open scoped NNReal
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin («D».beforePulse) ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation:max "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "sampleRoomCore" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation:max "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => (fun j : Fin bCount => donorFraction χ
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation:max "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width sampleSlopes pulseWidth αp doors a (pull i) (w).point

private theorem native_euclidean_packet_stress_dim
    (ord₀ : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal)) :
    Module.finrank ℝ (StressCoordinateModel n) = criticalDim n ∧
    Module.finrank ℝ (StressCoordinateModel n) = qFrame+n := by
  have dim₀ : Module.finrank ℝ (StressCoordinateModel n) = (n+1).choose 2 := finrank_euclideanSpace_fin
  have slots : qFrame = bCount+(1+((2*n-1)-n)) := by simpa using Fintype.card_congr ord₀
  have held := «D».heldCount
  have total := CriticalEmbedding.Coefficients.stressHeldCount pos
  exact ⟨dim₀.trans (CriticalEmbedding.Coefficients.stressCoordinateCount n),by omega⟩

#print axioms native_euclidean_packet_stress_dim

/-- A finite partition is supported in the actual open funded rooms for every
native rescaling of their charts. -/
private theorem native_funded_room_partition_support :
    let patch := fun a : ↥rooms.centers =>
      (atlas.chart (rooms.chart a.val)).source ∩
        (atlas.chart (rooms.chart a.val)) ⁻¹' (roomBase a.val)
    ∃ part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M),
      (part.IsSubordinate patch ∧
        ∀ a,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part a x))) ∧
      (∀ x : M, ∑ a, part a x = 1) ∧
      ∀ (c : «ι» → Model) (s₀ : Installation.FiniteInstallationFamily.Scale) (a : ↥rooms.centers),
        let i := rooms.chart a.val
        let e := atlas.nativeCharts c s₀ i
        let K := e '' tsupport (part a)
        let V := (fun y : Model => c i + (s₀:ℝ) • y) ⁻¹' (roomBase a.val)
        IsCompact K ∧ K ⊆ V ∧
          ∀ y ∈ e.target, y ∉ K → part a (e.symm y) = 0 := by
  classical
  intro patch
  have opened (a : ↥rooms.centers) : IsOpen (patch a) :=
    (atlas.chart (rooms.chart a.val)).continuousOn.isOpen_inter_preimage
      (atlas.chart (rooms.chart a.val)).open_source Metric.isOpen_ball
  have covered : (univ : Set M) ⊆ ⋃ a : ↥rooms.centers, patch a := by
    intro x _
    obtain ⟨a,ha,inSource,inBall⟩ := rooms.covers x
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,inSource,inBall⟩
  obtain ⟨θ₀,sub₀⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ patch opened covered
  let den := fun x : M => ∑ a : ↥rooms.centers,(θ₀ a x)^2
  have hden (x : M) : 0 < den x := by
    obtain ⟨a,ha⟩ := θ₀.exists_pos_of_mem (mem_univ x)
    exact (sq_pos_of_pos ha).trans_le (Finset.single_le_sum
      (s:=Finset.univ) (f:=fun b : ↥rooms.centers=>(θ₀ b x)^2)
      (fun b _=>sq_nonneg _) (Finset.mem_univ a))
  have denReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ den :=
    contMDiff_finsetSum (t := Finset.univ) (fun a _=>(θ₀ a).contMDiff.pow 2)
  let amp₀ := fun (a : ↥rooms.centers) (x : M) => θ₀ a x / Real.sqrt (den x)
  have ampNonneg (a) (x) : 0 ≤ amp₀ a x := div_nonneg (θ₀.nonneg a x) (Real.sqrt_nonneg _)
  have ampReg (a) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (amp₀ a) := by
    intro x
    have sr : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.sqrt t)⁻¹) (den x) :=
      (Real.contDiffAt_sqrt (hden x).ne').inv (Real.sqrt_pos.mpr (hden x)).ne'
    simpa only [amp₀,div_eq_mul_inv] using
      ((θ₀ a).contMDiff x).mul (sr.contMDiffAt.comp x (denReg x))
  have squaredSum (x : M) : ∑ a : ↥rooms.centers,(amp₀ a x)^2 = 1 := by
    calc
      (∑ a : ↥rooms.centers,(amp₀ a x)^2) = den x / den x := by
        simp only [amp₀,div_pow,←Finset.sum_div,Real.sq_sqrt (hden x).le,den]
      _ = 1 := div_self (hden x).ne'
  let part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M) := {
    toFun := fun a => ⟨fun x => (amp₀ a x)^2,(ampReg a).pow 2⟩
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := fun _ _ => sq_nonneg _
    sum_eq_one' := fun x _ => by simpa only [finsum_fintype] using squaredSum x
    sum_le_one' := fun x => by simpa only [finsum_fintype] using (squaredSum x).le }
  have sameSupp (a : ↥rooms.centers) : tsupport (part a)=tsupport (θ₀ a) := by
    apply congrArg closure
    ext x
    change (amp₀ a x)^2≠0 ↔ θ₀ a x≠0
    constructor
    · intro h nz
      exact h (by simp only [amp₀,nz,zero_div,zero_pow (by decide : 2≠0)])
    · intro h
      exact pow_ne_zero 2 (div_ne_zero h (Real.sqrt_pos.mpr (hden x)).ne')
  have sub : part.IsSubordinate patch := fun a => (sameSupp a).subset.trans (sub₀ a)
  have rootReg (a : ↥rooms.centers) :
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part a x)) := by
    have same : (fun x : M => Real.sqrt (part a x))=amp₀ a :=
      funext (fun x => Real.sqrt_sq (ampNonneg a x))
    rw [same]
    exact ampReg a
  refine ⟨part,⟨sub,rootReg⟩,fun x => by simpa only [finsum_fintype] using part.sum_eq_one (mem_univ x),?_⟩
  intro c s₀ a i e K V
  have ins : tsupport (part a) ⊆ e.source := fun x hx => (sub a hx).1
  refine ⟨(isClosed_tsupport (part a)).isCompact.image_of_continuousOn (e.continuousOn.mono ins),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have read : c i + (s₀:ℝ) • e x = atlas.chart i x :=
      (nativeCoordinateHomeomorph (c i) s₀).symm_apply_apply (atlas.chart i x)
    change c i + (s₀:ℝ) • e x ∈ roomBase a.val
    rw [read]
    exact (sub a hx).2
  · intro y hy off
    by_contra nonzero
    exact off ⟨e.symm y,subset_tsupport _ nonzero,e.right_inv hy⟩

#print axioms native_funded_room_partition_support

/-- Choose the actual open observation domain and its compact support from
one funded partition, with the original weighted forcing on that domain. -/
private theorem native_funded_room_sampling_domains :
    let patch := fun l : ↥rooms.centers => (atlas.chart (rooms.chart l.val)).source ∩
      (atlas.chart (rooms.chart l.val)) ⁻¹' roomBase l.val
    ∃ part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M),
      (part.IsSubordinate patch ∧
        ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part l x))) ∧
      (∀ x : M, ∑ l, part l x=1) ∧
      ∀ (c : «ι» → Model) (scale : Installation.FiniteInstallationFamily.Scale) (l : ↥rooms.centers)
        {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (rawForce : Model → E₁),
    let i := rooms.chart l.val
    let e := atlas.nativeCharts c scale i
    let V := (fun y : Model => c i+(scale:ℝ) • y) ⁻¹' roomBase l.val
    let K := e '' tsupport (part l)
    let force := fun y => part l (e.symm y) • rawForce y
    ContDiffOn ℝ ∞ rawForce V →
    ∃ z∈V, IsOpen V ∧ V⊆atlas.observationSet c scale i ∧ V⊆e.target ∧
      IsCompact K ∧ K⊆V ∧ ContDiffOn ℝ ∞ force V ∧ (∀ y∈V,y∉K → force y=0) := by
  classical
  intro patch
  obtain ⟨part,sub,total,supportAt⟩ := native_funded_room_partition_support (atlas:=atlas) (U:=U) rooms
  refine ⟨part,sub,total,?_⟩
  intro c scale l E₁ instGroup instSpace rawForce i e V K force forceRegular
  let co := nativeCoordinateHomeomorph (c i) scale
  let z := co (atlas.chart i l.val)
  have pos : 0<rooms.radius l.val/8 := by linarith [rooms.positive l.val]
  have hit : c i+(scale:ℝ) • z=atlas.chart i l.val := co.symm_apply_apply _
  have hz : z∈V := by
    change c i+(scale:ℝ) • z∈Metric.ball (atlas.chart i l.val) (rooms.radius l.val/8)
    rw [hit]
    exact Metric.mem_ball_self pos
  have seen : V⊆atlas.observationSet c scale i := by
    intro y hy
    have hc := rooms.supported l.val (c i+(scale:ℝ) • y)
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (show rooms.radius l.val/8≤rooms.radius l.val by linarith [rooms.positive l.val]) hy))
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (c i) scale)
    rw [nativeOuterCutoff_tsupport]
    exact subset_tsupport _ (hc.2.1.trans_ne one_ne_zero)
  have into : V⊆e.target := seen.trans (nativeOuterCutoff_support_in_chart (atlas.supportCutoff i) (c i) scale)
  obtain ⟨hK,body,offPart⟩ := supportAt c scale l
  have reg : ContDiffOn ℝ ∞ (fun y=>part l (e.symm y)) V := by
    intro y hy
    have cy := contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (atlas.smoothChart i) (c i) scale) (into hy)
    exact (((part l).contMDiff.contMDiffAt.comp y cy).contDiffAt).contDiffWithinAt
  refine ⟨z,hz,Metric.isOpen_ball.preimage (continuous_const.add (continuous_const.smul continuous_id)),
    seen,into,hK,body,reg.smul forceRegular,?_⟩
  intro y hy off
  have zero := offPart y (into hy) off
  exact (congrArg (fun r : ℝ => r • rawForce y) zero).trans (zero_smul _ _)

#print axioms native_funded_room_sampling_domains

/-- Splitting the complete old forcing preserves its value, including every
component, and sends each active summand to its own funded room. -/
private theorem native_funded_room_split_forcing
    {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    (part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M))
    (sub : part.IsSubordinate (fun a =>
      (atlas.chart (rooms.chart a.val)).source ∩
        (atlas.chart (rooms.chart a.val)) ⁻¹' (roomBase a.val)))
    (c : «ι» → Model) (s₀ : Installation.FiniteInstallationFamily.Scale) (i : «ι») (mask : M → ℝ) (w : Model → E₁) :
    let old := atlas.nativeCharts c s₀ i
    let F := fun y : Model => -(mask (old.symm y) • w y)
    (fun y : Model => ∑ a : ↥rooms.centers, part a (old.symm y) • F y) = F ∧
      ∀ (a : ↥rooms.centers) (y : Model), part a (old.symm y) • F y ≠ 0 →
        let p := old.symm y
        let e := atlas.nativeCharts c s₀ (rooms.chart a.val)
        e p ∈ e '' tsupport (part a) ∧ e.symm (e p) = p := by
  classical
  intro old F
  constructor
  · funext y
    have total : (∑ a : ↥rooms.centers, part a (old.symm y)) = 1 := by
      simpa only [finsum_fintype] using part.sum_eq_one (mem_univ (old.symm y))
    change (∑ a : ↥rooms.centers, part a (old.symm y) • F y) = F y
    rw [← Finset.sum_smul, total, one_smul]
  · intro a y active p e
    have hn : part a p ≠ 0 := fun h => active (by
      change part a p • F y = 0
      rw [h,zero_smul])
    have hit : p ∈ tsupport (part a) := subset_tsupport _ hn
    exact ⟨⟨p,hit,rfl⟩,e.left_inv (sub a hit).1⟩

#print axioms native_funded_room_split_forcing

private theorem native_funded_room_refined_forcing
    {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    (part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M))
    (sub : part.IsSubordinate (fun a =>
      (atlas.chart (rooms.chart a.val)).source ∩
        (atlas.chart (rooms.chart a.val)) ⁻¹' (roomBase a.val)))
    (c : «ι» → Model) (s₀ : Installation.FiniteInstallationFamily.Scale) (i : «ι») (mask : M → ℝ) (w : Model → E₁)
    {J₁ : ↥rooms.centers → Type*} [∀ a,Fintype (J₁ a)]
    (θ : ∀ a,J₁ a → Model → ℝ)
    (localOne : ∀ a,∀ z∈(atlas.nativeCharts c s₀ (rooms.chart a.val)) '' tsupport (part a),
      (∑ t,θ a t z)=1) :
    let old := atlas.nativeCharts c s₀ i
    let F₁ := fun y : Model => -(mask (old.symm y) • w y)
    (fun y : Model => ∑ a : ↥rooms.centers, ∑ t : J₁ a,
      θ a t (atlas.nativeCharts c s₀ (rooms.chart a.val) (old.symm y)) •
        (part a (old.symm y) • F₁ y)) = F₁ := by
  classical
  intro old F₁
  have first := (native_funded_room_split_forcing part sub c s₀ i mask w).1
  funext y
  refine Eq.trans (Finset.sum_congr rfl ?_) (congrFun first y)
  intro a _
  by_cases h : part a (old.symm y)=0
  · simp only [h,zero_smul,smul_zero,Finset.sum_const_zero]
  · have zIn : atlas.nativeCharts c s₀ (rooms.chart a.val) (old.symm y) ∈
        (atlas.nativeCharts c s₀ (rooms.chart a.val)) '' tsupport (part a) :=
      ⟨old.symm y,subset_tsupport _ h,rfl⟩
    rw [←Finset.sum_smul,localOne a _ zIn,one_smul]

#print axioms native_funded_room_refined_forcing

/-- The complete placed field can be split over the funded rooms while its
sum and its physical strain on both tangent arguments remain equal. -/
private theorem native_funded_room_split_placed
    (part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M))
    (P : Convergence.QuarticMeanField n M) (F₀ : M → Target) (σ₀ : ℝ) :
    ∃ Q₀ : ↥rooms.centers → Convergence.QuarticMeanField n M,
      (∀ a x, (Q₀ a).field x = part a x • P.field x) ∧
      (∀ a, tsupport (Q₀ a).field ⊆ tsupport (part a) ∩ tsupport P.field) ∧
      (∑ a, (Q₀ a).field) = P.field ∧
      ∀ x : M, ∀ v w : TangentSpace IM x,
        linearStrain (I:=IM) σ₀ F₀ P.field x v w =
          ∑ a, linearStrain (I:=IM) σ₀ F₀ (Q₀ a).field x v w := by
  classical
  let pieces (a : ↥rooms.centers) : Convergence.QuarticMeanField n M :=
    ⟨fun x => part a x • P.field x, (part a).contMDiff.smul P.smooth⟩
  have support (a : ↥rooms.centers) : tsupport (pieces a).field ⊆ tsupport (part a) ∩ tsupport P.field := by
    apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
    intro x hx
    have nonzero : part a x • P.field x ≠ 0 := hx
    exact ⟨subset_tsupport _ (fun h => nonzero (by rw [h,zero_smul])),
      subset_tsupport _ (fun h => nonzero (by rw [h,smul_zero]))⟩
  have whole : (∑ a, (pieces a).field) = P.field := by
    funext x
    have total : (∑ a, part a x) = 1 := by
      simpa only [finsum_fintype] using part.sum_eq_one (mem_univ x)
    simp only [Finset.sum_apply, pieces]
    rw [← Finset.sum_smul,total,one_smul]
  refine ⟨pieces,fun _ _ => rfl,support,whole,?_⟩
  intro x v w
  simpa only [whole] using (Endpoint.finite_normal_mean_strain Finset.univ pieces F₀ σ₀).2 x v w

#print axioms native_funded_room_split_placed

/-- Observer coordinates retain the exact kernel remainder of the placed
normal mean on the same two transported tangent arguments. -/
private theorem native_placed_observer_kernel_balance
    {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {k₀ : ℕ} {F₀ : M → CriticalEmbedding.E (criticalDim n)} {σ₀ : ℝ}
    (owner observer : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (chartData : Endpoint.NormalMeanChart (n:=n) S₀ k₀ F₀ owner σ₀)
    (P : Convergence.QuarticMeanField n M)
    (hOwner : owner ∈ IsManifold.maximalAtlas IM ∞ M)
    (hObserver : observer ∈ IsManifold.maximalAtlas IM ∞ M)
    (hF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₀) (hσ : σ₀ ≠ 0)
    (y : Model) (hy : y ∈ observer.target) (samePoint : observer.symm y ∈ owner.source)
    (active : owner (observer.symm y) ∈ chartData.domain)
    (placed : P.field ∘ (owner.symm : Model → M) =ᶠ[𝓝 (owner (observer.symm y))] chartData.position)
    (v₁ v₂ : Model) :
    let coord := (owner : M → Model) ∘ (observer.symm : Model → M)
    let tensor := chartData.stress.symm (symmetricSquareProduct Model
      (fderiv ℝ coord y v₁) (fderiv ℝ coord y v₂))
    quarticPacketComponent observer v₁ v₂ (linearStrain (I:=IM) σ₀ F₀ P.field) y +
      chartData.forcing (coord y) (chartData.kernelPart (coord y) tensor) =
      chartData.forcing (coord y) tensor := by
  intro coord tensor
  have trans := Convergence.quarticPacketComponent_chart_transition owner observer hOwner hObserver
    (linearStrain (I:=IM) σ₀ F₀ P.field) y v₁ v₂ hy samePoint
  have ownRead := chartData.strain (P:=P) hOwner hF hσ active placed
    (fderiv ℝ coord y v₁) (fderiv ℝ coord y v₂)
  exact (congrArg (fun t : ℝ => t + chartData.forcing (coord y)
    (chartData.kernelPart (coord y) tensor)) (trans.trans ownRead)).trans (sub_add_cancel _ _)

#print axioms native_placed_observer_kernel_balance

open Installation.PulseStageMetricBudget

private theorem old_frame_strength_smooth_of_columns
    {n p q : ℕ} (fr : OldFrame n p q) {O : Set (CriticalEmbedding.E n)}
    (hO : IsOpen O) {C : ℝ} (hC : 1 ≤ C)
    (axisSmooth : ∀ r, ContDiffOn ℝ ∞
      (fun x => fr.frame x (EuclideanSpace.single r (1:ℝ))) O)
    (cutSmooth : ∀ r, fr.kind r = .ordinary → ContDiffOn ℝ ∞ (fr.cutoff r) O)
    (cutRange : ∀ r x, x ∈ O → fr.kind r = .ordinary →
      0 ≤ fr.cutoff r x ∧ fr.cutoff r x ≤ 1) :
    ContDiffOn ℝ ∞ (fun x => (fr.frame x).toContinuousLinearMap) O ∧
    ContDiffOn ℝ ∞ (terminalHeldStrength fr C) O := by
  have zeroJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : CriticalEmbedding.E n → E} (sm : ContDiffOn ℝ ∞ g O)
      (bound : ∀ x ∈ O, ‖g x‖ ≤ 1) :
      JetBudget 0 nativeScale O O g 1 := by
    refine ⟨sm.of_le (by simp),zero_le_one,?_⟩
    intro d hd x hx
    have hd₀ : d = 0 := by omega
    subst d
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using bound x hx
  have raw0 : TerminalOldOperatorMaterials 0 O O fr (fun _ => 1) (fun _ => 1) := {
    basisSmooth := axisSmooth
    basisJet := fun r => zeroJet (axisSmooth r) (fun x _ => by
      rw [(fr.frame x).norm_map]
      have unit : ‖EuclideanSpace.single r (1:ℝ)‖ = 1 := by
        simpa only [EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one r
      exact unit.le)
    cutoffSmooth := cutSmooth
    cutoffJet := fun r hr => zeroJet (cutSmooth r hr) (fun x hx => by
      obtain ⟨lo,hi⟩ := cutRange r x hx hr
      simpa only [Real.norm_eq_abs,abs_of_nonneg lo] using hi) }
  exact ⟨(raw0.unweighted hO Subset.rfl).1,(raw0.held hO Subset.rfl hC).1⟩

#print axioms old_frame_strength_smooth_of_columns

include hh in
private theorem funded_room_old_frame_strength_smooth
    (a : M) (center : Model) (start : Local) (j : ℕ) (cost : ShapePrices)
    (regular : ∀ s, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (samplePaidColumns).inChart e
    let Ω := roomAt a
    let K := sampleRoomCore a
    let w₀ := sampleFundedWindow i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let fr := actualFrame a i w
    let axis := fun (r : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (samplePhysicalGraph ∘ (e.symm : Model→M)) width sampleSlopes bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    let traj := realize (n:=n) innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp
    ShapeInputs j K Ω (fun _=>charge) cost w fr →
    (traj (bCount+1)).InChart post e Ω →
    (∀ r, ContDiffOn ℝ ∞ (post.read (axis r)) Ω) →
    ContDiffOn ℝ ∞ (fun y => (fr.frame y).toContinuousLinearMap) w.domain ∧
    ContDiffOn ℝ ∞ (terminalHeldStrength fr w.C) w.domain := by
  intro i e cd cb Ω K w₀ V w fr axis past post traj H chart smoothAxes
  have sub : Ω ⊆ U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4 ≤ rooms.radius a by
        linarith [rooms.positive a]) hx))).1
  have inChart := (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)).mono
    (sub.trans (U.patch_target i))
  have aff : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul (w.scale:ℝ))
  have carriedValid := (critical_history_valid «D» h₇ innerData sampleGraphColumns u height s).mpr valid
  have carriedDoors := (critical_history_doors «D» h₇ innerData sampleGraphColumns u height s
    width sampleSlopes pulseWidth αp).mpr doors
  have frameId := realizedRecipeFrame_withColumns names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    fraction strength samplePhysicalGraph (seeds.critical a) (samplePaidColumns).weak samplePaidColumns (seeds.critical_columns a)
    width sampleSlopes pulseWidth αp (pull i) w.point carriedValid carriedDoors
  change fr = _ at frameId
  have axisEq (r : Fin qFrame) : EqOn
      (fun y => fr.frame y (EuclideanSpace.single r (1:ℝ)))
      ((post.read (axis r)) ∘ w.point) w.domain := by
    intro y hy
    rw [frameId]
    have op := congrArg (fun T : Target →L[ℝ] Target => T (axis r (w.point y)))
      (chart.operator_eq (H.valid.material hy))
    simpa only [axis,EuclideanSpace.basisFun_apply,Function.comp_apply] using op
  have cutEq (r : Fin qFrame) (ordinary : fr.kind r = .ordinary) :
      ∃ k : Fin bCount, fr.cutoff r = (fraction k ∘ (pull i)) ∘ w.point := by
    rw [frameId] at ordinary ⊢
    rcases tag : names r with k | u
    · exact ⟨k,by funext y; simp [recipeTerminalFrame,tag]⟩
    · rcases u with spare | extra <;> simp [recipeTerminalFrame,recipeKind,tag] at ordinary
  apply old_frame_strength_smooth_of_columns fr H.valid.openDomain H.valid.C_ge
  · intro r
    exact ((smoothAxes r).comp aff.contDiffOn H.valid.material).congr (axisEq r)
  · intro r ordinary
    obtain ⟨k,hk⟩ := cutEq r ordinary
    rw [hk]
    have sm : ContDiffOn ℝ ∞ (fraction k ∘ (pull i)) Ω :=
      ((donorFraction_smooth χ regular upperSiteLabel k.castSucc).comp_contMDiffOn inChart).contDiffOn
    exact sm.comp aff.contDiffOn H.valid.material
  · exact H.cutoff_range

#print axioms funded_room_old_frame_strength_smooth

include rawSmooth in
private theorem funded_original_room_material (a : M) (hn : 100 ≤ n)
    (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (posCharge : 0 < charge) :
    let i := rooms.chart a
    let Ω := roomAt a
    let K := sampleRoomCore a
    let zeroTime := fun _ : M => (⟨0, by simp⟩ : Time)
    let T0 := terminalFourierChartData (Th zeroTime) (pull i)
    let base := terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) (pull i)
    ∃ S0 : FourPartEntryMaterial T0 base,
      S0.compact = K ∧ S0.openSet = Ω ∧ S0.initial = (fun _ => charge) := by
  classical
  intro i Ω K zeroTime T0 base
  have target : Ω ⊆ (atlas.chart i).target := by
    intro x hx
    have hr := rooms.positive a
    have hx' := rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a / 4 ≤ rooms.radius a by linarith) hx))
    exact U.patch_target i hx'.1
  have sep := (HistoryCoordinates.innerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code
    seed χ weight weak fields (fun _ _ => 1) (fun _ => 1) 1 1 1
    orderₚ B spray (materialRawDecode (n:=n) q) zeroTime hn hz).1
  have row (k : Register n → ℤ) :
      ContDiffOn ℝ ∞ (fun y => T0.physicalReading 1 y k) Ω :=
    chart_reading_smooth («D» := «D») (seed := seed) (spray := spray)
      (q := materialRawDecode (n:=n) q) (atlas := atlas) rawSmooth i k Ω target
  let S0 : FourPartEntryMaterial T0 base := {
    compact := K
    openSet := Ω
    initial := fun _ => charge
    separated := ⟨sep.master, sep.masterOpp, sep.residual, sep.residualOpp⟩
    isCompact := isCompact_closedBall _ _
    isOpen := Metric.isOpen_ball
    included := Metric.closedBall_subset_ball (by
      change rooms.radius a / 8 < rooms.radius a / 4
      linarith [rooms.positive a])
    phases := fun j => row (baseRow T0 base j)
    eventPhases := by
      intro o
      unfold materialEventPhase
      exact row _
    ceiling := fun _ => posCharge.le }
  exact ⟨S0, rfl, rfl, rfl⟩

#print axioms funded_original_room_material

include hh in
/-- The actual funded terminal waveform on one room, with one shape witness and one
original material chosen before every observation point. The material fields are
transported along their equalities, and the history keeps its actual final debit. -/
private theorem funded_applied_last_waveform_at_room (a : M) (center : Model) (start : Local) (j : ℕ)
    (order : j+1≤J) (L B₀ low : ℝ) (hL : 0<L) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (regular : ∀ s,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) (ranged : ∀ s,range (χ s)⊆Icc 0 1)
    (outer : ∀ s,tsupport (d s)⊆interior {x | ds s x=1})
    (layer : ∀ s,tsupport (d s)⊆interior {x | χ s x=1} ∧ tsupport (χ s)⊆interior {x | ds s x=1})
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (rateO : sampleSlopes=(fun j => L*(width j:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) (posCharge : 0 < charge) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (samplePaidColumns).inChart e
    let Ω := roomAt a
    let K := sampleRoomCore a
    let w₀ := sampleFundedWindow i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (samplePhysicalGraph ∘ (e.symm : Model→M)) width sampleSlopes bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
      (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i center start j hist fees divided →
    PrefixChartReadings innerData samplePaidColumns samplePhysicalGraph e (U.patch i) J width pulseWidth sampleSlopes αp L B₀ low column cap →
    (∀ r,ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis r)) axes) →
    (∀ r (S : Set Model),S⊆Ω → JetBudget J pulseWidth Ω S (fraction r ∘ (e.symm : Model→M)) 2) →
    let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
    let T0 := terminalFourierChartData (Th zeroTime) (pull i)
    let base := terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) (pull i)
    let Hc := terminalDebitChartData H₁ (pull i)
    let bg : Endpoint.TerminalBackground (Fin bCount) Model :=
      ⟨Hc.ordinaryWeight,Hc.pulseAmplitude,Hc.pulseEnergy,ratios,rp⟩
    let pref := historyDebit (n:=n) innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp
    let lastD : Phase1.CovariantTwoTensorField n M := fun x =>
      ((sampleFourierTable).install H₁).family A x - ∑ l ∈ Finset.range (bCount+1), pref l x
    let fullD := fun l : ℕ => if l=bCount+1 then lastD else pref l
    let fullSl := fun l : ℕ => if l=bCount+1 then αt else historySlope sampleSlopes αp l
    let cost := fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2
    αt*(cost.firsts:ℝ) ≤ cost.elliptic/6 →
    ∃ H : ShapeInputs j K Ω (fun _=>charge) cost w (actualFrame a i w),
      ∃ S0 : FourPartEntryMaterial T0 base,
        S0.compact=K ∧ S0.openSet=Ω ∧ S0.initial=(fun _=>charge) ∧
        let S := Endpoint.terminalMaterialWithBackground S0 bg rt
        ∀ y ∈ V, ∃ app : Endpoint.AppliedLastWaveform (Donor:=Fin bCount) (Copy:=Fin 2)
          T0 (bg.install base rt) S hist cost j qFrame (bCount+1) strength A 0 cap (pulseWidth:ℝ)
          path fullD fullSl e center y terminalWidth,
          app.window=w ∧ app.frame=actualFrame a i w ∧ HEq app.shape H ∧
          ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain ∧
          ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain ∧
          let buyCols := exists_funded_low_shape_columns (n:=n) (d:=criticalDim n) (p:=criticalDim n)
            (q:=qFrame) (Reg:=Register n)
            (Lab:=Endpoint.InvoicePrimitives.physicalTerminalLabels (Hdebit ε (fun _=>1) 1 1 1)) (Donor:=Fin bCount) (Copy:=Fin 2) cost
          ∀ (_one : 1≤j),τ*(2*(1+(2:ℝ))*(axes:ℝ))≤1 →
            αt≤buyCols.choose → αt*buyCols.choose_spec.2.choose≤1 →
            ∀ k : Fin qFrame,∀ z∈app.window.observations,
              ‖terminalCarrierColumn app.window app.frame k z‖≤2 ∧
              ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) z‖≤2 := by
  classical
  intro i e cd cb Ω K w₀ V w axis past post rec reads axisPrice cutPrice
  intro zeroTime T0 base Hc bg pref lastD fullD fullSl cost polar
  obtain ⟨H⟩ := funded_measured_shape_in_room
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
    (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
    a center start j order L B₀ low hL hlow column divided axes hist fees
    regular ranged outer layer solve smoothEnd rateO rateP rateT ratio oneP rec reads axisPrice cutPrice
  have sub : Ω ⊆ U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4 ≤ rooms.radius a by
        linarith [rooms.positive a]) hx))).1
  obtain ⟨oldReg,heldReg⟩ := funded_room_old_frame_strength_smooth
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (core:=core) (copies:=copies) (U:=U) (charge:=charge)
    (fund:=fund) (cap:=cap) (τ:=τ)
    a center start j cost regular H (cut_prefix_chart reads.after sub) (fun k => (axisPrice k).1)
  have carrierReg := CriticalEmbedding.Installation.TerminalSampledShape.native_terminal_carrier_frame_smooth
    H oldReg polar
  obtain ⟨S0,hK,hO,hI⟩ := funded_original_room_material
    (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (B:=B) (spray:=spray) (q:=q) (atlas:=atlas)
    (rawSmooth:=rawSmooth) (U:=U) (rooms:=rooms) (charge:=charge)
    a hn hz posCharge
  refine ⟨H,S0,hK,hO,hI,?_⟩
  intro S
  have align {K' Ω' : Set Model} {init' : Ev → ℝ}
      (hk : K'=K) (ho : Ω'=Ω) (hc : init'=(fun _=>charge)) :
      ∃ h : ShapeInputs j K' Ω' init' cost w (actualFrame a i w), HEq h H := by
    subst K'
    subst Ω'
    subst init'
    exact ⟨H,HEq.rfl⟩
  obtain ⟨HS,hSame⟩ := align (K':=S.compact) (Ω':=S.openSet) (init':=S.initial) hK hO hI
  have domain : V ⊆ w₀.domain := fun _ hy => sub (H.valid.material hy)
  have toTarget : MapsTo w.point w.domain e.target :=
    fun y hy => U.patch_target i (sub (H.valid.material hy))
  have before : path (bCount+1)=pre := if_pos le_rfl
  have after : path (bCount+1+1)=Fout := if_neg (by omega)
  have slopeAt : fullSl (bCount+1)=w.μ := if_pos rfl
  have previous : (HS.previousWidth:ℝ)=(pulseWidth:ℝ) := by
    have sameRatio : (terminalWidth:ℝ)/(HS.previousWidth:ℝ) =
        (terminalWidth:ℝ)/(pulseWidth:ℝ) := HS.ratio.symm.trans ratio
    exact (mul_left_cancel₀ terminalWidth.property.ne'
      ((div_eq_div_iff HS.previousWidth.property.ne' pulseWidth.property.ne').mp sameRatio)).symm
  let TT := terminalFourierChartData (sampleFourierTable) (pull i)
  let Qread := fun x : Model => fundedTerminalWeakReader (lastLift ((pull i) x))
  let axesRead := fun (r : Fin (bCount+1)) (x : Model) =>
    fundedTerminalNamedAxis (lastLift ((pull i) x)) r
  have geo : FourPartEntryWindow S j strength hist w A := {
    cosine := TT.cosAccel
    sine := TT.sinAccel
    frame := Qread
    axis := axesRead
    size := fun r => paidStrength r ∘ (pull i)
    receivingPhase := fun r => paidPhase r ∘ (pull i)
    energy := elected_chart_preserves_energy («D»:=«D») (seed:=seed) (spray:=spray)
      (q:=materialRawDecode (n:=n) q) (atlas:=atlas) i zeroTime time
    actual := rfl
    receivingSize := rfl
    receivingFirsts := rfl
    strength := rfl
    amplitude := rfl
    orthonormal := fun x _ => by
      apply orthonormal_iff_ite.mpr
      intro i₁ i₂
      simp only [axesRead, fundedTerminalNamedAxis_inner, Subtype.val_injective.eq_iff]
    perpendicular := fun x _ r v => funded_terminal_weak_named (lastLift ((pull i) x)) v r.val
    «valid» := original_window_lower_order HS.valid (Nat.le_succ j)
    covered := rec.2.1 }
  have posInputs : TerminalPositionInputs w j S.compact S.openSet S.initial :=
    TerminalPositionInputs.of_valid geo.valid
  have lastAt (x : M) (v v' : TangentSpace IM x) :
      lastD x v v' = ((sampleFourierTable).install H₁).family A x v v' -
        ∑ k ∈ Finset.range (bCount+1), pref k x v v' := by
    simp only [lastD,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply]
  have hprice := HistoryCoordinates.innerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code
    seed χ weight weak fields (fun _ _ => 1) ratios rp rt strength
    orderₚ B spray (materialRawDecode (n:=n) q) time hn hz
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (sampleFourierTable).slow :=
    masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have stageRead : TerminalStageReading w (terminalDebit T0 (bg.install base rt) A)
      path fullD fullSl (bCount+1) e := {
    strength := slopeAt
    smoothOld := by rw [before]; exact smoothPre
    smoothNew := by rw [after]; exact smoothEnd
    maximal := atlas.smoothChart i
    inside := toTarget
    old := by
      intro y hy
      rw [before]
      exact (congrFun rec.2.2.2.2.1 y).symm
    newPosition := by
      refine ⟨(terminalWidth:ℝ)⁻¹ • (Fout-pre) ((pull i) center),?_⟩
      rw [after]
      exact rec.2.2.2.2.2.2.1.mono domain
    purchased := by
      intro y hy v v'
      let z₁ := w.point y
      let E₁ := inverseChartTangent e z₁
      have hb := original_elected_terminal_means (hh:=hh) (seed:=seed) (spray:=spray)
        (q:=q) (place:=place) width pulseWidth doors hn hz ((pull i) z₁) (E₁ v) (E₁ v')
      have installed : (sampleFourierTable).install H₁ = H₁ := hprice.2.1
      have transfer :
          (∑ j∈Finset.range (bCount+1), pref j ((pull i) z₁) (E₁ v) (E₁ v')) =
            ∑ j∈Finset.range (bCount+1), sampleHistoryRows j ((pull i) z₁) (E₁ v) (E₁ v') := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [pref]
        rw [critical_history_debit «D» h₇ innerData sampleGraphColumns u height s
          width sampleSlopes pulseWidth αp k]
      have ht := RegisteredChart.terminalPullback (sampleFourierTable) H₁ hprice.1 slow e
        (atlas.smoothChart i) A z₁ (toTarget hy) v v'
      change fullD (bCount+1) ((pull i) z₁) (E₁ v) (E₁ v') = terminalDebit T0 Hc A z₁ v v'
      rw [show fullD (bCount+1)=lastD from if_pos rfl,lastAt,installed,transfer]
      exact (hb.trans ht.symm).trans
        (elected_chart_terminal_debit («D»:=«D») (seed:=seed) (spray:=spray)
          (q:=materialRawDecode (n:=n) q) (σ:=χ) (fields:=fields) (atlas:=atlas)
          i zeroTime time ratios rp rt strength hn hz A z₁ v v') }
  intro y hy
  have sample : terminalObservation w.center w.scale center terminalWidth y ∈ w.observations := by
    change terminalObservation center terminalWidth center terminalWidth y ∈ V
    simpa only [terminalObservation,sub_self,smul_zero,div_self terminalWidth.property.ne',
      one_smul,zero_add] using hy
  have anchored : Endpoint.TerminalWaveformAnchor w path fullSl (bCount+1) e 0 := by
    apply Endpoint.terminalWaveformAnchor_of_applied_position slopeAt y hy
    rw [before,after]
    have moved : Fout (e.symm (w.point y))-pre (e.symm (w.point y)) = (w.scale:ℝ) • w.Z y :=
      rec.2.2.2.2.2.1 y (domain hy)
    rw [← moved]
    abel
  let app : Endpoint.AppliedLastWaveform (Donor:=Fin bCount) (Copy:=Fin 2)
      T0 (bg.install base rt) S hist cost j qFrame (bCount+1) strength A 0 cap (pulseWidth:ℝ)
      path fullD fullSl e center y terminalWidth := {
    window := w
    frame := actualFrame a i w
    geometry := geo
    position := posInputs
    shape := HS
    previousError := le_rfl
    previousWidth := previous
    finalWidth := rfl
    applied := stageRead
    sample := sample
    anchor := anchored }
  refine ⟨app,rfl,rfl,hSame,carrierReg,heldReg,?_⟩
  intro buyCols one limit amp readerPaid
  have observed : w.point '' w.observations⊆Ω := by
    rintro _ ⟨t,ht,rfl⟩
    exact H.valid.material (H.valid.observed ht)
  have ax₁ (k : Fin qFrame) :
      JetBudget 1 pulseWidth Ω (w.point '' w.observations) (post.read (axis k)) axes := by
    have row := axisPrice k
    refine ⟨row.1.of_le (by simp),axes.property,?_⟩
    intro d' hd' x hx
    exact row.2.2 d' (by omega) x (observed hx)
  have cut₁ (k : Fin bCount) :
      JetBudget 1 pulseWidth Ω (w.point '' w.observations) (fraction k ∘ (e.symm : Model→M)) 2 := by
    have cut := cutPrice k _ observed
    refine ⟨cut.1.of_le (by exact_mod_cast (show 1≤J by omega)),cut.2.1,?_⟩
    exact fun d' hd' x hx => cut.2.2 d' (by omega) x hx
  let traj := realize (n:=n) innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp
  have cv := (critical_history_valid «D» h₇ innerData sampleGraphColumns u height s).mpr valid
  have cdor := (critical_history_doors «D» h₇ innerData sampleGraphColumns u height s width sampleSlopes pulseWidth αp).mpr doors
  let carried := realize_carries innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp cv cdor (bCount+1)
  let wave := fun x => pulseK innerData samplePaidColumns (traj bCount) (x,(pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x)
  have oldCols := funded_recipe_old_columns w names innerData fraction wave samplePhysicalGraph (seeds.critical a)
    (traj (bCount+1)) carried post e Ω (cut_prefix_chart reads.after sub) pulseWidth ratio
    H.valid.C_ge Metric.isOpen_ball H.valid.material H.valid.openDomain H.valid.observed axes 2 (by norm_num)
    ax₁ cut₁ limit
  have frameId := realizedRecipeFrame_withColumns names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) fraction strength samplePhysicalGraph
    (seeds.critical a) (samplePaidColumns).weak samplePaidColumns (seeds.critical_columns a) width sampleSlopes pulseWidth αp (pull i) w.point cv cdor
  change actualFrame a i w=_ at frameId
  have old : ∀ k z,z∈w.observations →
      DifferentiableAt ℝ (gainedOldColumn (actualFrame a i w) w.C k) z ∧
      ‖fderiv ℝ (gainedOldColumn (actualFrame a i w) w.C k) z‖≤1 := by
    rw [frameId]
    exact oldCols
  let FF := nativePosition (Fout ∘ (pull i)) center terminalWidth
  let off := (w₀.scale:ℝ)⁻¹ • (Fout-pre) ((pull i) center)
  have eqFF : EqOn FF (fun z => (w.old+w.Z) z-off) w.domain :=
    rec.2.2.2.2.2.2.1.mono domain
  have full := buyCols.choose_spec.2.choose_spec.2 one app.shape amp readerPaid old FF off eqFF
  exact fun k z hz => (full k z hz).2.2

#print axioms funded_applied_last_waveform_at_room

section ActualFullPolarModel

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

local notation "originalCarry" => realize_carries innerData sampleGraphColumns sampleInitialGraph width sampleSlopes pulseWidth αp valid doors (bCount+1)
local notation "originalSplit" => HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width sampleSlopes pulseWidth αp doors
local notation "originalPulse" => fun x : M =>
  pulseK innerData sampleGraphColumns prior (x,(pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x)

/-- One domain coordinate change represents the same stress throughout the chart. -/
private theorem native_room_fixed_stress_coordinates (c : M) :
    ∃ J : Str ≃ₗ[ℝ] StressCoordinateModel n, ∀ (x : M)
      (hx : x∈(extChartAt IM c).source) (σ : Str),
      originalStressFrame b c x hx (J σ) = (originalChartTensorEquiv material hx).symm σ := by
  let hc := mem_extChartAt_source (I:=IM) c
  let e := (originalStressFrame b c c hc).toLinearEquiv.trans (originalChartTensorEquiv material hc)
  let J := e.symm
  refine ⟨J,?_⟩
  intro x hx σ
  let Q := J σ
  let v := modelPrimitiveCoordinates (I:=IM) b c Q
  have get {z : M} (hz : z∈(extChartAt IM c).source) :
      (originalStressCoordinates b hz).symm v = originalStressFrame b c z hz Q := by
    change (originalStressCoordinates b hz).symm (modelPrimitiveCoordinates (I:=IM) b c Q)=_
    rw [modelPrimitiveCoordinates_original b hz,(originalStressCoordinates b hz).symm_apply_apply]
  have eval {z : M} (hz : z∈(extChartAt IM c).source) :
      originalChartTensorEquiv material hz (originalStressFrame b c z hz Q) =
        ∑ i,∑ k,materialStressEntries n v i k • material.symm (symmetricSquareProduct Model (b i) (b k)) := by
    rw [←get hz,originalStressCoordinates_synthesis,originalStressSynthesis_apply]
    simp only [map_sum,map_smul,originalChartTensorEquiv_product]
  apply (originalChartTensorEquiv material hx).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((eval hx).trans (eval hc).symm).trans (e.apply_symm_apply σ)

#print axioms native_room_fixed_stress_coordinates

include b in
private theorem native_room_prescribed_stress_metric
    (c : M) (foot : Model → M) (V : Set Model) (op : IsOpen V)
    (footReg : ContMDiffOn 𝓘(ℝ,Model) IM ∞ foot V)
    (inside : MapsTo foot V (extChartAt IM c).source) :
    ∃ met : Model → Str ≃L[ℝ] StrongDual ℝ Str,
      ContDiffOn ℝ ∞ (fun y => (met y).toContinuousLinearMap) V ∧
      (∀ y∈V,∀ σ : Str,σ≠0 → 0<met y σ σ) ∧
      ∀ y (hy : y∈V) (u v : Str), met y u v =
        stressMetricForm g (foot y)
          ((originalChartTensorEquiv material (inside hy)).symm u)
          ((originalChartTensorEquiv material (inside hy)).symm v) := by
  classical
  letI : (stressBundleCore IM M).IsContMDiff IM ∞ := stressBundleCore_isContMDiff IM M
  let tr := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let inFiber (x : M) (hx : x∈(extChartAt IM c).source) :=
    (originalChartTensorEquiv material hx).symm.toContinuousLinearEquiv
  let atX (x : M) (hx : x∈(extChartAt IM c).source) : Str ≃L[ℝ] StrongDual ℝ Str :=
    ((inFiber x hx).trans (stressMetricFlat g x)).trans
      ((inFiber x hx).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  let met (y : Model) := if hx : foot y∈(extChartAt IM c).source then atX (foot y) hx
    else atX c (mem_extChartAt_source (I:=IM) c)
  have read (y : Model) (hy : y∈V) (u v : Str) :
      met y u v = stressMetricForm g (foot y) (inFiber (foot y) (inside hy) u)
        (inFiber (foot y) (inside hy) v) := by
    rw [show met y = atX (foot y) (inside hy) from dif_pos (inside hy)] <;> rfl
  obtain ⟨Jc,hJc⟩ := native_room_fixed_stress_coordinates (b:=b) material c
  let reference (u : Str) := (NativeStress.coordinateEquiv b).symm (Jc u)
  let sec (u : Str) (x : M) := tr.symmL ℝ x (reference u)
  have sectionAt (x : M) (hx : x∈(extChartAt IM c).source) (u : Str) :
      sec u x = inFiber x hx u := by
    exact (originalStressFrame_apply b c x hx (Jc u)).symm.trans (hJc x hx u)
  have smoothSection (x : M) (hx : x∈(extChartAt IM c).source) (u : Str) :
      ContMDiffAt IM ((IM).prod 𝓘(ℝ,SymmetricSquare Model)) ∞
        (fun p => TotalSpace.mk' (SymmetricSquare Model) p (sec u p)) x := by
    have mem : x∈tr.baseSet := by
      change x∈(chartAt Model c).source
      simpa only [extChartAt_source] using hx
    exact contMDiffAt_inverse_frame_vector (IB:=IM) tr mem (reference u)
  refine ⟨met,?_,?_,read⟩
  · intro y hy
    apply contDiffWithinAt_clm_apply.mpr
    intro u
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply ContDiffAt.contDiffWithinAt
    have reg₀ : ContMDiffAt IM ((IM).prod 𝓘(ℝ)) ∞
        (fun p => TotalSpace.mk' ℝ (E:=Bundle.Trivial M ℝ) p
          (stressMetricCLM g p (sec u p) (sec v p))) (foot y) :=
      ((contMDiff_stressMetricCLM g).contMDiffAt (x:=foot y)).clm_bundle_apply₂
        (smoothSection _ (inside hy) u) (smoothSection _ (inside hy) v)
    have reg₁ : ContMDiffAt IM 𝓘(ℝ) ∞
        (fun x => stressMetricForm g x (sec u x) (sec v x)) (foot y) :=
      (contMDiffAt_totalSpace.mp reg₀).2
    apply ((reg₁.comp y ((footReg y hy).contMDiffAt (op.mem_nhds hy))).contDiffAt).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hy] with y' hy'
    change met y' u v = stressMetricForm g (foot y') (sec u (foot y')) (sec v (foot y'))
    rw [read y' hy',sectionAt _ (inside hy') u,sectionAt _ (inside hy') v]
  · intro y hy u hu
    rw [read y hy]
    exact stressMetricForm_pos g _ _ ((inFiber _ (inside hy)).map_ne_zero_iff.mpr hu)

#print axioms native_room_prescribed_stress_metric

include b in
private theorem native_updated_room_core_metric
    (T : CriticalEmbedding.SignedPencils.P03.NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : T.ids) (ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (V : Set Model)
    (openV : IsOpen V) (he : ep ∈ maximalAtlas IM ∞ M) (inTarget : V ⊆ ep.target)
    (src : MapsTo (ep.symm : Model → M) V (extChartAt IM (T.center i:M)).source) :
    ∃ met : Model → Str ≃L[ℝ] StrongDual ℝ Str,
      ContDiffOn ℝ ∞ (fun y => (met y).toContinuousLinearMap) V ∧
      (∀ y∈V,∀ σ : Str,σ≠0 → 0<met y σ σ) ∧
      ∀ {k : ℕ} {F₀ F₁ : M → CriticalEmbedding.E (criticalDim n)} {amp : ℝ},
      ∀ (old : NormalMeanChart (n:=n) Str k F₀ ep amp) (upd : NormalMeanChart (n:=n) Str k F₁ ep amp),
        old.stress=material → upd.stress=old.stress → old.metric=met → upd.metric=old.metric →
      ∀ (y : Model) (_ : y∈V) (j : T.ids) (key : HeldChartMark Model (n/20))
        (hk : key∈T.K j) (_ : (T.center j:M)=(T.center i:M)) (_ : (T.decode j key).1=ep.symm y)
        (u v : Str), upd.metric y u v = stressMetricForm g (T.decode j key).1
          ((originalChartTensorEquiv upd.stress (T.K_point j key hk).1).symm u)
          ((originalChartTensorEquiv upd.stress (T.K_point j key hk).1).symm v) := by
  obtain ⟨met,mreg,mpos,atMet⟩ := native_room_prescribed_stress_metric (b:=b) (g:=g)
    material (T.center i:M) (ep.symm : Model → M) V openV
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inTarget) src
  refine ⟨met,mreg,mpos,?_⟩
  intro k F₀ F₁ amp old upd oldStress updStress oldMet updMet y hy j key hk centerEq pointEq u v
  rw [updStress,oldStress]
  have transport {c₀ c₁ x₀ x₁ : M} (ce : c₀=c₁) (xe : x₀=x₁)
      (h₀ : x₀∈(extChartAt IM c₀).source) (h₁ : x₁∈(extChartAt IM c₁).source) :
      stressMetricForm g x₀ ((originalChartTensorEquiv material h₀).symm u)
        ((originalChartTensorEquiv material h₀).symm v) =
      stressMetricForm g x₁ ((originalChartTensorEquiv material h₁).symm u)
        ((originalChartTensorEquiv material h₁).symm v) := by
    cases ce
    cases xe
    rfl
  calc
    upd.metric y u v = met y u v := by rw [updMet,oldMet]
    _ = stressMetricForm g (ep.symm y) ((originalChartTensorEquiv material (src hy)).symm u)
        ((originalChartTensorEquiv material (src hy)).symm v) := atMet y hy u v
    _ = _ := transport centerEq.symm pointEq.symm (src hy) (T.K_point j key hk).1

#print axioms native_updated_room_core_metric

include b in
/-- The chart stresses carry the original prescribed metric energy. -/
private theorem native_original_chart_energy_on
    {X : Type*} [TopologicalSpace X] (c : M) (foot : X → M)
    (cf : Continuous foot) (source : ∀ x,foot x∈(extChartAt IM c).source) :
    let E := fun z : X×Str =>
      let Q := (originalChartTensorEquiv material (source z.1)).symm z.2
      stressMetricForm g (foot z.1) Q Q
    Continuous E ∧ (∀ x (v : Str),v≠0 → 0<E (x,v)) ∧
      ∀ x (v : Str) (r : ℝ), E (x,r • v)=r*r*E (x,v) := by
  intro E
  obtain ⟨J,read⟩ := native_room_fixed_stress_coordinates (b:=b) material c
  let T := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  have base (x : X) : foot x∈T.baseSet := by
    change foot x∈(chartAt Model c).source
    simpa only [extChartAt_source] using source x
  let s := fun z : X×Str => TotalSpace.mk' (SymmetricSquare Model) (foot z.1)
    ((originalChartTensorEquiv material (source z.1)).symm z.2)
  let e := NativeStress.coordinateEquiv b
  let f := fun z : X×Str => (foot z.1,e.symm (J z.2))
  have reps (z : X×Str) : T (s z)=f z := by
    have src : s z∈T.source := T.mem_source.mpr (base z.1)
    apply Prod.ext (T.coe_fst src)
    let tr := T.continuousLinearEquivAt ℝ (foot z.1) (base z.1)
    change tr ((originalChartTensorEquiv material (source z.1)).symm z.2)=e.symm (J z.2)
    rw [←read (foot z.1) (source z.1) z.2]
    change tr (tr.symm (e.symm (J z.2)))=e.symm (J z.2)
    exact tr.apply_symm_apply _
  have back : T.toOpenPartialHomeomorph.symm ∘ f=s := by
    funext z
    change T.toOpenPartialHomeomorph.symm (f z)=s z
    rw [←reps]
    exact T.left_inv (T.mem_source.mpr (base z.1))
  have cont : Continuous s := by
    rw [←back]
    have cf' : Continuous f :=
      (cf.comp continuous_fst).prodMk
        (e.symm.continuous.comp (J.toContinuousLinearEquiv.continuous.comp continuous_snd))
    apply continuous_iff_continuousAt.mpr
    intro z
    have member : f z∈T.target := T.mem_target.mpr (base z.1)
    exact (T.toOpenPartialHomeomorph.symm.continuousOn.continuousAt
      (T.toOpenPartialHomeomorph.open_target.mem_nhds member)).comp cf'.continuousAt
  refine ⟨(originalStressEnergy_continuous g).comp cont,?_,?_⟩
  · intro x v hv
    apply stressMetricForm_pos
    exact fun h => hv ((originalChartTensorEquiv material (source x)).symm.injective (h.trans (map_zero _).symm))
  · intro x v r
    dsimp only [E]
    rw [map_smul]
    change stressMetricCLM g (foot x) (r • _) (r • _)=r*r*stressMetricCLM g (foot x) _ _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

#print axioms native_original_chart_energy_on

private theorem native_chart_base_on_ball (c : M) (a : Model)
    (ha : a∈(extChartAt IM c).target) :
    ∃ l>0,∃ base : Model→M, ContMDiff IM IM ∞ base ∧
      EqOn base (extChartAt IM c).symm (Metric.ball a l) := by
  obtain ⟨r,hr,inside⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I:=IM) c) a ha
  let b : ContDiffBump a := ⟨r/3,2*r/3,by linarith only [hr],by linarith only [hr]⟩
  let Φ := fun t : Model => a+b t • (t-a)
  have reg : ContDiff ℝ ∞ Φ := contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have image (t : Model) : Φ t ∈ (extChartAt IM c).target := by
    apply inside
    have off : Φ t-a=b t • (t-a) := by change a+b t • (t-a)-a=_; abel
    change _root_.dist (Φ t) a<r
    rw [dist_eq_norm,off,norm_smul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg' t)]
    by_cases hnear : ‖t-a‖<r
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hnear
    · have out : b.rOut≤_root_.dist t a := by
        rw [dist_eq_norm]; change 2*r/3≤‖t-a‖; linarith only [le_of_not_gt hnear,hr]
      rw [b.zero_of_le_dist out,zero_mul]
      exact hr
  refine ⟨b.rIn,b.rIn_pos,(extChartAt IM c).symm ∘ Φ,
    (contMDiffOn_extChartAt_symm c).comp_contMDiff reg.contMDiff image,?_⟩
  intro t ht
  have one : b t=1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  change (extChartAt IM c).symm (a+b t • (t-a))=(extChartAt IM c).symm t
  rw [one,one_smul]
  exact congrArg (extChartAt IM c).symm (by abel)

private theorem native_compact_chart_pieces
    {X : Type*} [TopologicalSpace X] (K : Set X) (hk : IsCompact K)
    (a : X→Model) (ca : Continuous a)
    (c : M) (target : ∀ x∈K,a x∈(extChartAt IM c).target) :
    ∃ I : Finset (↥K), ∃ C : (l : ↥I) → Set X, ∃ base : (l : ↥I) → Model→M,
      (∀ l,IsCompact (C l) ∧ C l ⊆ K ∧ ContMDiff IM IM ∞ (base l) ∧
        ∀ x∈C l, base l =ᶠ[𝓝 (a x)] (extChartAt IM c).symm) ∧
      ∀ x∈K,∃ l,x∈C l := by
  classical
  letI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp hk
  choose r hr b hb agree using fun k : K => native_chart_base_on_ball c (a k.val) (target k.val k.property)
  let U := fun k : K => (fun s : K => a s.val) ⁻¹' Metric.ball (a k.val) (r k/2)
  have op (k : K) : IsOpen (U k) := Metric.isOpen_ball.preimage (ca.comp continuous_subtype_val)
  have mid (k : K) : k∈U k := Metric.mem_ball_self (half_pos (hr k))
  obtain ⟨I,cv⟩ := isCompact_univ.elim_finite_subcover U op
    (show (univ:Set K)⊆⋃ k,U k from fun k _ => mem_iUnion.mpr ⟨k,mid k⟩)
  let C := fun l : ↥I => K ∩ a ⁻¹' Metric.closedBall (a l.val.val) (r l.val/2)
  refine ⟨I,C,fun l => b l.val,?_,?_⟩
  · intro l
    refine ⟨hk.inter_right (Metric.isClosed_closedBall.preimage ca),inter_subset_left,hb _,?_⟩
    intro x hx
    have inside : a x∈Metric.ball (a l.val.val) (r l.val) :=
      Metric.closedBall_subset_ball (half_lt_self (hr l.val)) hx.2
    exact (agree l.val).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds inside)
  · intro x hx
    obtain ⟨k,h⟩ := mem_iUnion.mp (cv (Set.mem_univ (⟨x,hx⟩:K)))
    obtain ⟨hkI,hxU⟩ := mem_iUnion.mp h
    exact ⟨⟨k,hkI⟩,hx,Metric.ball_subset_closedBall hxU⟩

#print axioms native_chart_base_on_ball
#print axioms native_compact_chart_pieces

private abbrev NativeSignedUnitCellBook
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S) (e : Module.Basis (Fin n) ℝ Model)
    (K : P→Set X) (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d)) : Prop :=
  let B := fun i => {z : X×S | ∃ hx : z.1∈K i,E i (⟨z.1,hx⟩,z.2)=1 ∧ C i z.1 z.2=0}
  ∃ (ell : ∀ i,↥(B i)→StrongDual ℝ (StrongDual ℝ Model))
    (s : ∀ i (z : B i),NativeCubicCenter 96 j gm e (C i z.val.1) (D₁ i z.val.1)
      (ell i z).ker (ell i z).ker (Fin 96))
    (labels : ∀ i,Finset (↥(B i)))
    (cell : ∀ i (l : ↥(labels i)),NativeMarkedCell 96 (X×S) (ell i l.val).ker Model S N (Fin n)),
    ∃ ρ>0,∃ δ>0,(∀ i (z:B i),((s i z).stress:S)=z.val.2 ∧ (s i z).sign=sign i) ∧
    (∀ i (l:↥(labels i)), IsOpen (cell i l).guard ∧ (cell i l).smoothOnGuard ∧
      ρ≤(cell i l).scale ∧ 0<(cell i l).constant) ∧
    (∃ (U : ∀ i,↥(labels i) → Set (↥(B i))) (r : P → ℝ),
      (∀ i,0<r i ∧ ρ≤r i) ∧
      (∀ i (z:↥(B i)),∃ l,z∈U i l) ∧
      (∀ i (l:↥(labels i)),IsOpen (U i l) ∧ l.val∈U i l ∧ r i≤(cell i l).scale ∧
        ∀ z∈U i l,∀ p : X×S,_root_.dist p z.val≤r i →
        ∀ F : S→L[ℝ] N,‖F-C i z.val.1‖≤r i →
        ∀ jet : Model→L[ℝ] S→L[ℝ] N,‖jet-D₁ i z.val.1‖≤r i →
        ∀ test : S,‖test-z.val.2‖≤r i → ∀ sg:ℝ,|sg-sign i|≤r i →
          let c := cell i l
          let anchor := s i l.val
          c.works j gm e anchor (μ i l.val.val c.d) (L i l.val.val c.d) (p,(F,jet)) ∧
          ∀ a:ℝ,0≤a → a≤r i → ∀ t∈L i l.val.val c.d,
            r i<c.sampledStress j anchor.chart (p,(F,jet)) test sg a t) ∧
      ∀ i x (hx:x∈K i) (F:S→L[ℝ] N) (jet:Model→L[ℝ] S→L[ℝ] N) (v:S),
        v∈F.ker → E i (⟨x,hx⟩,v)=1 → ‖F-C i x‖<min ρ δ → ‖jet-D₁ i x‖<ρ →
        ∃ (z:↥(B i)) (l:↥(labels i)),z∈U i l ∧ z.val.1=x ∧
          _root_.dist (x,v) z.val<r i ∧ ‖v-z.val.2‖<r i ∧
          ‖F-C i z.val.1‖<r i ∧ ‖jet-D₁ i z.val.1‖<r i ∧
          let c := cell i l
          let anchor := s i l.val
          c.works j gm e anchor (μ i l.val.val c.d) (L i l.val.val c.d) ((x,v),(F,jet)) ∧
          ∀ a : ℝ,0≤a → a≤r i → ∀ t∈L i l.val.val c.d,
            r i<c.sampledStress j anchor.chart ((x,v),(F,jet)) v (sign i) a t) ∧
    ∀ i x (hx : x∈K i) (F : S→L[ℝ] N) (jet : Model→L[ℝ] S→L[ℝ] N) (v : S), v∈F.ker → E i (⟨x,hx⟩,v)=1 →
      ‖F-C i x‖≤min ρ δ → ‖jet-D₁ i x‖≤ρ →
      ∃ l : ↥(labels i),
        let c := cell i l
        let center := s i l.val
        c.works j gm e center (μ i l.val.val c.d) (L i l.val.val c.d) ((x,v),(F,jet)) ∧
        ∀ a:ℝ,0≤a → a≤ρ → ∀ t∈L i l.val.val c.d,
          ρ<c.sampledStress j center.chart ((x,v),(F,jet)) v (sign i) a t

include g in
private theorem native_funded_signed_current_cells
    {P X S N : Type*} [Fintype P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ v:S,v≠0 → 0<gm v v) (e : Module.Basis (Fin n) ℝ Model)
    (dim : Module.finrank ℝ S=Module.finrank ℝ N+Module.finrank ℝ Model)
    (K : P→Set X) (compact : ∀ i,IsCompact (K i))
    (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (hc : ∀ i,ContinuousOn (C i) (K i)) (hd : ∀ i,ContinuousOn (D₁ i) (K i))
    (sur : ∀ i x,x∈K i → Surjective (C i x))
    (E : ∀ i,(↥(K i))×S→ℝ) (ce : ∀ i,Continuous (E i))
    (positive : ∀ i x (v:S),v≠0 → 0<E i (x,v))
    (quad : ∀ i x (v:S) (r:ℝ),E i (x,r • v)=r*r*E i (x,v))
    (sign : P→ℝ)
    (elect : ∀ i x (hx : x∈K i) (v : (C i x).ker),E i (⟨x,hx⟩,(v:S))=1 →
      InstalledCubicSuccess j gm e (C i x) (D₁ i x) v (sign i))
    (base : P→X×S→M) (reg : ∀ i,ContMDiff 𝓘(ℝ,X×S) IM ∞ (base i))
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i z d,(μ i z d).IsAddHaarMeasure)
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ i z d,IsCompact (L i z d)) :
    NativeSignedUnitCellBook j gm e K C D₁ E sign μ L := by
  classical
  unfold NativeSignedUnitCellBook
  intro B
  let τ (i : P) (z : X×S) : (C i z.1).ker := if h:C i z.1 z.2=0 then ⟨z.2,h⟩ else 0
  have val (i : P) (z : X×S) (hz : z∈B i) : (τ i z:S)=z.2 := by
    obtain ⟨_,_,h⟩ := hz
    simp only [τ,dif_pos h]
  have prep (i : P) := CriticalEmbedding.Installation.TerminalSampledShape.native_compact_unit_kernel_graph gm pg (K i) (compact i)
    (C i) (hc i) (sur i) (E i) (ce i) (positive i) (quad i)
  have buy (i : P) : SmoothNativeSignedSamplingCover j gm e (B i)
      (fun z => C i z.1) (fun z => D₁ i z.1) (τ i) (fun _ => sign i)
      (fun z d => μ i z.val d) (fun z d => L i z.val d) := by
    have into : MapsTo Prod.fst (B i) (K i) := fun _ h => h.choose
    refine compact_smooth_native_sampled_stress_cover j gm pg e dim _ (prep i).1 _ _
      ((hc i).comp continuous_fst.continuousOn into) ((hd i).comp continuous_fst.continuousOn into)
      (τ i) (fun _ => sign i) (continuous_snd.continuousOn.congr (val i)) continuousOn_const
      ?_ g (base i) (reg i) _ (fun z => haar i z.val) _ (fun z => hL i z.val)
    intro z hz
    have vz := val i z hz
    obtain ⟨hk,unit,_⟩ := hz
    exact elect i z.1 hk (τ i z) (by simpa only [vz] using unit)
  choose ell s hmark labels cell U r hr cover cells using buy
  choose d hδ back using fun i => (prep i).2 (r i) (hr i)
  obtain ⟨ρ,hρ,ρle⟩ := positive_floor_on_finset r hr Finset.univ
  obtain ⟨δ,hd₀,δle⟩ := positive_floor_on_finset d hδ Finset.univ
  have rr (i:P) : ρ≤r i := ρle i (Finset.mem_univ i)
  have dd (i:P) : δ≤d i := δle i (Finset.mem_univ i)
  refine ⟨ell,s,labels,cell,ρ,hρ,δ,hd₀,?_,?_,?_,?_⟩
  · intro i z
    exact ⟨(congrArg Subtype.val (hmark i z).1).trans (val i z.val z.property),(hmark i z).2⟩
  · intro i l
    obtain ⟨_,_,sc,ct,op,sm,_⟩ := cells i l
    exact ⟨op,sm,(rr i).trans sc,ct⟩
  · have useOn (i : P) (l : ↥(labels i)) (z : ↥(B i)) (owner : z∈U i l)
        (p : X×S) (rawAt : _root_.dist p z.val≤r i)
        (F : S→L[ℝ] N) (fAt : ‖F-C i z.val.1‖≤r i)
        (jet : Model→L[ℝ] S→L[ℝ] N) (jAt : ‖jet-D₁ i z.val.1‖≤r i)
        (test : S) (testAt : ‖test-z.val.2‖≤r i) (sg : ℝ) (sgAt : |sg-sign i|≤r i) :=
      (cells i l).2.2.2.2.2.2 z owner p rawAt F fAt jet jAt test
        (by simpa only [val i z.val z.property] using testAt) sg sgAt
    refine ⟨U,r,fun i => ⟨hr i,rr i⟩,cover,?_,?_⟩
    · intro i l
      obtain ⟨op,owner,sc,_,_,_,_⟩ := cells i l
      exact ⟨op,owner,sc,useOn i l⟩
    · intro i x hx F jet v hv unit cf df
      obtain ⟨z,zx,sv,hnear⟩ := back i x hx F
        (cf.le.trans ((min_le_right _ _).trans (dd i))) v hv unit
      obtain ⟨l,owner⟩ := cover i z
      have nearF : ‖F-C i z.val.1‖<r i := by
        rw [zx]; exact cf.trans_le ((min_le_left _ _).trans (rr i))
      have nearJ : ‖jet-D₁ i z.val.1‖<r i := by
        rw [zx]; exact df.trans_le (rr i)
      have selfSign : |sign i-sign i|≤r i := by
        simpa only [sub_self,abs_zero] using (hr i).le
      exact ⟨z,l,owner,zx,hnear,sv,nearF,nearJ,
        useOn i l z owner (x,v) hnear.le F nearF.le jet nearJ.le v sv.le (sign i) selfSign⟩
  · intro i x hx F jet v hv unit fnear dnear
    obtain ⟨z,zx,vs,raw⟩ := back i x hx F
      (fnear.trans ((min_le_right _ _).trans (dd i))) v hv unit
    obtain ⟨l,owners⟩ := cover i z
    obtain ⟨_,_,_,_,_,_,use⟩ := cells i l
    have cf : ‖F-C i z.val.1‖≤r i := by rw [zx]; exact fnear.trans ((min_le_left _ _).trans (rr i))
    have df : ‖jet-D₁ i z.val.1‖≤r i := by rw [zx]; exact dnear.trans (rr i)
    have sv : ‖v-(τ i z.val:S)‖≤r i := by rw [val i z.val z.property]; exact vs.le
    obtain ⟨paid,margin⟩ := use z owners (x,v) raw.le F cf jet df v sv (sign i)
      (by simpa only [sub_self,abs_zero] using (hr i).le)
    exact ⟨l,paid,fun a ha hcap t ht => (rr i).trans_lt (margin a ha (hcap.trans (rr i)) t ht)⟩

#print axioms native_funded_signed_current_cells

private abbrev native_signed_physical_cell_receipt
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model)
    (K : P→Set X) (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook j gm e K C D₁ E sign μ L)
    (i : P) (O : Set Model) (x : Model) (liftY : Model→X) (key : X)
    (test actual : Model→S→L[ℝ] N) (met : Model→S ≃L[ℝ] StrongDual ℝ S)
    (σ : S) : Prop :=
    let shell := fun k => {z : X×S | ∃ hz : z.1∈K k,E k (⟨z.1,hz⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ρ := prices.choose
    let rest := prices.choose_spec.2
    let δ := rest.choose
    let facts := rest.choose_spec.2
    let tubes := facts.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let rawY := fun y : Model => ((liftY y,σ),(test y,fderiv ℝ test y))
    ∃ (z : ↥(shell i)) (l : ↥(labels i)),z∈U i l ∧ z.val.1=key ∧
      _root_.dist (key,σ) z.val<r i ∧ ‖σ-z.val.2‖<r i ∧
      ‖test x-C i z.val.1‖<r i ∧ ‖fderiv ℝ test x-D₁ i z.val.1‖<r i ∧
      let c := cell i l
      let center := centers i l.val
      let μc := μ i l.val.val c.d
      let support := L i l.val.val c.d
      let inc := fun t : Model×NativeMarkSource 96 c.d => (rawY t.1,t.2)
      let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
      let ξ := fun t => center.chart (1,c.angle (inc t))
      let right := fun t => c.right (inc t)
      let left := fun t => c.left (inc t)
      let hess := fun t => c.hessian (inc t)
      c.works j gm e center μc support (rawY x) ∧
      (∀ a:ℝ,0≤a → a≤r i → ∀ t∈support,r i<c.sampledStress j center.chart (rawY x) σ (sign i) a t) ∧
      IsOpen guard ∧ (x,c.sectionPoint (rawY x))∈guard ∧
      (∀ t∈guard,nativePhysicalPair j (met t.1) e (actual t.1) (fderiv ℝ actual t.1)
            (ξ t) (right t) (left t) =
          nativePhysicalPair j (met t.1) e (test t.1) (fderiv ℝ test t.1) (ξ t) (right t) (left t) ∧
        NativePhysicalSampleAt j (met t.1) e (actual t.1) (fderiv ℝ actual t.1)
          (ξ t) (right t) (left t) (hess t)) ∧
      NativeFiberSampling μc (fun t => nativePhysicalRatio j (met t.1) e (actual t.1)
        (fderiv ℝ actual t.1) (ξ t) (right t) (left t) (hess t))
        x (c.sectionPoint (rawY x)) guard support c.scale c.constant c.cutoff ∧
      ∃ W : Set Model, IsOpen W ∧ x∈W ∧ W⊆O ∧
        (∀ y∈W,c.works j gm e center μc support (rawY y)) ∧
        ContDiffOn ℝ ∞ (fun y => c.sectionPoint (rawY y)) W ∧
        (∀ y∈W,∀ a:ℝ,0<a → a≤r i →
          MapsTo (fun t => (y,c.sectionPoint (rawY y)+a • t)) support guard) ∧
        ∀ y∈W,∀ v:S,‖v-z.val.2‖<r i → ∀ a:ℝ,0≤a → a≤r i → ∀ t∈support,
          r i<c.sampledStress j center.chart (rawY y) v (sign i) a t

/-- Keep the purchased owner, angular law and body on one spatial neighborhood. -/
private theorem native_signed_owner_window
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model) (K : P→Set X)
    (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook j gm e K C D₁ E sign μ L)
    (i : P) (O : Set Model) (op : IsOpen O) (x : Model) (hx : x∈O)
    (liftY : Model→X) (test : Model→S→L[ℝ] N) (σ : S)
    (reg : ContDiffOn ℝ ∞ (fun y : Model => (liftY y,(test y,fderiv ℝ test y))) O) :
    let shell := fun k => {z : X×S | ∃ hz : z.1∈K k,E k (⟨z.1,hz⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let facts := prices.choose_spec.2.choose_spec.2
    let tubes := facts.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let rawY := fun y : Model => ((liftY y,σ),(test y,fderiv ℝ test y))
    ∀ (z : ↥(shell i)) (l : ↥(labels i)),z∈U i l →
      _root_.dist (liftY x,σ) z.val<r i → ‖σ-z.val.2‖<r i →
      ‖test x-C i z.val.1‖<r i → ‖fderiv ℝ test x-D₁ i z.val.1‖<r i →
      let c := cell i l
      let center := centers i l.val
      let law := μ i l.val.val c.d
      let body := L i l.val.val c.d
      let inc := fun t : Model×NativeMarkSource 96 c.d => (rawY t.1,t.2)
      let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
      ∃ W : Set Model,IsOpen W ∧ x∈W ∧ W⊆O ∧
        (∀ y∈W,c.works j gm e center law body (rawY y)) ∧
        ContDiffOn ℝ ∞ (fun y => c.sectionPoint (rawY y)) W ∧
        (∀ y∈W,∀ a:ℝ,0<a → a≤r i →
          MapsTo (fun t => (y,c.sectionPoint (rawY y)+a • t)) body guard) ∧
        ∀ y∈W,∀ v:S,‖v-z.val.2‖<r i → ∀ a:ℝ,0≤a → a≤r i → ∀ t∈body,
          r i<c.sampledStress j center.chart (rawY y) v (sign i) a t := by
  classical
  intro shell centers labels cell prices facts tubes U r rawY z l owner pClose vClose fClose dClose
    c center law body inc guard
  let box : Set ((X×S)×((S→L[ℝ] N)×(Model→L[ℝ] S→L[ℝ] N))) :=
    {w | _root_.dist w.1 z.val<r i ∧ ‖w.2.1-C i z.val.1‖<r i ∧ ‖w.2.2-D₁ i z.val.1‖<r i}
  have boxOp : IsOpen box := by
    exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const).inter
        (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).norm continuous_const))
  have regRaw : ContDiffOn ℝ ∞ rawY O :=
    (reg.fst.prodMk contDiffOn_const).prodMk reg.snd
  let W := O ∩ rawY ⁻¹' box
  have sub : W⊆O := fun _ h => h.1
  have openW : IsOpen W := regRaw.continuousOn.isOpen_inter_preimage op boxOp
  have inW : x∈W := ⟨hx,pClose,fClose,dClose⟩
  have useAt := (tubes.choose_spec.choose_spec.2.2.1 i l).2.2.2
  have radius := (tubes.choose_spec.choose_spec.1 i).1
  have ownerAt (y : Model) (hy : y∈W) (v:S) (close : ‖v-z.val.2‖<r i) :=
    useAt z owner (rawY y).1 hy.2.1.le (test y) hy.2.2.1.le (fderiv ℝ test y)
      hy.2.2.2.le v close.le (sign i) (by simpa only [sub_self,abs_zero] using radius.le)
  have work (y : Model) (hy : y∈W) : c.works j gm e center law body (rawY y) :=
    (ownerAt y hy σ vClose).1
  refine ⟨W,openW,inW,sub,work,?_,?_,?_⟩
  · intro y hy
    exact ((work y hy).2.1.comp y (regRaw.contDiffAt (op.mem_nhds (sub hy)))).contDiffWithinAt
  · intro y hy a ha har t ht
    have scale := (tubes.choose_spec.choose_spec.2.2.1 i l).2.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work y hy
    exact ⟨sub hy,(fiber a ha (har.trans scale)).1 ht⟩
  · intro y hy v close
    exact (ownerAt y hy v close).2

#print axioms native_signed_owner_window

/-- Spend the same early cell on the actual current jet and retain its full fiber law. -/
private theorem native_signed_unit_cell_physical_sampling
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S,v≠0 → 0<gm v v) (e : Module.Basis (Fin n) ℝ Model)
    (K : P→Set X) (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook j gm e K C D₁ E sign μ L)
    (i : P) (O : Set Model) (op : IsOpen O) (x : Model) (hx : x∈O)
    (liftY : Model→X) (key : X) (hk : key∈K i) (atKey : liftY x=key)
    (test actual : Model→S→L[ℝ] N) (named : Model→N ≃ₗᵢ[ℝ] N)
    (reg : ContDiffOn ℝ ∞ (fun y : Model => (liftY y,(test y,fderiv ℝ test y))) O)
    (met : Model→S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ y∈O,∀ v:S,v≠0 → 0<met y v v)
    (whole : ∀ y∈O,Surjective (test y) ∧
      (∀ v:S,actual y v=(named y).symm (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ actual y h v=(named y).symm (fderiv ℝ test y h v))
    (σ : S) (kernel : σ∈(test x).ker) (unit : E i (⟨key,hk⟩,σ)=1) :
    let shell := fun k => {z : X×S | ∃ hz : z.1∈K k,E k (⟨z.1,hz⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ρ := prices.choose
    let rest := prices.choose_spec.2
    let δ := rest.choose
    let facts := rest.choose_spec.2
    let tubes := facts.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let rawY := fun y : Model => ((liftY y,σ),(test y,fderiv ℝ test y))
    ‖test x-C i key‖<min ρ δ → ‖fderiv ℝ test x-D₁ i key‖<ρ →
    native_signed_physical_cell_receipt j gm e K C D₁ E sign μ L bought
      i O x liftY key test actual met σ := by
  classical
  intro shell centers labels cell prices ρ rest δ facts tubes U r rawY smallF smallJ
  have spend := tubes.choose_spec.choose_spec.2.2.2
  obtain ⟨z,l,owner,zx,nearRaw,nearStress,nearF,nearJ,works,margin⟩ :=
    spend i key hk (test x) (fderiv ℝ test x) σ kernel unit smallF smallJ
  refine ⟨z,l,owner,zx,nearRaw,nearStress,nearF,nearJ,?_⟩
  intro c center μc support inc guard ξ right left hess
  have atRaw : rawY x=((key,σ),(test x,fderiv ℝ test x)) := by
    change ((liftY x,σ),(test x,fderiv ℝ test x))=_
    rw [atKey]
  have paidNow : c.works j gm e center μc support (rawY x) := by
    rw [atRaw]
    exact works
  have regRaw : ContDiffOn ℝ ∞ rawY O :=
    (reg.fst.prodMk contDiffOn_const).prodMk reg.snd
  have ownerWindow := native_signed_owner_window j gm e K C D₁ E sign μ L bought
    i O op x hx liftY test σ reg z l owner
    (show _root_.dist (liftY x,σ) z.val<r i by
      simpa only [atKey] using nearRaw) nearStress nearF nearJ
  obtain ⟨openGuard,hit,samples,fee⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_purchased_cell_on_physical_jet
      j gm pos₀ e center c (facts.2.1 i l).1 μc support O op x hx rawY regRaw.continuousOn
      met pos (fun y hy => (whole y hy).1) paidNow actual (fderiv ℝ actual)
      (fun y hy => ⟨(named y).symm.toContinuousLinearEquiv,(whole y hy).2.1,(whole y hy).2.2⟩)
  refine ⟨paidNow,?_,openGuard,hit,samples,fee,ownerWindow⟩
  intro a ha hr t ht
  rw [atRaw]
  exact margin a ha hr t ht

#print axioms native_signed_unit_cell_physical_sampling


private theorem native_paid_jet_cell_bounds
    {X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N]
    (ρ δ K Q : ℝ) (hρ : 0<ρ) (hδ : 0<δ) (hK : 0≤K) (hQ : 0≤Q) :
    let ζ := min ρ δ
    let η := ζ/16
    let limitE := ζ/(8*(K+1))
    let limitTau := limitE/(Q+1)
    0<η ∧ 0<limitE ∧ 0<limitTau ∧
    ∀ (e τ : ℝ), 0≤τ → e≤limitE → τ≤limitTau →
    ∀ (Test : X→S→L[ℝ] N) (y:X) (C:S→L[ℝ] N) («D»:X→L[ℝ] S→L[ℝ] N),
      _root_.dist (Test y,fderiv ℝ Test y) (C,«D»)<4*η+K*(e+τ*Q) →
      ‖Test y-C‖<min ρ δ ∧ ‖fderiv ℝ Test y-«D»‖<ρ := by
  intro ζ η limitE limitTau
  have hz : 0<ζ := lt_min hρ hδ
  have dk : 0<8*(K+1) := by positivity
  have dq : 0<Q+1 := by linarith
  have hePos : 0<limitE := div_pos hz dk
  refine ⟨div_pos hz (by norm_num),hePos,div_pos hePos dq,?_⟩
  intro e τ ht he hτ Test y C «D» err
  have tbound : τ*Q ≤ limitE :=
    (mul_le_mul_of_nonneg_left (show Q≤Q+1 by linarith) ht).trans ((le_div_iff₀ dq).mp hτ)
  have all : e+τ*Q≤2*limitE := by linarith only [he,tbound]
  have mulEq : limitE*(8*(K+1))=ζ := div_mul_cancel₀ _ dk.ne'
  have small : 4*η+K*(e+τ*Q)≤ζ := by
    change 4*(ζ/16)+K*(e+τ*Q)≤ζ
    nlinarith only [mulEq,hePos.le,hz.le,mul_le_mul_of_nonneg_left all hK]
  have both := err.trans_le small
  rw [Prod.dist_eq] at both
  exact ⟨by simpa only [dist_eq_norm] using (le_max_left _ _).trans_lt both,
    by simpa only [dist_eq_norm] using ((le_max_right _ _).trans_lt both).trans_le (min_le_left ρ δ)⟩

#print axioms native_paid_jet_cell_bounds

private theorem native_actual_unit_kernel_nonempty
    {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (A : S →L[ℝ] N) (onto : Function.Surjective A) {n : ℕ}
    (dim : Module.finrank ℝ S = Module.finrank ℝ N + n) (hn : 0<n)
    (E : S→ℝ) (pos : ∀ v:S,v≠0 → 0<E v)
    (scale : ∀ v:S, ∀ s:ℝ, E (s • v)=s*s*E v) :
    ∃ v:S,v∈A.ker ∧ E v=1 := by
  let L := A.toLinearMap
  have rank := L.finrank_range_add_finrank_ker
  have top : L.range=⊤ := LinearMap.range_eq_top.mpr onto
  have dimR : Module.finrank ℝ L.range=Module.finrank ℝ N := by simp [top]
  rw [dimR,dim] at rank
  have hk : 0<Module.finrank ℝ L.ker := by omega
  obtain ⟨u,hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℝ) (M:=L.ker)).mp hk
  have uv : (u:S)≠0 := fun h => hu (Subtype.ext h)
  have hE := pos (u:S) uv
  have hnz := (Real.sqrt_pos.mpr hE).ne'
  have sq := Real.sq_sqrt hE.le
  refine ⟨(Real.sqrt (E (u:S)))⁻¹ • (u:S),L.ker.smul_mem _ u.property,?_⟩
  rw [scale]
  calc
    _ = ((Real.sqrt (E (u:S)))⁻¹)^2 * (Real.sqrt (E (u:S)))^2 := by
      rw [pow_two ((Real.sqrt (E (u:S)))⁻¹),sq]
    _ = 1 := by rw [←mul_pow,inv_mul_cancel₀ hnz,one_pow]

#print axioms native_actual_unit_kernel_nonempty

private theorem native_common_menu_window_of_compact_tests
    {X S «ι» : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    {B : Set (X×S)} (compact : IsCompact B) (x : X)
    (V : «ι» → Set X) (openV : ∀ i, IsOpen (V i))
    (U : «ι» → Set (X×S)) (openU : ∀ i, IsOpen (U i))
    (hit : ∀ z∈B,z.1=x → ∃ i,x∈V i ∧ z∈U i) :
    ∃ (I : Finset {i : «ι» // x∈V i}) (O : Set X),IsOpen O ∧ x∈O ∧
      (∀ l : ↥I,O⊆V l.val.val) ∧ ∀ z∈B,z.1∈O → ∃ l : ↥I,z∈U l.val.val := by
  classical
  let fiber := B ∩ Prod.fst ⁻¹' ({x} : Set X)
  have cf : IsCompact fiber := compact.inter_right (isClosed_singleton.preimage continuous_fst)
  have covered : fiber⊆⋃ i : {i : «ι» // x∈V i},U i.val := by
    intro z hz
    obtain ⟨i,hx,hz'⟩ := hit z hz.1 hz.2
    exact mem_iUnion.mpr ⟨⟨i,hx⟩,hz'⟩
  obtain ⟨I,covI⟩ := cf.elim_finite_subcover (fun i : {i : «ι» // x∈V i} => U i.val)
    (fun i => openU i.val) covered
  let W := ⋃ l : ↥I,U l.val.val
  have ow : IsOpen W := isOpen_iUnion (fun l : ↥I => openU l.val.val)
  have inW : fiber⊆W := by
    intro z hz
    obtain ⟨i,h⟩ := mem_iUnion.mp (covI hz)
    obtain ⟨hi,hu⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
  let bad := Prod.fst '' (B ∩ Wᶜ)
  have closed : IsClosed bad := ((compact.inter_right ow.isClosed_compl).image continuous_fst).isClosed
  have safe : x∉bad := by
    rintro ⟨z,⟨hb,off⟩,eq⟩
    exact off (inW ⟨hb,eq⟩)
  let O := badᶜ ∩ ⋂ l : ↥I,V l.val.val
  refine ⟨I,O,closed.isOpen_compl.inter (isOpen_iInter_of_finite (fun l : ↥I => openV l.val.val)),
    ⟨safe,mem_iInter.mpr (fun l => l.val.property)⟩,?_,?_⟩
  · intro l y hy
    exact mem_iInter.mp hy.2 l
  · intro z hb hz
    have hzW : z∈W := by
      by_contra off
      exact hz.1 ⟨z,⟨hb,off⟩,rfl⟩
    exact mem_iUnion.mp hzW

#print axioms native_common_menu_window_of_compact_tests

private theorem native_early_perturbed_unit_graph
    {X V S N : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (K : Set X) (compact : IsCompact K) (C : X→S→L[ℝ]N)
    (D₁ : X→V→L[ℝ]S→L[ℝ]N) (hc : ContinuousOn C K) (hd : ContinuousOn D₁ K)
    (E₀ : ↥K×S→ℝ) (ce : Continuous E₀) (positive : ∀ k v,v≠0→0<E₀ (k,v))
    (scale : ∀ k v (t:ℝ),E₀ (k,t•v)=t*t*E₀ (k,v)) (r : ℝ) :
    IsCompact {p : (X×S)×((S→L[ℝ]N)×(V→L[ℝ]S→L[ℝ]N)) |
      ∃ hk : p.1.1∈K,E₀ (⟨p.1.1,hk⟩,p.1.2)=1 ∧ p.2.1 p.1.2=0 ∧
        ‖p.2.1-C p.1.1‖≤r ∧ ‖p.2.2-D₁ p.1.1‖≤r} := by
  classical
  letI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp compact
  let A := S→L[ℝ]N
  let B := V→L[ℝ]A
  let T := (↥K×S)×(A×B)
  let first := fun w:T => C w.1.1.val+w.2.1
  let next := fun w:T => D₁ w.1.1.val+w.2.2
  have c₀ : Continuous (fun k:↥K => C k.val) := continuousOn_iff_continuous_restrict.mp hc
  have d₀ : Continuous (fun k:↥K => D₁ k.val) := continuousOn_iff_continuous_restrict.mp hd
  have cf : Continuous first := (c₀.comp (continuous_fst.comp continuous_fst)).add (continuous_fst.comp continuous_snd)
  have cn : Continuous next := (d₀.comp (continuous_fst.comp continuous_fst)).add (continuous_snd.comp continuous_snd)
  let read := fun w:T => ((w.1.1.val,w.1.2),(first w,next w))
  have cr : Continuous read := ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)).prodMk (cf.prodMk cn)
  let box := ({p:↥K×S | E₀ p=1} ×ˢ (Metric.closedBall (0:A) r ×ˢ Metric.closedBall (0:B) r)) ∩
    {w:T | first w w.1.2=0}
  have cb : IsCompact box := ((CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_energy_shell
    E₀ ce positive scale).prod ((isCompact_closedBall (0:A) r).prod (isCompact_closedBall (0:B) r))).inter_right
      (isClosed_eq (cf.clm_apply (continuous_snd.comp continuous_fst)) continuous_const)
  convert cb.image cr using 1
  ext p
  constructor
  · rintro ⟨hk,unit,ker,hf,hj⟩
    have qf : C p.1.1+(p.2.1-C p.1.1)=p.2.1 := by abel
    have qj : D₁ p.1.1+(p.2.2-D₁ p.1.1)=p.2.2 := by abel
    refine ⟨((⟨p.1.1,hk⟩,p.1.2),(p.2.1-C p.1.1,p.2.2-D₁ p.1.1)),⟨⟨unit,?_,?_⟩,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hf
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hj
    · simpa only [first,qf] using ker
    · simp only [read,first,next,qf,qj]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w.1.1.property,hw.1.1,hw.2,?_,?_⟩
    · change ‖(C w.1.1.val+w.2.1)-C w.1.1.val‖≤r
      rw [show (C w.1.1.val+w.2.1)-C w.1.1.val=w.2.1 by abel]
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.2.1
    · change ‖(D₁ w.1.1.val+w.2.2)-D₁ w.1.1.val‖≤r
      rw [show (D₁ w.1.1.val+w.2.2)-D₁ w.1.1.val=w.2.2 by abel]
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.2.2

#print axioms native_early_perturbed_unit_graph

private theorem native_early_open_signed_owner
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (jg : S≃ₗ[ℝ] SymmetricSquare Model) (gm : S≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model) (K : P→Set X) (C : P→X→S→L[ℝ]N)
    (D₁ : P→X→Model→L[ℝ]S→L[ℝ]N) (E₀ : ∀ i,(↥(K i))×S→ℝ) (sg : P→ℝ)
    (μ : ∀ i:P,X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ i:P,X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook jg gm e K C D₁ E₀ sg μ L) (i:P) :
    let B := fun k => {z:X×S | ∃ h:z.1∈K k,E₀ k (⟨z.1,h⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ρ := prices.choose
    let δ := prices.choose_spec.2.choose
    let tubes := prices.choose_spec.2.choose_spec.2.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    ∀ (p:Par) (hk:p.1∈K i) (v:S),p.2.1 v=0 → E₀ i (⟨p.1,hk⟩,v)=1 →
      ‖p.2.1-C i p.1‖≤min ρ δ/2 → ‖p.2.2-D₁ i p.1‖≤min ρ δ/2 →
      ∃ (z:↥(B i)) (l:↥(labels i)),z∈U i l ∧ z.val.1=p.1 ∧
        let O := {w:Par | _root_.dist w.1 z.val.1<r i ∧
          ‖w.2.1-C i z.val.1‖<r i ∧ ‖w.2.2-D₁ i z.val.1‖<r i}
        let testSet := Metric.ball z.val.2 (r i)
        let c := cell i l
        let a := centers i l.val
        IsOpen O ∧ p∈O ∧ IsOpen testSet ∧ v∈testSet ∧ ∀ w∈O,
          c.works jg gm e a (μ i l.val.val c.d) (L i l.val.val c.d) ((w.1,z.val.2),w.2) ∧
          ∀ v'∈testSet,∀ b:ℝ,0≤b → b≤r i → ∀ t∈L i l.val.val c.d,
            r i<c.sampledStress jg a.chart ((w.1,z.val.2),w.2) v' (sg i) b t := by
  intro B centers labels cell prices ρ δ tubes U r Par p hk v ker unit closeF closeD
  have hp : 0<min ρ δ := lt_min prices.choose_spec.1 prices.choose_spec.2.choose_spec.1
  have smaller := half_lt_self hp
  obtain ⟨z,l,owner,zx,_,nearV,nearF,nearD,_,_⟩ :=
    tubes.choose_spec.choose_spec.2.2.2 i p.1 hk p.2.1 p.2.2 v ker unit
      (closeF.trans_lt smaller) ((closeD.trans_lt smaller).trans_le (min_le_left _ _))
  refine ⟨z,l,owner,zx,?_⟩
  intro O testSet c a
  have rp := (tubes.choose_spec.choose_spec.1 i).1
  have op : IsOpen O :=
    (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const).inter
       (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).norm continuous_const))
  refine ⟨op,⟨by simpa only [zx,dist_self] using rp,nearF,nearD⟩,Metric.isOpen_ball,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_eq_norm] using nearV
  · intro w hw
    have keyDist : _root_.dist (w.1,z.val.2) z.val≤r i := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact hw.1.le
    have use := (tubes.choose_spec.choose_spec.2.2.1 i l).2.2.2 z owner
      (w.1,z.val.2) keyDist w.2.1 hw.2.1.le w.2.2 hw.2.2.le
    have sameSign : |sg i-sg i|≤r i := by simpa only [sub_self,abs_zero] using rp.le
    refine ⟨(use z.val.2 (by simpa only [sub_self,norm_zero] using rp.le) (sg i) sameSign).1,?_⟩
    intro v' hv
    have vv : ‖v'-z.val.2‖<r i := by simpa only [Metric.mem_ball,dist_eq_norm] using hv
    exact (use v' vv.le (sg i) sameSign).2

#print axioms native_early_open_signed_owner

private theorem native_early_paired_parameter_windows
    {P S A : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace S]
    (graph : Set (P×S)) (cg : IsCompact graph)
    (O : A→Bool→Set P) (tests : A→Bool→Set S)
    (openO : ∀ a b,IsOpen (O a b)) (openTests : ∀ a b,IsOpen (tests a b))
    (hit : ∀ q∈graph,∃ a:A,∀ b:Bool,q.1∈O a b ∧ q.2∈tests a b) :
    let bases := Prod.fst '' graph
    let both := fun a:A => O a false ∩ O a true
    ∃ sites : Finset (↥bases), ∃ tags : ∀ p:↥sites,Finset {a:A // p.val.val∈both a},
      ∃ W : ↥sites→Set P,
        (∀ p,IsOpen (W p) ∧ p.val.val∈W p ∧ (tags p).Nonempty ∧
          (∀ t:↥(tags p),∀ b:Bool,W p⊆O t.val.val b) ∧
          ∀ q∈graph,q.1∈W p → ∃ t:↥(tags p),∀ b:Bool,q.2∈tests t.val.val b) ∧
        ∀ x∈bases,∃ p:↥sites,x∈W p := by
  classical
  intro bases both
  let tube := fun a:A => both a ×ˢ (tests a false ∩ tests a true)
  have openBoth (a:A) : IsOpen (both a) := (openO a false).inter (openO a true)
  have openTube (a:A) : IsOpen (tube a) :=
    (openBoth a).prod ((openTests a false).inter (openTests a true))
  have touch (p:↥bases) (q:P×S) (hq:q∈graph) (eq:q.1=p.val) :
      ∃ a:A,p.val∈both a ∧ q∈tube a := by
    obtain ⟨a,ha⟩ := hit q hq
    have hboth : q.1∈both a := ⟨(ha false).1,(ha true).1⟩
    exact ⟨a,eq ▸ hboth,hboth,(ha false).2,(ha true).2⟩
  choose tags W op here inside allTests using fun p:↥bases =>
    native_common_menu_window_of_compact_tests cg p.val both openBoth tube openTube (touch p)
  obtain ⟨sites,cover⟩ := (cg.image continuous_fst).elim_finite_subcover W op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,here ⟨x,hx⟩⟩)
  refine ⟨sites,fun p=>tags p.val,fun p=>W p.val,?_,?_⟩
  · intro p
    have nonempty : (tags p.val).Nonempty := by
      obtain ⟨q,hq,eq⟩ := p.val.property
      obtain ⟨t,_⟩ := allTests p.val q hq (eq.symm ▸ here p.val)
      exact ⟨t.val,t.property⟩
    refine ⟨op p.val,here p.val,nonempty,?_,?_⟩
    · intro t bit x hx
      have active := inside p.val t hx
      cases bit with
      | false => exact active.1
      | true => exact active.2
    · intro q hq hW
      obtain ⟨t,ht⟩ := allTests p.val q hq hW
      refine ⟨t,?_⟩
      intro bit
      cases bit with
      | false => exact ht.2.1
      | true => exact ht.2.2
  · intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨hps,active⟩ := mem_iUnion.mp hp
    exact ⟨⟨p,hps⟩,active⟩

#print axioms native_early_paired_parameter_windows

private theorem native_weighted_pullback_on_open_parameters
    {Par : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (J : ℕ) (f : Par → ℝ) (U : Set Par) (openU : IsOpen U) (fReg : ContDiffOn ℝ ∞ f U)
    (rawY : Model → Par) (V obs : Set Model) (openV : IsOpen V) (subObs : obs ⊆ V)
    (reg : ContDiffOn ℝ ∞ rawY V) (into : MapsTo rawY obs U) (P : ℝ) (hP : 0 ≤ P)
    (outerPrice : ∀ i ≤ J, ∀ y ∈ obs, ‖iteratedFDeriv ℝ i f (rawY y)‖ ≤ P)
    (β bw : {r : ℝ // 0 < r}) (Kinner : ℝ) (hbw : (bw:ℝ) ≤ β)
    (rawPaid : ∀ i : ℕ, 1 ≤ i → i ≤ J → ∀ y ∈ obs,
      (β:ℝ)^i * ‖iteratedFDeriv ℝ i rawY y‖ ≤ Kinner) :
    (∀ k ≤ J, ∀ y ∈ obs, (bw:ℝ)^k * ‖iteratedFDeriv ℝ k (f ∘ rawY) y‖ ≤
      (k.factorial:ℝ) * P * (max 1 Kinner)^k) ∧
    WeightedJetBound J bw obs (f ∘ rawY) ((J.factorial:ℝ)*P*(max 1 Kinner)^J) := by
  let W := V ∩ rawY ⁻¹' U
  have openW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have cv := reg.continuousOn.continuousAt (openV.mem_nhds hy.1)
    exact inter_mem (openV.mem_nhds hy.1) (cv (openU.mem_nhds hy.2))
  have subW : obs ⊆ W := fun _ hy => ⟨subObs hy,into hy⟩
  let H := max (1:ℝ) Kinner
  have oneH : 1 ≤ H := le_max_left _ _
  have nnH : 0 ≤ H := zero_le_one.trans oneH
  have sharp (k : ℕ) (hk : k ≤ J) (y : Model) (hy : y ∈ obs) :
      (bw:ℝ)^k * ‖iteratedFDeriv ℝ k (f ∘ rawY) y‖ ≤ (k.factorial:ℝ)*P*H^k := by
    have outerAt (i : ℕ) (hi : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i f U (rawY y)‖ ≤ P := by
      rw [iteratedFDerivWithin_of_isOpen i openU (into hy)]
      exact outerPrice i (hi.trans hk) y hy
    have innerAt (i : ℕ) (one : 1 ≤ i) (hi : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i rawY W y‖ ≤ (H/(β:ℝ))^i := by
      rw [iteratedFDerivWithin_of_isOpen i openW (subW hy),div_pow]
      apply (le_div_iff₀ (pow_pos β.property i)).mpr
      calc
        _ = (β:ℝ)^i * ‖iteratedFDeriv ℝ i rawY y‖ := mul_comm _ _
        _ ≤ Kinner := rawPaid i one (hi.trans hk) y hy
        _ ≤ H := le_max_right _ _
        _ = H^1 := (pow_one H).symm
        _ ≤ H^i := pow_le_pow_right₀ oneH one
    have der := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (N:=∞) (n:=k) (s:=W) (t:=U)
      (x:=y) (g:=f) (f:=rawY) (C:=P) («D»:=H/(β:ℝ))
      fReg (reg.mono (fun _ h => h.1)) (by simp) openU.uniqueDiffOn openW.uniqueDiffOn
      (fun _ h => h.2) (subW hy) outerAt innerAt
    rw [iteratedFDerivWithin_of_isOpen k openW (subW hy)] at der
    calc
      _ ≤ (β:ℝ)^k * ((k.factorial:ℝ)*P*(H/(β:ℝ))^k) :=
        mul_le_mul (pow_le_pow_left₀ bw.property.le hbw k) der (norm_nonneg _)
          (pow_nonneg β.property.le _)
      _ = (k.factorial:ℝ)*P*H^k := by
        rw [div_pow]
        field_simp [β.property.ne'] <;> ring
  refine ⟨sharp, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) (pow_nonneg nnH _), ?_⟩
  intro k hk y hy
  have hfact : (k.factorial:ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hk
  exact (sharp k hk y hy).trans (mul_le_mul (mul_le_mul_of_nonneg_right hfact hP)
    (pow_le_pow_right₀ oneH hk) (pow_nonneg nnH _) (mul_nonneg (Nat.cast_nonneg _) hP))

#print axioms native_weighted_pullback_on_open_parameters

section ParameterPartitionPrices

variable {Tag Par : Type*} [Fintype Tag] [NormedAddCommGroup Par] [NormedSpace ℝ Par]
  {bases : Set Par}

private abbrev native_parameter_partition_prices
    (part : SmoothPartitionOfUnity Tag 𝓘(ℝ,Par) Par bases) : Prop :=
  ∀ J : ℕ, ∃ P : ℝ, 0 ≤ P ∧
    (∀ a : Tag, ∀ k ≤ J, ∀ w ∈ Metric.cthickening (1:ℝ) bases,
      ‖iteratedFDeriv ℝ k (fun z : Par => part a z) w‖ ≤ P) ∧
    ∀ (a : Tag) (rawY : Model → Par) (V obs : Set Model), IsOpen V → obs ⊆ V →
      ContDiffOn ℝ ∞ rawY V → MapsTo rawY obs (Metric.cthickening (1:ℝ) bases) →
      ∀ (β bw : {r : ℝ // 0 < r}) (Kinner : ℝ), (bw:ℝ) ≤ β →
        (∀ i : ℕ, 1 ≤ i → i ≤ J → ∀ y ∈ obs,
          (β:ℝ)^i * ‖iteratedFDeriv ℝ i rawY y‖ ≤ Kinner) →
        (∀ k ≤ J, ∀ y ∈ obs, (bw:ℝ)^k *
          ‖iteratedFDeriv ℝ k ((fun z : Par => part a z) ∘ rawY) y‖ ≤
          (k.factorial:ℝ) * P * (max 1 Kinner)^k) ∧
        WeightedJetBound J bw obs ((fun z : Par => part a z) ∘ rawY)
          ((J.factorial:ℝ) * P * (max 1 Kinner)^J)

private theorem native_parameter_partition_prices_of_compact [FiniteDimensional ℝ Par]
    (part : SmoothPartitionOfUnity Tag 𝓘(ℝ,Par) Par bases) (compact : IsCompact bases) :
    native_parameter_partition_prices (n:=n) part := by
  classical
  intro J
  let f := fun (a : Tag) (w : Par) => part a w
  have smooth (a : Tag) : ContDiff ℝ ∞ (f a) := (part a).contMDiff.contDiff
  obtain ⟨P,hP,price⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
    (fun _ : Tag => Metric.cthickening (1:ℝ) bases) (fun _ => compact.cthickening)
    f (fun a _ _ => (smooth a).contDiffAt) 0 J
  have quote (a : Tag) (i : ℕ) (hi : i ≤ J) (w : Par)
      (hw : w ∈ Metric.cthickening (1:ℝ) bases) : ‖iteratedFDeriv ℝ i (f a) w‖ ≤ P := by
    simpa only [Nat.add_zero] using price a i hi w hw
  refine ⟨P,hP,quote,?_⟩
  intro a rawY V obs openV subObs reg into β bw Kinner hbw rawPaid
  exact native_weighted_pullback_on_open_parameters J (f a) univ isOpen_univ
    (smooth a).contDiffOn rawY V obs openV subObs reg (fun _ _ => Set.mem_univ _)
    P hP (fun i hi y hy => quote a i hi _ (into hy)) β bw Kinner hbw rawPaid

#print axioms native_parameter_partition_prices
#print axioms native_parameter_partition_prices_of_compact

end ParameterPartitionPrices

private theorem native_same_book_parameter_partition_prices
    {X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (K : Set X) (compact : IsCompact K) (C : X→S→L[ℝ]N)
    (D₁ : X→Model→L[ℝ]S→L[ℝ]N) (hc : ContinuousOn C K) (hd : ContinuousOn D₁ K)
    (E₀ : ↥K×S→ℝ) (ce : Continuous E₀) (pos : ∀ k v,v≠0→0<E₀ (k,v))
    (scale : ∀ k v (t:ℝ),E₀ (k,t•v)=t*t*E₀ (k,v)) (r : ℝ) :
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    let graph := {q:Par×S | ∃ hk:q.1.1∈K,E₀ (⟨q.1.1,hk⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C q.1.1‖≤r ∧ ‖q.1.2.2-D₁ q.1.1‖≤r}
    ∀ {Tag : Type*} [Fintype Tag] (part : SmoothPartitionOfUnity Tag 𝓘(ℝ,Par) Par (Prod.fst '' graph)),
      native_parameter_partition_prices (n:=n) part := by
  intro Par graph Tag instTag part
  apply native_parameter_partition_prices_of_compact part
  let drop := fun p:(X×S)×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N)) => (p.1.1,p.2)
  have cdrop : Continuous drop := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have shell := native_early_perturbed_unit_graph K compact C D₁ hc hd E₀ ce pos scale r
  convert shell.image cdrop using 1
  ext w
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨((u.1,v),u.2),h,rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact ⟨((u.1.1,u.2),u.1.2),h,rfl⟩

#print axioms native_same_book_parameter_partition_prices

private theorem native_parameter_partition_collar_maps
    {Par : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (bases pad : Set Par) (compact : IsCompact bases) (inside : bases ⊆ interior pad) :
    ∃ η > (0:ℝ), Metric.cthickening η bases ⊆ interior pad ∧
      ∀ (rawY : Model → Par) (V : Set Model) (x : Model) (β bw : {r : ℝ // 0 < r})
        (Kraw : ℝ), IsOpen V → ContDiffOn ℝ ∞ rawY V → rawY x ∈ bases →
        Metric.closedBall x (bw:ℝ) ⊆ V →
        (∀ y ∈ Metric.ball x (bw:ℝ), (β:ℝ) * ‖fderiv ℝ rawY y‖ ≤ Kraw) →
        (1+Kraw)*((bw:ℝ)/(β:ℝ)) ≤ min 1 η →
        MapsTo rawY (Metric.closedBall x (bw:ℝ)) (interior pad) ∧
        MapsTo rawY (Metric.closedBall x (bw:ℝ)) (Metric.cthickening (1:ℝ) bases) := by
  obtain ⟨η,hη,buffered⟩ := compact.exists_cthickening_subset_open isOpen_interior inside
  refine ⟨η,hη,buffered,?_⟩
  intro rawY V x β bw Kraw openV reg hx contained rawSlope widthPaid
  have xBall : x ∈ Metric.ball x (bw:ℝ) := Metric.mem_ball_self bw.property
  have hK : 0 ≤ Kraw := (mul_nonneg β.property.le (norm_nonneg _)).trans (rawSlope x xBall)
  have diffOn (y : Model) (hy : y ∈ Metric.ball x (bw:ℝ)) : DifferentiableAt ℝ rawY y :=
    (reg.contDiffAt (openV.mem_nhds (contained (Metric.ball_subset_closedBall hy)))).differentiableAt (by simp)
  have slopeAt (y : Model) (hy : y ∈ Metric.ball x (bw:ℝ)) :
      ‖fderiv ℝ rawY y‖ ≤ Kraw/(β:ℝ) := by
    apply (le_div_iff₀ β.property).mpr
    simpa only [mul_comm (β:ℝ)] using rawSlope y hy
  have onBall : MapsTo rawY (Metric.ball x (bw:ℝ)) (Metric.closedBall (rawY x) (min 1 η)) := by
    intro y hy
    have span : ‖y-x‖ ≤ (bw:ℝ) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using Metric.ball_subset_closedBall hy
    change _root_.dist (rawY y) (rawY x) ≤ min 1 η
    rw [dist_eq_norm]
    calc
      _ ≤ (Kraw/(β:ℝ))*‖y-x‖ :=
        (convex_ball x (bw:ℝ)).norm_image_sub_le_of_norm_fderiv_le diffOn slopeAt xBall hy
      _ ≤ (Kraw/(β:ℝ))*(bw:ℝ) := mul_le_mul_of_nonneg_left span (div_nonneg hK β.property.le)
      _ = Kraw*((bw:ℝ)/(β:ℝ)) := by ring
      _ ≤ (1+Kraw)*((bw:ℝ)/(β:ℝ)) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (div_nonneg bw.property.le β.property.le)
      _ ≤ min 1 η := widthPaid
  have closedHit := onBall.closure_of_continuousOn (by
    rw [closure_ball x bw.property.ne']
    exact reg.continuousOn.mono contained)
  rw [closure_ball x bw.property.ne', Metric.isClosed_closedBall.closure_eq] at closedHit
  have moved (y : Model) (hy : y ∈ Metric.closedBall x (bw:ℝ)) :
      _root_.dist (rawY y) (rawY x) ≤ min 1 η := closedHit hy
  have into (s₀ : ℝ) (hs : min 1 η ≤ s₀) :
      MapsTo rawY (Metric.closedBall x (bw:ℝ)) (Metric.cthickening s₀ bases) :=
    fun y hy => Metric.mem_cthickening_of_dist_le (rawY y) (rawY x) s₀ bases hx ((moved y hy).trans hs)
  exact ⟨fun _ hy => buffered (into η (min_le_right _ _) hy), into 1 (min_le_left _ _)⟩

#print axioms native_parameter_partition_collar_maps

private theorem native_parameter_partition_root_collar
    {X Idx : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype Idx]
    (bases : Set X) (compact : IsCompact bases)
    (part : SmoothPartitionOfUnity Idx 𝓘(ℝ,X) X bases) (region : Idx → Set X)
    (sub : part.IsSubordinate region) :
    let den := fun w:X => ∑ i:Idx,(part i w)^2
    let amp := fun i (w:X) => part i w / Real.sqrt (den w)
    ∃ pad : Set X,IsCompact pad ∧ bases⊆interior pad ∧
      (∀ w∈pad,0<den w ∧ (∑ i:Idx,(amp i w)^2)=1) ∧
      (∀ i w,w∈pad → ContDiffAt ℝ ∞ (amp i) w) ∧
      (∀ i,tsupport (amp i)⊆region i) ∧
      ∀ J:ℕ,∃ fee:ℝ,0≤fee ∧ ∀ i (k:ℕ),k≤J → ∀ w∈pad,‖iteratedFDeriv ℝ k (amp i) w‖≤fee := by
  classical
  intro den amp
  have partReg (i:Idx) : ContDiff ℝ ∞ (fun w:X=>part i w) := (part i).contMDiff.contDiff
  have denReg : ContDiff ℝ ∞ den := ContDiff.sum (s:=Finset.univ) (fun i _=>(partReg i).pow 2)
  let pos := {w:X | 0<den w}
  have openPos : IsOpen pos := isOpen_lt continuous_const denReg.continuous
  have posAt : bases⊆pos := by
    intro w hw
    obtain ⟨i,hi⟩ := part.exists_pos_of_mem hw
    exact (sq_pos_of_pos hi).trans_le (Finset.single_le_sum
      (s:=Finset.univ) (f:=fun j:Idx=>(part j w)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i))
  obtain ⟨pad,hpad,baseIn,padIn⟩ := exists_compact_between compact openPos posAt
  have reg (i:Idx) (w:X) (hw:w∈pad) : ContDiffAt ℝ ∞ (amp i) w := by
    have hd : 0<den w := padIn hw
    exact (partReg i).contDiffAt.div
      ((Real.contDiffAt_sqrt hd.ne').comp w denReg.contDiffAt) (Real.sqrt_pos.mpr hd).ne'
  refine ⟨pad,hpad,baseIn,?_,reg,?_,?_⟩
  · intro w hw
    have hd : 0<den w := padIn hw
    refine ⟨hd,?_⟩
    calc
      (∑ i:Idx,(amp i w)^2) = (∑ i:Idx,(part i w)^2) / den w := by
        simp only [amp,div_pow,Real.sq_sqrt hd.le,Finset.sum_div]
      _ = den w / den w := rfl
      _ = 1 := div_self hd.ne'
  · intro i
    refine (show tsupport (amp i)⊆tsupport (fun w:X=>part i w) from ?_).trans (sub i)
    apply closure_mono
    intro w hw hzero
    exact hw (by change part i w / Real.sqrt (den w) = 0; rw [hzero,zero_div])
  · intro J
    simpa only [Nat.add_zero] using CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
      (fun _:Idx=>pad) (fun _=>hpad) amp reg 0 J

#print axioms native_parameter_partition_root_collar

private theorem native_same_parameter_masks_on_raw_ball
    {Par Site : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    [FiniteDimensional ℝ Par] [Fintype Site]
    (bases rayPad : Set Par) (compactBases : IsCompact bases)
    (insideRay : bases ⊆ interior rayPad)
    (part : SmoothPartitionOfUnity Site 𝓘(ℝ,Par) Par bases)
    (region : Site → Set Par) (sub : part.IsSubordinate region) (J : ℕ) :
    let den := fun w : Par => ∑ s : Site,(part s w)^2
    let amp := fun (s : Site) (w : Par) => part s w / Real.sqrt (den w)
    let rootPad := (native_parameter_partition_root_collar bases compactBases part region sub).choose
    ∃ η > (0:ℝ), ∃ P ≥ (0:ℝ),
      Metric.cthickening η bases ⊆ interior (rootPad ∩ rayPad) ∧
      ∀ (rawY : Model → Par) (V Kbuf : Set Model) (x : Model)
        (β bw : {r : ℝ // 0<r}) (Kinner : ℝ),
        IsOpen V → Kbuf ⊆ V → ContDiffOn ℝ ∞ rawY V → rawY x ∈ bases →
        Metric.closedBall x (bw:ℝ) ⊆ Kbuf → (bw:ℝ) ≤ β →
        (∀ k, 1≤k → k≤J+1 → ∀ y∈Kbuf,
          (β:ℝ)^k*‖iteratedFDeriv ℝ k rawY y‖ ≤ Kinner) →
        (1+Kinner)*((bw:ℝ)/(β:ℝ)) ≤ min 1 η →
        let obs := Metric.closedBall x (bw:ℝ)
        MapsTo rawY obs (interior (rootPad ∩ rayPad)) ∧
        MapsTo rawY obs (Metric.cthickening 1 bases) ∧
        (∀ y∈obs, (∑ s : Site, (amp s (rawY y))^2)=1) ∧
        ∀ s : Site,
          WeightedJetBound J bw obs (amp s ∘ rawY)
            ((J.factorial:ℝ)*P*(max 1 Kinner)^J) ∧
          ∀ y∈obs, y∈tsupport (amp s ∘ rawY) → rawY y∈tsupport (part s) := by
  classical
  intro den amp rootPad
  have cert := (native_parameter_partition_root_collar bases compactBases part region sub).choose_spec
  obtain ⟨_,insideRoot,unitAt,regAt,_,buy⟩ := cert
  have insideJoint : bases ⊆ interior (rootPad ∩ rayPad) := by
    rw [interior_inter]
    exact fun y hy => ⟨insideRoot hy,insideRay hy⟩
  obtain ⟨η,hη,collar,scanAt⟩ :=
    native_parameter_partition_collar_maps (n:=n) bases (rootPad ∩ rayPad) compactBases insideJoint
  obtain ⟨P,hP,price⟩ := buy J
  refine ⟨η,hη,P,hP,collar,?_⟩
  intro rawY V Kbuf x β bw Kinner openV bufInV reg inBases ballInBuf bwLe rawPaid ratio obs
  have ballInV := ballInBuf.trans bufInV
  have first (y : Model) (hy : y∈Metric.ball x (bw:ℝ)) : (β:ℝ)*‖fderiv ℝ rawY y‖ ≤ Kinner := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using
      rawPaid 1 le_rfl (by omega) y (ballInBuf (Metric.ball_subset_closedBall hy))
  obtain ⟨scan,thick⟩ := scanAt rawY V x β bw Kinner openV reg inBases ballInV first ratio
  have scanRoot : MapsTo rawY obs (interior rootPad) :=
    fun y hy => interior_mono (inter_subset_left ..) (scan hy)
  refine ⟨scan,thick,fun y hy => (unitAt _ (interior_subset (scanRoot hy))).2,?_⟩
  intro s
  have regOuter : ContDiffOn ℝ ∞ (amp s) (interior rootPad) :=
    fun y hy => (regAt s y (interior_subset hy)).contDiffWithinAt
  have whole := native_weighted_pullback_on_open_parameters J (amp s) (interior rootPad) isOpen_interior
    regOuter rawY V obs openV ballInV reg scanRoot P hP
    (fun k hk y hy => price s k hk _ (interior_subset (scanRoot hy))) β bw Kinner bwLe
    (fun k hk hJ y hy => rawPaid k hk (by omega) y (ballInBuf hy))
  refine ⟨whole.2,?_⟩
  intro y hy active
  have subPart : tsupport (amp s) ⊆ tsupport (part s) := by
    apply closure_mono
    intro z hz eq
    apply hz
    change part s z / Real.sqrt (den z)=0
    rw [show part s z=0 from eq,zero_div]
  apply subPart
  by_contra off
  have baseCont := reg.continuousOn.continuousAt (openV.mem_nhds (ballInV hy))
  have locallyZero := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto baseCont
  exact (notMem_tsupport_iff_eventuallyEq.mpr locallyZero) active

#print axioms native_same_parameter_masks_on_raw_ball

private theorem native_common_parameter_mask_prices
    {Tile Par : Type*} [Fintype Tile] [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    [FiniteDimensional ℝ Par] {Site : Tile → Type*} [∀ a,Fintype (Site a)]
    (bases rayPad : Tile → Set Par) (compact : ∀ a,IsCompact (bases a))
    (inside : ∀ a,bases a ⊆ interior (rayPad a))
    (part : ∀ a,SmoothPartitionOfUnity (Site a) 𝓘(ℝ,Par) Par (bases a))
    (region : ∀ a,Site a → Set Par) (sub : ∀ a,(part a).IsSubordinate (region a)) (J : ℕ) :
    let each := fun a => native_same_parameter_masks_on_raw_ball (n:=n) (bases a) (rayPad a)
      (compact a) (inside a) (part a) (region a) (sub a) J
    ∃ η > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ a:Tile,
      η≤(each a).choose ∧ (each a).choose_spec.2.choose≤P := by
  classical
  intro each
  let ηAt := fun a : Tile => (each a).choose
  let priceAt := fun a : Tile => (each a).choose_spec.2.choose
  have ηPos (a : Tile) : 0<ηAt a := (each a).choose_spec.1
  have priceNN (a : Tile) : 0≤priceAt a := (each a).choose_spec.2.choose_spec.1
  obtain ⟨η,hη,below⟩ := positive_floor_on_finset ηAt ηPos Finset.univ
  refine ⟨η,hη,∑ a : Tile,priceAt a,Finset.sum_nonneg (fun a _ => priceNN a),?_⟩
  intro a
  exact ⟨below a (Finset.mem_univ a),
    Finset.single_le_sum (fun b _ => priceNN b) (Finset.mem_univ a)⟩

#print axioms native_common_parameter_mask_prices

private theorem native_paired_templates_of_same_book
    {Idx X S N : Type*} (Tile : Idx→Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (jg : S≃ₗ[ℝ] SymmetricSquare Model) (gm : S≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model) (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]N)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]N) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact : IsCompact (K i₀ l₀))
    (hc : ContinuousOn (C i₀) (K i₀ l₀)) (hd : ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce : Continuous (E₀ i₀ l₀)) (pos : ∀ k v,v≠0→0<E₀ i₀ l₀ (k,v))
    (scale : ∀ k v (r:ℝ),E₀ i₀ l₀ (k,r•v)=r*r*E₀ i₀ l₀ (k,v)) :
    let P := Σ i:Idx,Tile i×Bool
    let sg := fun p:P => if p.2.2 then (-1:ℝ) else 1
    let addr := fun b:Bool => (⟨i₀,l₀,b⟩:P)
    ∀ bought : NativeSignedUnitCellBook jg gm e (fun p:P=>K p.1 p.2.1) (fun p=>C p.1)
      (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1) sg (fun p=>μ p.1 (sg p)) (fun p=>L p.1 (sg p)),
    let B := fun p:P => {z:X×S | ∃ h:z.1∈K p.1 p.2.1,E₀ p.1 p.2.1 (⟨z.1,h⟩,z.2)=1 ∧ C p.1 z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labs := bought.choose_spec.choose_spec.choose
    let cells := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ρ := prices.choose
    let δ := prices.choose_spec.2.choose
    let opens := prices.choose_spec.2.choose_spec.2.2.2.1
    let U := opens.choose
    let r := opens.choose_spec.choose
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    let graph := {q:Par×S | ∃ hk:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,hk⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C i₀ q.1.1‖≤min ρ δ/2 ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤min ρ δ/2}
    let bases := Prod.fst '' graph
    ∃ (z:∀ t:↥graph,∀ b:Bool,↥(B (addr b))) (l:∀ t:↥graph,∀ b:Bool,↥(labs (addr b))),
      (∀ t b,z t b∈U (addr b) (l t b) ∧ (z t b).val.1=t.val.1.1) ∧
      let O := fun (t:↥graph) (b:Bool) => {w:Par | _root_.dist w.1 (z t b).val.1<r (addr b) ∧
        ‖w.2.1-C i₀ (z t b).val.1‖<r (addr b) ∧ ‖w.2.2-D₁ i₀ (z t b).val.1‖<r (addr b)}
      let tests := fun (t:↥graph) (b:Bool) => Metric.ball (z t b).val.2 (r (addr b))
      ∃ sites : Finset (↥bases), ∃ tags : ∀ p:↥sites,Finset {t:↥graph // p.val.val∈O t false ∩ O t true},
        ∃ (W:↥sites→Set Par) (part:SmoothPartitionOfUnity (↥sites) 𝓘(ℝ,Par) Par bases),
          part.IsSubordinate W ∧ (∀ x∈bases,∃ p:↥sites,x∈W p) ∧ ∀ p:↥sites,
            IsOpen (W p) ∧ p.val.val∈W p ∧ (tags p).Nonempty ∧
            (∀ q∈graph,q.1∈W p → ∃ t:↥(tags p),∀ b:Bool,q.2∈tests t.val.val b) ∧
            ∀ (t:↥(tags p)) (b:Bool) w,w∈W p →
              let key := z t.val.val b
              let lab := l t.val.val b
              let c := cells (addr b) lab
              let a := centers (addr b) lab.val
              let law := μ i₀ (sg (addr b)) lab.val.val c.d
              let body := L i₀ (sg (addr b)) lab.val.val c.d
              c.works jg gm e a law body ((w.1,key.val.2),w.2) ∧
              ∀ v∈tests t.val.val b,∀ t₀:ℝ,0≤t₀ → t₀≤r (addr b) → ∀ u∈body,
                r (addr b)<c.sampledStress jg a.chart ((w.1,key.val.2),w.2) v (sg (addr b)) t₀ u := by
  classical
  intro P sg addr bought B centers labs cells prices ρ δ opens U r Par graph bases
  let shuffle := fun w:(X×S)×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N)) => ((w.1.1,w.2),w.1.2)
  have cSh : Continuous shuffle :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  have compactGraph : IsCompact graph := by
    have orig := native_early_perturbed_unit_graph (V:=Model) (K i₀ l₀) compact (C i₀) (D₁ i₀)
      hc hd (E₀ i₀ l₀) ce pos scale (min ρ δ/2)
    convert orig.image cSh using 1
    ext q
    constructor
    · intro h
      exact ⟨((q.1.1,q.2),q.1.2),h,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact hw
  have takeOwner (t:↥graph) (b:Bool) :=
    let hraw : ∃ hk:t.val.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨t.val.1.1,hk⟩,t.val.2)=1 ∧ t.val.1.2.1 t.val.2=0 ∧
        ‖t.val.1.2.1-C i₀ t.val.1.1‖≤min ρ δ/2 ∧ ‖t.val.1.2.2-D₁ i₀ t.val.1.1‖≤min ρ δ/2 := t.property
    let hk := hraw.choose
    let factsAt := hraw.choose_spec
    native_early_open_signed_owner jg gm e (fun p:P=>K p.1 p.2.1) (fun p=>C p.1)
      (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1) sg (fun p=>μ p.1 (sg p)) (fun p=>L p.1 (sg p))
      bought (addr b) t.val.1 hk t.val.2 factsAt.2.1 factsAt.1 factsAt.2.2.1 factsAt.2.2.2
  choose z l owner zx properties using takeOwner
  refine ⟨z,l,fun t b=>⟨owner t b,zx t b⟩,?_⟩
  intro O tests
  have hit (q:Par×S) (hq:q∈graph) : ∃ t:↥graph,∀ b:Bool,q.1∈O t b ∧ q.2∈tests t b :=
    ⟨⟨q,hq⟩,fun b=>⟨(properties ⟨q,hq⟩ b).2.1,(properties ⟨q,hq⟩ b).2.2.2.1⟩⟩
  obtain ⟨sites,tags,W,info,covered⟩ := native_early_paired_parameter_windows graph compactGraph O tests
    (fun t b=>(properties t b).1) (fun t b=>(properties t b).2.2.1) hit
  obtain ⟨part,subPart⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Par)
    (compactGraph.image continuous_fst).isClosed W (fun p=>(info p).1)
    (fun x hx=>mem_iUnion.mpr (covered x hx))
  refine ⟨sites,tags,W,part,subPart,covered,?_⟩
  intro p
  obtain ⟨op,mid,alive,access,matchAt⟩ := info p
  refine ⟨op,mid,alive,matchAt,?_⟩
  intro t b w hw
  exact (properties t.val.val b).2.2.2.2 w (access t b hw)

#print axioms native_paired_templates_of_same_book

private theorem native_open_kernel_stress_rays
    {S N Idx : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (tests:Idx→Set S) (opened:∀ i,IsOpen (tests i)) :
    ∃ safe:Set (S→L[ℝ]N),IsOpen safe ∧ ∀ F:S→L[ℝ]N,
      F∈safe ↔ ∀ v:S,v≠0 → F v=0 → ∃ (i:Idx) (a:ℝ),0<a ∧ a • v∈tests i := by
  classical
  let cone := ⋃ (i:Idx) (a:↥(Ioi (0:ℝ))),(fun v:S=>(a:ℝ) • v) ⁻¹' tests i
  have openCone : IsOpen cone := isOpen_iUnion fun i => isOpen_iUnion fun a =>
    (opened i).preimage (continuous_const.smul continuous_id)
  let sphere := Metric.sphere (0:S) 1
  letI : CompactSpace (↥sphere) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ev := fun p:(S→L[ℝ]N)×(↥sphere) => p.1 (p.2:S)
  have ce : Continuous ev := continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd)
  let bad := {p:(S→L[ℝ]N)×(↥sphere) | ev p=0 ∧ (p.2:S)∉cone}
  have cb : IsClosed bad := (isClosed_eq ce continuous_const).inter
    (openCone.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
  let safe := (Prod.fst '' bad)ᶜ
  refine ⟨safe,(isClosedMap_fst_of_compactSpace bad cb).isOpen_compl,?_⟩
  intro F
  constructor
  · intro h v nz ker
    let u := ‖v‖⁻¹ • v
    have hn := norm_pos_iff.mpr nz
    have one : ‖u‖=1 := norm_smul_inv_norm nz
    have member : u∈sphere := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using one
    have ku : F u=0 := by simp only [u,map_smul,ker,smul_zero]
    have uc : u∈cone := by
      by_contra miss
      exact h ⟨(F,⟨u,member⟩),⟨ku,miss⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp uc
    obtain ⟨a,ha⟩ := mem_iUnion.mp hi
    refine ⟨i,a.val*‖v‖⁻¹,mul_pos a.property (inv_pos.mpr hn),?_⟩
    change a.val • u∈tests i at ha
    simpa only [u,smul_smul] using ha
  · rintro covers ⟨⟨F',v⟩,⟨kv,miss⟩,eq⟩
    change F'=F at eq
    subst F'
    have hv : ‖(v:S)‖=1 := by
      simpa only [sphere,Metric.mem_sphere,dist_zero_right] using v.property
    have nv : (v:S)≠0 := by
      intro h
      rw [h,norm_zero] at hv
      exact zero_ne_one hv
    obtain ⟨i,a,ha,hit⟩ := covers (v:S) nv kv
    exact miss (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨a,ha⟩,hit⟩⟩)

#print axioms native_open_kernel_stress_rays

private theorem native_prepaid_signed_ray_collar
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1))) :=
  let templates := native_paired_templates_of_same_book Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let coverAt := templates.choose_spec.choose_spec.2
  let z := templates.choose
  let sites := coverAt.choose
  let tags := coverAt.choose_spec.choose
  let part := coverAt.choose_spec.choose_spec.choose_spec.choose
  let info := coverAt.choose_spec.choose_spec.choose_spec.choose_spec
  let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
  let ζ := min prices.choose prices.choose_spec.2.choose / 2
  let rad := prices.choose_spec.2.choose_spec.2.2.2.1.choose_spec.choose
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  let tests := fun (site:↥sites) (tag:↥(tags site)) (bit:Bool) =>
    Metric.ball (z tag.val.val bit).val.2 (rad (addr bit))
  let Par := X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))
  let graph := {q:Par×S | ∃ h:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,h⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
    ‖q.1.2.1-C i₀ q.1.1‖≤ζ ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤ζ}
  let bases := Prod.fst '' graph
  show ∃ pad:Set Par, IsCompact pad ∧ bases⊆interior pad ∧
    ∀ w∈pad,∀ site:↥sites,w∈tsupport (part site) →
      ∀ v:S,v≠0 → w.2.1 v=0 → ∃ (tag:↥(tags site)) (a:ℝ),
        0<a ∧ ∀ bit:Bool,a • v∈tests site tag bit from by
    classical
    let rays (site:↥sites) := native_open_kernel_stress_rays
      (fun t:↥(tags site)=>tests site t false∩tests site t true)
      (fun t => Metric.isOpen_ball.inter Metric.isOpen_ball)
    let gate := ⋂ site:↥sites,(tsupport (part site))ᶜ ∪ (fun w:Par=>w.2.1) ⁻¹' (rays site).choose
    have og : IsOpen gate := isOpen_iInter_of_finite fun site =>
      (isClosed_tsupport _).isOpen_compl.union
        ((rays site).choose_spec.1.preimage (continuous_fst.comp continuous_snd))
    have follow : bases⊆gate := by
      rintro w ⟨⟨w',v₀⟩,⟨hk,_,_,valFit,jetFit⟩,eq⟩
      change w'=w at eq
      subst w'
      apply mem_iInter.mpr
      intro site
      by_cases atSupport : w∈tsupport (part site)
      · right
        apply ((rays site).choose_spec.2 w.2.1).mpr
        intro v nz ker
        let valE := E₀ i₀ l₀ (⟨w.1,hk⟩,v)
        let a := (Real.sqrt valE)⁻¹
        have hE : 0<valE := epos ⟨w.1,hk⟩ v nz
        have hroot := Real.sqrt_pos.mpr hE
        have ha : 0<a := inv_pos.mpr hroot
        have unit : E₀ i₀ l₀ (⟨w.1,hk⟩,a • v)=1 := by
          rw [resc]
          change a*a*valE=1
          calc
            _ = a^2*(Real.sqrt valE)^2 := by rw [pow_two a,Real.sq_sqrt hE.le]
            _ = (a*Real.sqrt valE)^2 := (mul_pow _ _ 2).symm
            _ = 1 := by rw [show a*Real.sqrt valE=1 from inv_mul_cancel₀ hroot.ne',one_pow]
        have scaled : w.2.1 (a • v)=0 := by simp only [map_smul,ker,smul_zero]
        have hit : (w,a • v)∈graph := ⟨hk,unit,scaled,valFit,jetFit⟩
        obtain ⟨t,matchAt⟩ := (info.2.2 site).2.2.2.1 (w,a • v) hit (info.1 site atSupport)
        exact ⟨t,a,ha,matchAt false,matchAt true⟩
      · exact Or.inl atSupport
    have compactBases : IsCompact bases := by
      have orig := native_early_perturbed_unit_graph (V:=Model) (K i₀ l₀) compact (C i₀) (D₁ i₀)
        cn cd (E₀ i₀ l₀) ce epos resc ζ
      let project := fun w:(X×S)×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k)) =>
        (w.1.1,w.2)
      have cp : Continuous project := (continuous_fst.comp continuous_fst).prodMk continuous_snd
      convert orig.image cp using 1
      ext w
      constructor
      · rintro ⟨⟨w',v⟩,h,rfl⟩
        exact ⟨((w'.1,v),w'.2),h,rfl⟩
      · rintro ⟨⟨⟨x,v⟩,F,D₀⟩,h,rfl⟩
        exact ⟨((x,F,D₀),v),h,rfl⟩
    obtain ⟨pad,cpad,inside,sub⟩ := exists_compact_between compactBases og follow
    refine ⟨pad,cpad,inside,?_⟩
    intro w hw site hs v nz ker
    have live := (mem_iInter.mp (sub hw) site).resolve_left (fun h => h hs)
    obtain ⟨t,a,ha,h⟩ := ((rays site).choose_spec.2 w.2.1).mp live v nz ker
    refine ⟨t,a,ha,?_⟩
    intro bit
    cases bit with
    | false => exact h.1
    | true => exact h.2

#print axioms native_prepaid_signed_ray_collar

private theorem native_original_physical_window_on_template
    {X P₀ S : Type*} {k : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {F₀ : M→CriticalEmbedding.E (criticalDim n)} {scale : ℝ}
    (upd : NormalMeanChart (n:=n) S k F₀ ep scale)
    (jg : S≃ₗ[ℝ]SymmetricSquare Model)
    (gm:S≃L[ℝ]StrongDual ℝ S) (gmPos:∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    {C₀:S→L[ℝ]CriticalEmbedding.E k} {D₀:Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k}
    (anchor : NativeCubicCenter 96 jg gm coords C₀ D₀ P₀ P₀ (Fin 96))
    (c : NativeMarkedCell 96 (X×S) P₀ Model S (CriticalEmbedding.E k) (Fin n))
    (opened : IsOpen c.guard)
    (μc : Measure (NativeMarkSource 96 c.d)) (body : Set (NativeMarkSource 96 c.d))
    (prototype : S) (sign radius : ℝ) (below : radius≤c.scale) (tests : Set S)
    (W : Set (X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))))
    (openW : IsOpen W)
    (useAt : ∀ w∈W,c.works jg gm coords anchor μc body ((w.1,prototype),w.2) ∧
      ∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ η∈body,
        radius<c.sampledStress jg anchor.chart ((w.1,prototype),w.2) v sign a η)
    (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY : Model→X) (test : Model→S→L[ℝ]CriticalEmbedding.E k)
    (reg : ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto : ∀ y∈V,Surjective (test y))
    (undo : ∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v))
    (x:Model) (hx:x∈V) (inside:(liftY x,(test x,fderiv ℝ test x))∈W) :
    let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
    let O := V∩par ⁻¹' W
    let rawAt := fun y:Model=>((liftY y,prototype),(test y,fderiv ℝ test y))
    let inc := fun t:Model×NativeMarkSource 96 c.d=>(rawAt t.1,t.2)
    let guard := (Prod.fst ⁻¹' O)∩(inc ⁻¹' c.guard)
    let ξ := fun t=>anchor.chart (1,c.angle (inc t))
    let offset := fun y=>c.sectionPoint (rawAt y)
    IsOpen O ∧ x∈O ∧ O⊆V ∧
    IsOpen guard ∧ (x,offset x)∈guard ∧
    (∀ t∈guard,nativePhysicalPair jg (upd.metric t.1) coords (upd.row t.1) (fderiv ℝ upd.row t.1)
        (ξ t) (c.right (inc t)) (c.left (inc t)) =
      nativePhysicalPair jg (upd.metric t.1) coords (test t.1) (fderiv ℝ test t.1)
        (ξ t) (c.right (inc t)) (c.left (inc t)) ∧
      NativePhysicalSampleAt jg (upd.metric t.1) coords (upd.row t.1) (fderiv ℝ upd.row t.1)
        (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t))) ∧
    NativeFiberSampling μc (fun t=>nativePhysicalRatio jg (upd.metric t.1) coords (upd.row t.1)
      (fderiv ℝ upd.row t.1) (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t)))
      x (offset x) guard body c.scale c.constant c.cutoff ∧
      ContDiffOn ℝ ∞ offset O ∧
      (∀ y∈O,∀ a:ℝ,0<a → a≤radius → MapsTo (fun t=>(y,offset y+a • t)) body guard) ∧
      ∀ y∈O,∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ t∈body,
        radius<c.sampledStress jg anchor.chart (rawAt y) v sign a t := by
  intro par O rawAt inc guard ξ offset
  have op : IsOpen O := reg.continuousOn.isOpen_inter_preimage openV openW
  have hit : x∈O := ⟨hx,inside⟩
  have sub : O⊆V := inter_subset_left
  have regRaw : ContDiffOn ℝ ∞ rawAt O :=
    ((reg.fst.prodMk contDiffOn_const).prodMk reg.snd).mono sub
  have owner (y:Model) (hy:y∈O) := useAt (par y) hy.2
  obtain ⟨opGuard,atGuard,samples,fee⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_purchased_cell_on_physical_jet
      jg gm gmPos coords anchor c opened μc body O op x hit rawAt regRaw.continuousOn
      upd.metric (fun y hy=>upd.positive y (onD (sub hy))) (fun y hy=>onto y (sub hy))
      (owner x hit).1 upd.row (fderiv ℝ upd.row) (fun y hy=>undo y (sub hy))
  refine ⟨op,hit,sub,opGuard,atGuard,samples,fee,?_,?_,?_⟩
  · intro y hy
    exact ((owner y hy).1.2.1.comp y (regRaw.contDiffAt (op.mem_nhds hy))).contDiffWithinAt
  · intro y hy a ha small t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := (owner y hy).1
    exact ⟨hy,(fiber a ha (small.trans below)).1 ht⟩
  · intro y hy
    exact (owner y hy).2

#print axioms native_original_physical_window_on_template

private abbrev native_active_template_physical_family
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) :=
  let templates := native_paired_templates_of_same_book Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.choose
  let labelAt := templates.choose_spec.choose
  let coverAt := templates.choose_spec.choose_spec.2
  let sites := coverAt.choose
  let tags := coverAt.choose_spec.choose
  let region := coverAt.choose_spec.choose_spec.choose
  let part := coverAt.choose_spec.choose_spec.choose_spec.choose
  let info := coverAt.choose_spec.choose_spec.choose_spec.choose_spec
  let centers := bought.choose_spec.choose
  let cells := bought.choose_spec.choose_spec.choose_spec.choose
  let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
  let facts := prices.choose_spec.2.choose_spec.2
  let tubes := facts.2.2.1
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  fun (site:↥sites) (t:↥(tags site)) (bit:Bool) (x:Model) (hx:x∈V)
      (inSupport:(liftY x,(test x,fderiv ℝ test x))∈tsupport (part site)) =>
    let key := z t.val.val bit
    let lab := labelAt t.val.val bit
    let c := cells (addr bit) lab
    let center := centers (addr bit) lab.val
    let sign : ℝ := if bit then -1 else 1
    let radius := tubes.choose_spec.choose (addr bit)
    let tests := Metric.ball key.val.2 radius
    let room := info.2.2 site
    native_original_physical_window_on_template (n:=n) upd jg gm gmPos coords center c
      (facts.2.1 (addr bit) lab).1 (μ i₀ sign lab.val.val c.d) (L i₀ sign lab.val.val c.d)
      key.val.2 sign radius (tubes.choose_spec.choose_spec.2.2.1 (addr bit) lab).2.2.1 tests
      (region site) room.1 (room.2.2.2.2 t bit)
      V openV onD liftY test rawOn onto undo x hx (info.1 site inSupport)

#print axioms native_active_template_physical_family

/-- The original owner balls bound the ray rescaling before any updated map is
chosen. Their fixed stress reserve therefore gives a uniform linear norm floor. -/
private theorem native_paired_owner_stress_floor
    {Tag S : Type*} [Fintype Tag] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (prototype : Tag→Bool→S) (radius : Bool→ℝ) (positive : ∀ b,0<radius b) :
    ∃ ε:ℝ,0<ε ∧ ∀ (t:Tag) (v:S),v≠0 → ∀ m:ℝ,0<m →
      (∀ b,‖m • v-prototype t b‖<radius b) →
      ∀ (b:Bool) (value:ℝ),radius b<m*value → ε*‖v‖<value := by
  classical
  let C : ℝ := 1+∑ t:Tag,∑ b:Bool,(radius b+‖prototype t b‖)
  have term (t:Tag) (b:Bool) : 0≤radius b+‖prototype t b‖ :=
    add_nonneg (positive b).le (norm_nonneg _)
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun t _=>Finset.sum_nonneg fun b _=>term t b)
  have bound (t:Tag) (b:Bool) : radius b+‖prototype t b‖≤C := calc
    _ ≤ ∑ c:Bool,(radius c+‖prototype t c‖) :=
      Finset.single_le_sum (fun c _=>term t c) (Finset.mem_univ b)
    _ ≤ ∑ u:Tag,∑ c:Bool,(radius c+‖prototype u c‖) :=
      Finset.single_le_sum (fun u _=>Finset.sum_nonneg fun c _=>term u c) (Finset.mem_univ t)
    _ ≤ C := le_add_of_nonneg_left zero_le_one
  have lower (b:Bool) : min (radius false) (radius true)≤radius b := by
    cases b with
    | false => exact min_le_left _ _
    | true => exact min_le_right _ _
  refine ⟨min (radius false) (radius true)/C,div_pos (lt_min (positive false) (positive true)) hC,?_⟩
  intro t v nv m hm inside b value measured
  have scaled : m*‖v‖≤C := calc
    _ = ‖m • v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    _ = ‖(m • v-prototype t b)+prototype t b‖ := by rw [sub_add_cancel]
    _ ≤ ‖m • v-prototype t b‖+‖prototype t b‖ := norm_add_le _ _
    _ ≤ radius b+‖prototype t b‖ := add_le_add (inside b).le le_rfl
    _ ≤ C := bound t b
  have valuePos : 0<value := pos_of_mul_pos_right ((positive b).trans measured) hm.le
  have total : min (radius false) (radius true)*‖v‖<C*value := calc
    _ ≤ radius b*‖v‖ := mul_le_mul_of_nonneg_right (lower b) (norm_nonneg v)
    _ < (m*value)*‖v‖ := mul_lt_mul_of_pos_right measured (norm_pos_iff.mpr nv)
    _ = (m*‖v‖)*value := by ring
    _ ≤ C*value := mul_le_mul_of_nonneg_right scaled valuePos.le
  rw [show (min (radius false) (radius true)/C)*‖v‖=
    (min (radius false) (radius true)*‖v‖)/C by ring]
  exact (div_lt_iff₀ hC).mpr (total.trans_eq (mul_comm C value))

#print axioms native_paired_owner_stress_floor

abbrev native_prepaid_physical_signed_parameter_window
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1))) :=
  let templates := native_paired_templates_of_same_book Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.choose
  let labelAt := templates.choose_spec.choose
  let coverAt := templates.choose_spec.choose_spec.2
  let sites := coverAt.choose
  let tags := coverAt.choose_spec.choose
  let region := coverAt.choose_spec.choose_spec.choose
  let part := coverAt.choose_spec.choose_spec.choose_spec.choose
  let info := coverAt.choose_spec.choose_spec.choose_spec.choose_spec
  let centers := bought.choose_spec.choose
  let cells := bought.choose_spec.choose_spec.choose_spec.choose
  let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
  let facts := prices.choose_spec.2.choose_spec.2
  let tubes := facts.2.2.1
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought
  let pad := ray.choose
  let keep := ray.choose_spec.2.2
  let paid := fun site:↥sites => native_paired_owner_stress_floor
    (fun (t:↥(tags site)) (bit:Bool)=>(z t.val.val bit).val.2)
    (fun bit:Bool=>tubes.choose_spec.choose (addr bit))
    (fun bit=>(tubes.choose_spec.choose_spec.1 (addr bit)).1)
  And.intro (fun site:↥sites=>(paid site).choose_spec.1)
  (fun {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) =>
    let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
    let physical := native_active_template_physical_family Tile jg gm gmPos coords K C D₁ E₀ μ L
      i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
    fun (obs:Set Model) (sub:obs⊆V) (scan:MapsTo par obs pad) (y:Model) (hy:y∈obs)
        (site:↥sites) (hs:par y∈tsupport (part site)) =>
    let hyV := sub hy
    let base := par y
    let sight := fun (t:↥(tags site)) (bit:Bool) =>
      let lab := labelAt t.val.val bit
      let c := cells (addr bit) lab
      let center := centers (addr bit) lab.val
      let proto := (z t.val.val bit).val.2
      c.sampledStress jg center.chart ((base.1,proto),base.2)
    let bodyAt := fun (t:↥(tags site)) (bit:Bool) =>
      let lab := labelAt t.val.val bit
      let c := cells (addr bit) lab
      L i₀ (if bit then (-1:ℝ) else 1) lab.val.val c.d
    let signedAt := fun (v:S) (nv:v≠0) (kv:v∈(upd.row y).ker) =>
      show ∃ t:↥(tags site),∀ bit:Bool,∀ a:ℝ,0≤a → a≤tubes.choose_spec.choose (addr bit) →
          ∀ η∈bodyAt t bit,(paid site).choose*‖v‖<sight t bit v (if bit then -1 else 1) a η from by
        have kt : test y v=0 := by
          obtain ⟨U₀,read,_⟩ := undo y hyV
          apply U₀.injective
          rw [←read v,map_zero]
          exact kv
        obtain ⟨t,m,hm,marks⟩ := keep base (scan hy) site hs v nv kt
        refine ⟨t,?_⟩
        intro bit a ha hrad η hη
        let room := info.2.2 site
        have receiptAt := (room.2.2.2.2 t bit base (info.1 site hs)).2 (m • v) (marks bit) a ha hrad η hη
        have read : sight t bit (m • v) (if bit then -1 else 1) a η =
            m*sight t bit v (if bit then -1 else 1) a η := by
          simp only [sight,CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.sampledStress,map_smul,smul_eq_mul]
          ring
        change tubes.choose_spec.choose (addr bit)<sight t bit (m • v) (if bit then -1 else 1) a η at receiptAt
        rw [read] at receiptAt
        exact (paid site).choose_spec.2 t v nv m hm
          (fun b=>by simpa only [Metric.mem_ball,dist_eq_norm] using marks b) bit _ receiptAt
    And.intro (fun (t:↥(tags site)) (bit:Bool) => physical site t bit y hyV hs) signedAt
  )

#print axioms native_prepaid_physical_signed_parameter_window

private abbrev native_physical_signed_parameter_window
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) :=
  let paid := native_prepaid_physical_signed_parameter_window (M:=M) Tile jg gm gmPos coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought
  let useAt := paid.2 upd V openV onD liftY test rawOn onto undo
  fun obs sub scan y hy site hs =>
    let receipt := useAt obs sub scan y hy site hs
    And.intro (receipt).1 (fun v nv kv =>
      ((receipt).2 v nv kv).imp (fun t ht bit a ha hrad η hη =>
        (mul_nonneg (paid.1 site).le (norm_nonneg v)).trans_lt (ht bit a ha hrad η hη)))

#print axioms native_physical_signed_parameter_window

private theorem native_finite_paired_owner_windows
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {k : ℕ} {F₀ : M→CriticalEmbedding.E (criticalDim n)}
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {amp : ℝ}
    (N : NormalMeanChart (n:=n) S k F₀ ep amp) (V : Set Model) (openV : IsOpen V)
    (inside : V⊆N.domain) (x:Model) (hx:x∈V)
    (strict : Module.finrank ℝ (CriticalEmbedding.E k) < Module.finrank ℝ S) :
    let At := {v:S // v∈(N.row x).ker ∧ N.metric x v v=1}
    ∀ (room : At→Bool→Set Model) (anchor : At→Bool→S) (radius : At→Bool→ℝ),
      (∀ u b,IsOpen (room u b)) → (∀ u b,x∈room u b) →
      (∀ u b,‖(u:S)-anchor u b‖<radius u b) →
      let both := fun u:At => room u false ∩ room u true
      ∃ (I : Finset {u:At // x∈both u}) (O : Set Model),
        I.Nonempty ∧ IsOpen O ∧ x∈O ∧ O⊆V ∧
        (∀ l:↥I,∀ b:Bool,O⊆room l.val.val b) ∧
        ∀ y∈O,∀ v:S,v∈(N.row y).ker → N.metric y v v=1 →
          ∃ l:↥I,∀ b:Bool,‖v-anchor l.val.val b‖<radius l.val.val b := by
  classical
  intro At room anchor radius opened contains atStress both
  obtain ⟨d,hd,ballIn⟩ := Metric.isOpen_iff.mp openV x hx
  let K := Metric.closedBall x (d/2)
  have subK : K⊆V := (Metric.closedBall_subset_ball (half_lt_self hd)).trans ballIn
  have subD := subK.trans inside
  have xK : x∈K := Metric.mem_closedBall_self (half_pos hd).le
  let energy := fun z:(↥K)×S => N.metric z.1.val z.2 z.2
  have mc : Continuous (fun y:↥K => (N.metric y.val).toContinuousLinearMap) :=
    continuousOn_iff_continuous_restrict.mp (N.metricSmooth.continuousOn.mono subD)
  have ce : Continuous energy := ((mc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have scale (a:Model) (v:S) (t:ℝ) :
      N.metric a (t • v) (t • v)=t*t*N.metric a v v := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  let graph := {z:Model×S | ∃ hy:z.1∈K,energy (⟨z.1,hy⟩,z.2)=1 ∧ N.row z.1 z.2=0}
  have compact : IsCompact graph := (CriticalEmbedding.Installation.TerminalSampledShape.native_compact_unit_kernel_graph
    (N.metric x) (N.positive x (inside hx)) K (isCompact_closedBall _ _) N.row
    (N.rowSmooth.continuousOn.mono subD) (fun y hy => N.onto y (subD hy)) energy ce
    (fun y v hv => N.positive y.val (subD y.property) v hv)
    (fun y v t => scale y.val v t)).1
  let stresses := fun u:At => Metric.ball (anchor u false) (radius u false) ∩
    Metric.ball (anchor u true) (radius u true)
  let patch := fun u:At => both u ×ˢ stresses u
  have hit (z:Model×S) (hz:z∈graph) (eq:z.1=x) : ∃ u:At,x∈both u ∧ z∈patch u := by
    rcases z with ⟨y,v⟩
    change y=x at eq
    subst y
    obtain ⟨_,hu,ker⟩ := hz
    let u : At := ⟨v,ker,hu⟩
    have bothAt : x∈both u := ⟨contains u false,contains u true⟩
    refine ⟨u,bothAt,bothAt,?_,?_⟩
    · simpa only [Metric.mem_ball,dist_eq_norm] using atStress u false
    · simpa only [Metric.mem_ball,dist_eq_norm] using atStress u true
  obtain ⟨I,O₀,op₀,at₀,localAt,cover⟩ := native_common_menu_window_of_compact_tests
    compact x both (fun u=>(opened u false).inter (opened u true)) patch
    (fun u=>((opened u false).inter (opened u true)).prod (Metric.isOpen_ball.inter Metric.isOpen_ball)) hit
  let gap := Module.finrank ℝ S - Module.finrank ℝ (CriticalEmbedding.E k)
  have dim : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + gap := by
    dsimp only [gap]
    omega
  have hn : 0 < gap := Nat.sub_pos_of_lt strict
  obtain ⟨v,hk,hu⟩ := native_actual_unit_kernel_nonempty (n:=gap) (N.row x) (N.onto x (inside hx)) dim hn
    (fun v=>N.metric x v v) (N.positive x (inside hx)) (scale x)
  have gx : (x,v)∈graph := ⟨xK,hu,hk⟩
  obtain ⟨u₀,_⟩ := cover (x,v) gx at₀
  refine ⟨I,O₀∩Metric.ball x (d/2),⟨u₀.val,u₀.property⟩,op₀.inter Metric.isOpen_ball,
    ⟨at₀,Metric.mem_ball_self (half_pos hd)⟩,fun _ hy => subK (Metric.ball_subset_closedBall hy.2),?_,?_⟩
  · intro l b y hy
    cases b with
    | false => exact (localAt l hy.1).1
    | true => exact (localAt l hy.1).2
  · intro y hy v ker hu
    have gy : (y,v)∈graph := ⟨Metric.ball_subset_closedBall hy.2,hu,ker⟩
    obtain ⟨l,hl⟩ := cover (y,v) gy hy.1
    refine ⟨l,?_⟩
    intro b
    cases b with
    | false => simpa only [Metric.mem_ball,dist_eq_norm] using hl.2.1
    | true => simpa only [Metric.mem_ball,dist_eq_norm] using hl.2.2

#print axioms native_finite_paired_owner_windows



/-- A finite-index transport acts on both the old frame and the actual
packet before the reader is applied. The equality is of whole functions. -/
private theorem native_room_recipe_index
    {n₁ m₁ k₁ q₁ a₁ b₁ : ℕ} {M₁ Rest₁ Reg Res Ord Mode Site₁ : Type*}
    [Fintype Reg] {W : CriticalEmbedding.E n₁ → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (h : a₁=b₁) (names₁ : Fin q₁≃Fin m₁⊕(Unit⊕Rest₁))
    (data₁ : Recipe M₁ m₁ k₁) (cutoff : Fin m₁→M₁→ℝ)
    (inv : CriticalEmbedding.E n₁→M₁) (point : CriticalEmbedding.E n₁→CriticalEmbedding.E n₁)
    (axes : CriticalEmbedding.E n₁→CriticalEmbedding.E q₁→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (pulse : M₁→CriticalEmbedding.E a₁)
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n₁) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m₁+1)) Mode Site₁ (CriticalEmbedding.E n₁))
    (L : ∀ x,WithLp 2 (CriticalEmbedding.E (m₁+1)×W x)→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (strength₁ : ℝ) (center : CriticalEmbedding.E n₁) (scale : Installation.FiniteInstallationFamily.Scale) :
    let J₀ := blockIndexIsometry h
    let F := recipeTerminalFrame names₁ data₁ cutoff inv point axes pulse
    let F' := recipeTerminalFrame names₁ data₁ cutoff inv point
      (fun y => J₀.toLinearIsometry.comp (axes y)) (fun x => J₀ (pulse x))
    let packet := fundedCarriedMainPacket T H L id
    let packet' := fundedCarriedMainPacket T H (fun x => J₀.toLinearIsometry.comp (L x)) id
    (fun y => F'.model strength₁ point y+
      readTensor (F'.reader strength₁ y) (packetAcceleration packet' center scale y)) =
      (fun y => F.model strength₁ point y+
        readTensor (F.reader strength₁ y) (packetAcceleration packet center scale y)) := by
  subst b₁
  rfl

/-- The original-coordinate full model uses the same seed, installed
ordinary stages, incoming pulse, Fourier table and material parameter. -/
private def nativeRoomOriginalModel (i : «ι») (a : M) (center : Model) : Model→Shape :=
  let inv := pull i
  let point := fun y : Model => center+(terminalWidth:ℝ) • y
  let frame := recipeTerminalFrame names innerData fraction inv point
    (fun y => recipeCarriedAxes sampleInitialGraph (seeds.original a) (sampleStage (bCount+1)) originalCarry (inv (point y)))
    originalPulse
  let packet := fundedCarriedMainPacket (terminalFourierChartData sampleFourierTable inv)
    (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
  fun y => terminalTensorStressRead material
    (frame.model strength point y+readTensor (frame.reader strength y)
      (packetAcceleration packet center terminalWidth y))

local notation:max "originalModel" i:arg a:arg center:arg =>
  nativeRoomOriginalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) material i a center

include hh in
/-- The paid critical-coordinate model is exactly the original full model.
No restriction to the kernel, individual rows or a single base point is used. -/
private theorem native_room_full_model (i : «ι») (a : M) (center : Model) (start : Local)
    (V K : Set Model) :
    let w := workingShapeWindow (sampleFundedWindow i center start) V K
    terminalModelShape material w (actualFrame a i w)=originalModel i a center := by
  intro w
  have cost_eq : w.C=strength := rfl
  have center_eq : w.center=center := rfl
  have scale_eq : w.scale=terminalWidth := rfl
  have point_eq : w.point=(fun y : Model => center+(terminalWidth:ℝ) • y) := rfl
  have main_eq : w.main=fundedCarriedMainPacket (terminalFourierChartData sampleFourierTable (pull i))
      (terminalDebitChartData H₁ (pull i))
      (fun v => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp (originalSplit ((pull i) v))) id := rfl
  have frame_eq := measured_polar_frame_eq «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rooms names seeds
    width sampleSlopes pulseWidth αp doors a (pull i) w.point
  change (fun y => terminalTensorStressRead material
    ((actualFrame a i w).model w.C w.point y+
      readTensor ((actualFrame a i w).reader w.C y)
        (packetAcceleration w.main w.center w.scale y)))=originalModel i a center
  rw [frame_eq]
  simp only [cost_eq,center_eq,scale_eq,point_eq,main_eq]
  have exact_tensor := native_room_recipe_index (inventory_target_size «D» h₇)
    names innerData fraction (pull i) (fun y : Model => center+(terminalWidth:ℝ) • y)
    (fun y => recipeCarriedAxes sampleInitialGraph (seeds.original a) (sampleStage (bCount+1)) originalCarry
      ((pull i) (center+(terminalWidth:ℝ) • y)))
    originalPulse (terminalFourierChartData sampleFourierTable (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun v => originalSplit ((pull i) v)) strength center terminalWidth
  have exact_read := congrArg
    (fun F : Model→HeldShapeTensor n qFrame => fun y => terminalTensorStressRead material (F y)) exact_tensor
  simpa only [nativeRoomOriginalModel,inventoryGraphCoordinates_index «D» h₇] using exact_read

section GroupedRawMarkTest

local notation "GroupedRawChart" =>
  (Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ)

open CriticalEmbedding.SignedPencils.P03 in
private theorem native_grouped_raw_mark_test :
    ∃ e : Parameter ≃L[ℝ] GroupedRawChart,
      (∀ (p : Parameter) (l : OldLine n),
        originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((SliceCoordinates.sprayLabel n).symm l)) ∧
      (∀ (Good : GroupedRawChart → Prop) (r : ℝ),
        (∀ᵐ x : GroupedRawChart, x ∈ Metric.closedBall (0 : GroupedRawChart) r → Good x) →
        ∀ᵐ p : Parameter, e p ∈ Metric.closedBall (0 : GroupedRawChart) r → Good (e p)) ∧
      ∀ (r : ℝ), 0 < r → ∀ U : Set Parameter, IsOpen U → (0 : Parameter) ∈ U →
        ∃ W : Set Parameter, IsOpen W ∧ (0 : Parameter) ∈ W ∧
          ∀ p ∈ W, p ∈ U ∧ e p ∈ Metric.ball (0 : GroupedRawChart) r := by
  classical
  let re := (LinearEquiv.piCongrLeft' ℝ
    (fun _ : Fin (4*n) => FourEnergy →L[ℝ] Amb) (SliceCoordinates.sprayLabel n)).toContinuousLinearEquiv
  let d := materialRawDecode (n:=n)
  let g := originalSprayRawDecode (OldLine n) (2*n-1)
  let e : Parameter ≃L[ℝ] GroupedRawChart := (d.trans re).trans g.symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro p l
    calc
      g (e p) l = (re (d p)) l := congrFun (g.apply_symm_apply (re (d p))) l
      _ = d p ((SliceCoordinates.sprayLabel n).symm l) := rfl
  · intro Good r hGood
    letI : Measure.IsAddHaarMeasure ((volume : Measure Parameter).map e) :=
      e.isAddHaarMeasure_map _
    have nonsing : QuasiMeasurePreserving e
        (volume : Measure Parameter) (volume : Measure GroupedRawChart) :=
      ⟨e.continuous.measurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
    exact nonsing.ae hGood
  · intro r hr U hU h0
    refine ⟨U ∩ e ⁻¹' Metric.ball (0 : GroupedRawChart) r, hU.inter (Metric.isOpen_ball.preimage e.continuous),
      ⟨h0, ?_⟩, fun _ hp => hp⟩
    change e 0 ∈ Metric.ball (0 : GroupedRawChart) r
    rw [map_zero]
    exact Metric.mem_ball_self hr

#print axioms native_grouped_raw_mark_test

end GroupedRawMarkTest

/-- A smooth pulse map fixes a neighborhood of the closed physical interval. -/
private theorem grouped_smooth_pulse_clock {lo hi : ℝ} (hband : lo ≤ hi)
    (J : Set ℝ) (openJ : IsOpen J) (band : Set.Icc lo hi ⊆ J) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ J) ∧
      ∃ I : Set ℝ, IsOpen I ∧ Set.Icc lo hi ⊆ I ∧ Set.EqOn θ id I := by
  obtain ⟨d, hd, inside⟩ :=
    (show IsCompact (Set.Icc lo hi) from isCompact_Icc).exists_cthickening_subset_open openJ band
  let c : ℝ := (lo+hi)/2
  let w : ℝ := (hi-lo)/2
  have hw : 0 ≤ w := by change 0 ≤ (hi-lo)/2; linarith only [hband]
  let b : ContDiffBump c :=
    ⟨w+d/3, w+2*d/3, by linarith only [hw,hd], by linarith only [hd]⟩
  let θ : ℝ → ℝ := fun t => c+b t*(t-c)
  have smooth : ContDiff ℝ ∞ θ :=
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have bound (t : ℝ) : |θ t-c| ≤ w+2*d/3 := by
    by_cases h : _root_.dist t c < b.rOut
    · have h' : |t-c| ≤ w+2*d/3 := by
        change |t-c| ≤ b.rOut
        simpa only [Real.dist_eq] using h.le
      have eq : θ t-c = b t*(t-c) := by change c+b t*(t-c)-c = _; ring
      rw [eq, abs_mul, abs_of_nonneg (b.nonneg' t)]
      calc
        b t * |t-c| ≤ 1 * |t-c| := mul_le_mul_of_nonneg_right b.le_one (abs_nonneg _)
        _ ≤ w+2*d/3 := by simpa only [one_mul] using h'
    · have z := b.zero_of_le_dist (le_of_not_gt h)
      change |c+b t*(t-c)-c| ≤ w+2*d/3
      simp only [z,zero_mul,add_zero,sub_self,abs_zero]
      linarith only [hw,hd]
  have into (t : ℝ) : θ t ∈ J := by
    apply inside
    obtain ⟨low,high⟩ := abs_le.mp (bound t)
    change -((hi-lo)/2+2*d/3) ≤ θ t-(lo+hi)/2 at low
    change θ t-(lo+hi)/2 ≤ (hi-lo)/2+2*d/3 at high
    by_cases left : θ t < lo
    · apply Metric.mem_cthickening_of_dist_le (θ t) lo d (Set.Icc lo hi) ⟨le_rfl,hband⟩
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr left.le)]
      linarith only [low,hd]
    by_cases right : hi < θ t
    · apply Metric.mem_cthickening_of_dist_le (θ t) hi d (Set.Icc lo hi) ⟨hband,le_rfl⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr right.le)]
      linarith only [high,hd]
    · exact Metric.mem_cthickening_of_dist_le (θ t) (θ t) d (Set.Icc lo hi)
        ⟨le_of_not_gt left,le_of_not_gt right⟩ (by simpa only [dist_self] using hd.le)
  refine ⟨θ,smooth,into,Metric.ball c b.rIn,Metric.isOpen_ball,?_,?_⟩
  · intro t ht
    change _root_.dist t c < w+d/3
    rw [Real.dist_eq,abs_lt]
    change -((hi-lo)/2+d/3) < t-(lo+hi)/2 ∧ t-(lo+hi)/2 < (hi-lo)/2+d/3
    constructor <;> linarith only [ht.1,ht.2,hd]
  · intro t ht
    have one : b t = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
    change c+b t*(t-c) = t
    rw [one,one_mul]
    abel

#print axioms grouped_smooth_pulse_clock

/-- Extend the selected field while preserving a neighborhood of its physical pulses. -/
private theorem funded_global_pulse_material (B₀ : M × ℝ → Arr) {V : Set (M × ℝ)}
    (opened : IsOpen V) (slab : (Set.univ : Set M) ×ˢ Set.Icc lowerₚ upperₚ ⊆ V)
    (smoothB : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₀ V)
    (normal : ∀ y∈V, ∀ l, (∀ v,energyColumnOperator (B₀ y l) v ∈ Nrm y.1) ∧ ‖B₀ y l‖=1) :
    ∃ (Bg : M × ℝ → Arr) (J : Set ℝ), IsOpen J ∧ Set.Icc lowerₚ upperₚ ⊆ J ∧
      Set.EqOn Bg B₀ ((Set.univ : Set M) ×ˢ J) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
      let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
      (∀ l,ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A l)) ∧
      (∀ y l v,A l y v ∈ Nrm y.1) ∧
      (∀ y l,seedColumnEnergy (A l y)=(1:ℝ)^2) ∧
      (∀ q y l v,referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M)
        radius₁ radius₁ A q y l v ∈ Nrm y.1) := by
  obtain ⟨U,J,_,openJ,allU,band,tube⟩ :=
    generalized_tube_lemma (show IsCompact (Set.univ : Set M) from isCompact_univ)
      (show IsCompact (Set.Icc lowerₚ upperₚ) from isCompact_Icc) opened slab
  obtain ⟨clock,clockReg,into,O,openO,bandO,idO⟩ :=
    grouped_smooth_pulse_clock orderₚ J openJ band
  let φ : M × ℝ → M × ℝ := fun y => (y.1,clock y.2)
  have hφ : ContMDiff IS IS ∞ φ :=
    contMDiff_fst.prodMk (clockReg.contMDiff.comp contMDiff_snd)
  have inV (y : M × ℝ) : φ y ∈ V := tube ⟨allU (Set.mem_univ y.1),into y.2⟩
  let Bg : M × ℝ → Arr := B₀ ∘ φ
  have regB : ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg := smoothB.comp_contMDiff hφ inV
  have sameB : Set.EqOn Bg B₀ ((Set.univ : Set M) ×ˢ O) := by
    rintro ⟨x,t⟩ ht
    change B₀ (x,clock t) = B₀ (x,t)
    rw [show clock t = t from idO ht.2]
  let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
  have hA (l : OldLine n) : ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A l) :=
    energyColumnOperator.contDiff.contMDiff.comp ((contMDiff_pi_module_iff.mp regB) l)
  have hn (y : M × ℝ) (l : OldLine n) (v : FourEnergy) : A l y v ∈ Nrm y.1 :=
    (normal (φ y) (inV y) l).1 v
  have he (y : M × ℝ) (l : OldLine n) : seedColumnEnergy (A l y)=(1:ℝ)^2 := by
    have eq := energyColumn_norm_sq ((A l y).toLinearMap)
    change ‖SliceCoordinates.columnCoordinates (A l y)‖^2=seedColumnEnergy (A l y) at eq
    rw [show SliceCoordinates.columnCoordinates (A l y)=B₀ (φ y) l from coordinates_operator _,
      (normal (φ y) (inV y) l).2] at eq
    exact eq.symm
  refine ⟨Bg,O,openO,bandO,sameB,regB,hA,hn,he,?_⟩
  intro q y l v
  have value : referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M)
      radius₁ radius₁ A q y l v =
      referenceNormalSphereSpray (I:=IM) f (Prod.fst : M × ℝ → M)
        (radius₁ l) (radius₁ l) (A l) (q l) 1 y v := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
  rw [value]
  exact referenceNormalSphereSpray_normal (I:=IM) f (Prod.fst : M × ℝ → M)
    (radius₁ l) (radius₁ l) (A l) (q l) 1 y (hn y l) v

#print axioms funded_global_pulse_material

/-- Read the same complete material column after reindexing its raw parameters. -/
private theorem native_room_reindexed_spray_column
    (Bg : M × ℝ → Arr)
    (sameB : Set.EqOn Bg B ((Set.univ : Set M) ×ˢ Set.Icc lowerₚ upperₚ))
    (p : PaidMark n M lowerₚ upperₚ) (l : OldLine n) :
    let rd := materialRawDecode (n:=n) q
    let pt : M × ℝ := (p.1,(p.2.2:ℝ))
    let tm := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 p.2.2
    let col := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray rd tm l p.1
    (Nrm p.1).subtypeL.comp col = referenceNormalSprayGlobalFamily (I:=IM) f
      (Prod.fst : M × ℝ → M) radius₁ (fun _ _ => (1:ℝ))
      (fun j s => energyColumnOperator (Bg s j)) (fun j => rd ((SliceCoordinates.sprayLabel n).symm j)) pt l := by
  intro rd pt tm col
  have baseAt : Bg (p.1,(p.2.2:ℝ))=B (p.1,(p.2.2:ℝ)) := sameB ⟨Set.mem_univ _,p.2.2.property⟩
  have slowAt : SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ (tm p.1) = p.2.2 :=
    sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 p.2.2
  have agrees (v : FourEnergy) :
      frameSpray (f:=f) radius₁ B rd (p.1,p.2.2) ((SliceCoordinates.sprayLabel n).symm l) v =
        (col v : Amb) := by
    rw [← slowAt]
    rfl
  have read : frameSpray (f:=f) radius₁ B rd (p.1,p.2.2) ((SliceCoordinates.sprayLabel n).symm l) =
      referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M) radius₁
        (fun _ _ => (1:ℝ)) (fun j s => energyColumnOperator (Bg s j))
        (fun j => rd ((SliceCoordinates.sprayLabel n).symm j)) pt l := by
    simp only [pt,frameSpray,referenceNormalSprayGlobalFamily,referenceNormalSphereSpray,
      referenceNormalSphereTangent,supportedCoefficientTangent,(SliceCoordinates.sprayLabel n).apply_symm_apply,baseAt]
  apply ContinuousLinearMap.ext
  intro v
  exact (agrees v).symm.trans (congrArg (fun K : FourEnergy →L[ℝ] Amb => K v) read)

#print axioms native_room_reindexed_spray_column

include spray in
/-- The original sphere field itself supplies the zero-parameter election seed. -/
private theorem native_zero_slice_supplies_grouped_seed
    (p : PaidMark n M lowerₚ upperₚ) :
    let A := fun l : OldLine n => energyColumnOperator (B (p.1,(p.2.2:ℝ)) l)
    ∃ hB : ∀ l v, A l v ∈ Nrm p.1,
      (∀ l, 3 ≤ Module.finrank ℝ (((A l).codRestrict _ (hB l)).toLinearMap.range)) ∧
      Function.Surjective ((originalFourierResidual «D» raw z sf ds p.1
        (fun l => ((A l).codRestrict _ (hB l)).toLinearMap) p.2.1).domRestrict
          (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p).ker) := by
  rcases p with ⟨x,angles,pul⟩
  intro A
  let tm := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 pul
  let ys : M × Time := (x,tm x)
  let v : (M × Time) × Torus (n/20) := (ys,angles)
  let Ek := fun l : OldLine n => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B spray (0:Raw) tm l x
  obtain ⟨_,zeroAt,_,rad,hRad,good⟩ := spray.choose_spec
  have at0 := good (0:Raw) (by simpa only [Metric.mem_ball,dist_self] using hRad) v
  have rawRead (l : OldLine n) : (Nrm x).subtypeL.comp (Ek l) = A l := by
    apply ContinuousLinearMap.ext
    intro u
    have z0 := congrArg (fun K : FourEnergy →L[ℝ] Amb => K u) (zeroAt ys ((SliceCoordinates.sprayLabel n).symm l))
    refine z0.trans ?_
    simp only [ys,tm,A,Equiv.apply_symm_apply,sprayPulse_physicalPulseCoordinate]
  have hn (l : OldLine n) (u : FourEnergy) : A l u ∈ Nrm x := by
    rw [←rawRead l]
    exact (Ek l u).property
  have colEq (l : OldLine n) : (A l).codRestrict (Nrm x) (hn l) = Ek l := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    exact (congrArg (fun K : FourEnergy→L[ℝ]Amb => K u) (rawRead l)).symm
  refine ⟨hn,?_,?_⟩
  · intro l
    rw [colEq l]
    exact at0.1 ((SliceCoordinates.sprayLabel n).symm l)
  · have pm : SliceCoordinates.sprayMark orderₚ v = ((x,angles,pul) : PaidMark n M lowerₚ upperₚ) :=
      Prod.ext rfl (Prod.ext rfl (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 pul))
    have cm : Function.Surjective (frameCompression «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) radius₁ B (0:Raw) (x,angles,pul)) := by
      have carryMark := congrArg (fun mark : PaidMark n M lowerₚ upperₚ =>
        Function.Surjective (frameCompression «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) radius₁ B (0:Raw) mark)) pm
      exact carryMark.mp at0.2.1
    simp only [colEq]
    have ident := electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 radius₁ B spray (0:Raw) (fun _ : M => pul) x angles
    change Function.Surjective ((originalFourierResidual «D» raw z sf ds x
      (fun l => (Ek l).toLinearMap) angles).domRestrict
        (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,angles,pul)).ker)
    rw [ident]
    exact cm

#print axioms native_zero_slice_supplies_grouped_seed

include spray in
/-- Extend the selected physical field while retaining its rank and original held kernel. -/
theorem exists_global_physical_pulse_model {V : Set (M × ℝ)}
    (opened : IsOpen V) (slab : (Set.univ : Set M) ×ˢ Set.Icc lowerₚ upperₚ ⊆ V)
    (smoothB : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V, ∀ l, (∀ v,energyColumnOperator (B y l) v ∈ Nrm y.1) ∧ ‖B y l‖=1) :
    ∃ (Bg : M × ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Set.Icc lowerₚ upperₚ ⊆ O ∧
      Set.EqOn Bg B ((Set.univ : Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
      (∀ y l,‖Bg y l‖=1) ∧
      let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
      ∃ hnA : ∀ y l v,A l y v ∈ Nrm y.1,
        (∀ l,ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A l)) ∧
        (∀ y l,(∑ k : Fin 4, ‖A l y (EuclideanSpace.single k 1)‖^2)=(1:ℝ)^2) ∧
        (∀ q y l v,referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M)
          radius₁ radius₁ A q y l v ∈ Nrm y.1) ∧
        (∀ y : M × ℝ,y.2∈Set.Icc lowerₚ upperₚ → ∀ l,
          3≤Module.finrank ℝ (((A l y).codRestrict (Nrm y.1) (hnA y l)).toLinearMap.range)) ∧
        ∀ p : PaidMark n M lowerₚ upperₚ,
          let y : M × ℝ := (p.1,(p.2.2:ℝ))
          Function.Surjective ((originalFourierResidual «D» raw z sf ds p.1
            (fun l => ((A l y).codRestrict (Nrm p.1) (hnA y l)).toLinearMap) p.2.1).domRestrict
              (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p).ker) := by
  obtain ⟨Bg,O,hO,bandO,agree,regB,hA,hnA,he,hΩ⟩ :=
    funded_global_pulse_material (f:=f) B opened slab smoothB normal
  let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
  have unitRaw (y : M × ℝ) (l : OldLine n) : ‖Bg y l‖=1 := by
    have eq := energyColumn_norm_sq ((A l y).toLinearMap)
    change ‖SliceCoordinates.columnCoordinates (A l y)‖^2=seedColumnEnergy (A l y) at eq
    rw [show SliceCoordinates.columnCoordinates (A l y)=Bg y l from coordinates_operator _,he y l] at eq
    exact (Real.sqrt_sq (norm_nonneg (Bg y l))).symm.trans
      ((congrArg Real.sqrt eq).trans (Real.sqrt_sq (by norm_num : (0:ℝ)≤1)))
  have atMark (p : PaidMark n M lowerₚ upperₚ) :
      let Z := fun l : OldLine n => energyColumnOperator (Bg (p.1,(p.2.2:ℝ)) l)
      ∃ hZ : ∀ l v,Z l v ∈ Nrm p.1,
        (∀ l,3≤Module.finrank ℝ (((Z l).codRestrict _ (hZ l)).toLinearMap.range)) ∧
        Function.Surjective ((originalFourierResidual «D» raw z sf ds p.1
          (fun l => ((Z l).codRestrict _ (hZ l)).toLinearMap) p.2.1).domRestrict
            (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p).ker) := by
    have hpoint : Bg (p.1,(p.2.2:ℝ))=B (p.1,(p.2.2:ℝ)) :=
      agree ⟨Set.mem_univ p.1,bandO p.2.2.property⟩
    rw [hpoint]
    exact native_zero_slice_supplies_grouped_seed (spray:=spray) p
  refine ⟨Bg,O,hO,bandO,agree,regB,unitRaw,hnA,hA,he,hΩ,?_,?_⟩
  · intro y hy l
    let p : PaidMark n M lowerₚ upperₚ := (y.1,(0:Torus (n/20)),⟨y.2,hy⟩)
    obtain ⟨_,rank,_⟩ := atMark p
    exact rank l
  · intro p
    obtain ⟨_,_,onto⟩ := atMark p
    exact onto

#print axioms exists_global_physical_pulse_model

private def native_room_marked_operator
    (mk : PaidMark n M lowerₚ upperₚ)
    (ord : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bas : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm mk.1)
    {c : M} (hx : mk.1 ∈ (extChartAt IM c).source) : Shape :=
  let heldRows := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mk
  let col := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
    (materialRawDecode (n:=n) q) (fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2)
  let weakRows := originalFourierResidual «D» raw z sf ds mk.1
    (fun l => (col l mk.1).toLinearMap) mk.2.1
  (EuclideanSpace.equiv (Fin qFrame) ℝ).symm.toContinuousLinearMap.comp
    (((completePacketOperator ord bas heldRows weakRows).comp
      (originalChartTensorEquiv material hx).symm.toLinearMap).toContinuousLinearMap)

local notation:max "fullMarkRead" mk:arg ord:arg bas:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (spray:=spray) (q:=q) material mk ord bas hx

include hh b rawSmooth in
/-- The full model is read at its actual physical mark. An output isometry
changes only its complete order and normal basis, for every stress input. -/
private theorem native_funded_model_on_material_mark
    (a c : M) (center : Model) (start : Local)
    (invEq : (pull (rooms.chart a)) = ((extChartAt IM c).symm : Model→M))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (hs : 1 ≤ strength)
    (ranged : ∀ h,Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h,tsupport (d h) ⊆ interior {x | χ h x=1}) :
    let i := rooms.chart a
    let w₀ := sampleFundedWindow i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    ∀ y (hy : w.point y ∈ (extChartAt IM c).target),
      let x := (extChartAt IM c).symm (w.point y)
      let hx := (extChartAt IM c).map_target hy
      let mk : PaidMark n M lowerₚ upperₚ := (x,
        physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) terminalWidth x,speed x)
      let actual := terminalModelShape material w (actualFrame a i w) y
      actual = fullMarkRead mk names (seeds.basis a x) hx ∧
      ∀ (ord : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
        (bas : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
        ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
          Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual = fullMarkRead mk ord bas hx ∧
          Uout=CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
            names ord (Nrm x) (seeds.basis a x) bas := by
  intro i w₀ V w y hy x hx mk actual
  have exactModel := native_room_full_model (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place)
    (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) material i a center start V V
  have packetStressValues := elected_packet_tensor_original
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth)
    (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=sampleSlopes) (rp:=pulseWidth) (up:=αp)
    (gap:=doors) (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
    (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (rotation:=materialRawDecode (n:=n) q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    material rawSmooth solved.2.1 hs ranged marked b c center terminalWidth y hy
  have firstRead : actual = fullMarkRead mk names (seeds.basis a x) hx := by
    dsimp only [actual]
    rw [exactModel]
    apply ContinuousLinearMap.ext
    intro σ₀
    apply (EuclideanSpace.equiv (Fin qFrame) ℝ).injective
    funext k
    simpa only [nativeRoomOriginalModel,native_room_marked_operator,invEq] using packetStressValues σ₀ k
  refine ⟨firstRead,?_⟩
  intro ord bas
  obtain ⟨Uout,hU,hName⟩ := CriticalEmbedding.Installation.TerminalSampledShape.native_complete_packet_output_isometry
    (V:=Old x) names ord (Nrm x) (seeds.basis a x) bas
  refine ⟨Uout,?_,hName⟩
  rw [firstRead]
  apply ContinuousLinearMap.ext
  intro σ₀
  dsimp only [native_room_marked_operator,ContinuousLinearMap.comp_apply]
  exact hU _ _ ((originalChartTensorEquiv material hx).symm σ₀)

#print axioms native_room_recipe_index
#print axioms native_room_full_model
#print axioms native_funded_model_on_material_mark

section GroupedPacketCoreFamily

open CriticalEmbedding.SignedPencils.P03

local notation:max "coreCols" Bg:arg =>
  (fun (l : OldLine n) (s₀ : M × ℝ) => energyColumnOperator (Bg s₀ l))
local notation "CoreMark" => HeldChartMark Model (n/20)

variable {GReg GLab GDon GCopy GS GF : Type*} [Fintype GLab] [Fintype GDon] [Fintype GCopy]
  [NormedAddCommGroup GS] [InnerProductSpace ℝ GS] [FiniteDimensional ℝ GS]
  [NormedAddCommGroup GF] [InnerProductSpace ℝ GF] [FiniteDimensional ℝ GF]
  {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}

include rawSmooth in
/-- The same smooth open chart field represents the entire selected material operator. -/
private theorem native_room_nominal_packet_family
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (Bg : M × ℝ → Arr) (sameB : EqOn Bg B ((univ : Set M) ×ˢ Icc lowerₚ upperₚ))
    (hΩ : ∀ a y l v, referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
      (coreCols Bg) a y l v ∈ Nrm y.1)
    (hA : ∀ l, ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ ((coreCols Bg) l))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hd : ∀ l, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (qG : Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ)
    (decode : ∀ l, originalSprayRawDecode (OldLine n) (2*n-1) qG l =
      materialRawDecode (n:=n) q ((SliceCoordinates.sprayLabel n).symm l))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i v, ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ v)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (selected : ∀ i a, a∈T.K i → nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab)
      (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i (primal i)
      (nativeFrameFourierRead z f radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i)
        0 (0,qG,a)) a) :
    ∃ nominal : T.ids → CoreMark → Shape,
      (∀ i, ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
      (∀ i a, a∈T.K i → Surjective (nominal i a)) ∧
      ∀ i a (ha : a∈T.smoothDomain i) (_hp : a.2.2∈Icc lowerₚ upperₚ), nominal i a =
        fullMarkRead (T.decode i a) (ord i) (frame i (T.decode i a).1)
          ((extChartAt IM (T.center i:M)).map_target ha.2) := by
  classical
  choose Ji coord using fun i : T.ids =>
    native_room_fixed_stress_coordinates (b:=b) material (T.center i:M)
  have pieces (i : T.ids) :=
    CriticalEmbedding.Installation.GroupedTerminalMarkAtlas.grouped_full_packet_core_open
      (z:=z) (m:=m) (δ:=δ) (C:=C) (lo:=lowerₚ) (hi:=upperₚ) (ε:=ε)
      (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      «D» raw b ρ sf θ d ds code (Ji i) f T H₀ i radius₁ radius₁ (coreCols Bg) hΩ
      (frame i) (hframe i) hf hi (fun _ _ => zero_lt_one) (fun _ => contMDiff_const)
      (fun _ => contMDiff_const) hA rawSmooth hd hsf hds solved.2.1 qG (ord i)
      (primal i) (terms i) (selected i)
  choose nominal regular onto valAt using pieces
  refine ⟨nominal,regular,onto,?_⟩
  intro i a ha hpulse
  let p := T.decode i a
  let x := p.1
  let hx : x∈(extChartAt IM (T.center i:M)).source := (extChartAt IM (T.center i:M)).map_target ha.2
  let pt : M × ℝ := (x,(p.2.2:ℝ))
  let t₀ := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 p.2.2
  let actual := fun l : OldLine n => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B spray (materialRawDecode (n:=n) q) t₀ l x
  let g := originalSprayRawDecode (OldLine n) (2*n-1) qG
  let col := fun l : OldLine n => ((referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst
    radius₁ radius₁ (coreCols Bg) g pt l).codRestrict _ (hΩ _ _ _)).toLinearMap
  have rawAt : g = fun l => materialRawDecode (n:=n) q ((SliceCoordinates.sprayLabel n).symm l) := funext decode
  have colAt : col = fun l => (actual l).toLinearMap := by
    funext l
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have paid := native_room_reindexed_spray_column («D»:=«D») (raw:=raw) (z:=z)
      (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C)
      (code:=code) (B:=B) (spray:=spray) (q:=q) Bg sameB p l
    have same : (Nrm x).subtypeL.comp (actual l) =
        referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁ (coreCols Bg) g pt l := by
      rw [rawAt]
      exact paid
    exact (congrArg (fun K : FourEnergy →L[ℝ] Amb => K v) same).symm
  apply ContinuousLinearMap.ext
  intro σ
  apply (EuclideanSpace.equiv (Fin qFrame) ℝ).injective
  funext k
  have slot := valAt i a ha hpulse σ k
  change nominal i a σ k = completePacketOperator (ord i) (frame i x)
    (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p)
    (originalFourierResidual «D» raw z sf ds x col p.2.1)
    (originalStressFrame b (T.center i:M) x hx (Ji i σ)) k at slot
  rw [colAt,coord i x hx σ] at slot
  exact slot

#print axioms native_room_nominal_packet_family

section CommonBufferedParameter

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P04
local notation "GBChart" => Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ
local notation:max "GBaccepted" T:arg i:arg pr:arg G₀:arg a:arg =>
  nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i pr G₀ a
local notation:max "GBread" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) material mk nm fr hx
local notation:max "GBunits" B₁:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B₁

include rawSmooth in
/-- The actual parameter of the buffered Gaussian election also reads the full
smooth packet on the open mark charts of the selected sectors. -/
theorem BufferedGaussianProgram.exists_grouped_nominal_open
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : sampleRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (Equatorial.nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((SliceCoordinates.sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball (0 : GBChart) r ∧
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∃ nominal : T.ids → CoreMark → Shape,
            (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
            (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
            ∀ i a (ha : a∈T.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
              nominal i a = GBread B₁ sp p (T.decode i a) (ord i)
                (frame i (T.decode i a).1) ((extChartAt IM (T.center i:M)).map_target ha.2)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap := by
  classical
  obtain ⟨E,V,B₁,op,slab,sm,normB,cmp,sp,pick⟩ := program
  obtain ⟨Bg,O,hO,band,agree,reg,unitB,hnA,hA,energy,hΩ,rank,seedAt⟩ :=
    exists_global_physical_pulse_model (spray:=sp) op slab sm normB
  have sameSlab : EqOn Bg B₁ ((univ:Set M) ×ˢ Icc lowerₚ upperₚ) :=
    fun y hy => agree ⟨hy.1,band hy.2⟩
  have hd : 6400*(2048+1)≤n := (le_max_left _ _).trans hlarge
  have hcore := native_finite_exact_registered_rotation
    (N:=2*n-1) (L:=(2*n-1)-n)
    (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf rawSmooth f radius₁ radius₁
    (coreCols Bg) hnA hΩ 27206 (by norm_num) ((le_max_right _ _).trans hlarge)
    (funded_direction_fee_bound pos) (by omega) (by omega) sw choices K₀ O₀ dw sites T H₀ primal terms
    hf imm (fun _ _ => zero_lt_one) (fun _ => contMDiff_const) (fun _ => contMDiff_const) hA energy frame hframe
    (fun _ _ _ _ => rfl)
    (fun i a _ => rank (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => seedAt (T.decode i a))
  obtain ⟨r,hr,selectedAE⟩ := hcore
  obtain ⟨e,decode,pullAE,shrink⟩ := native_grouped_raw_mark_test (n:=n)
  refine ⟨E,V,B₁,op,slab,sm,normB,cmp,sp,Bg,O,hO,band,agree,reg,unitB,hnA,hΩ,e,decode,r,hr,?_⟩
  intro extra extraAE U hU origin
  obtain ⟨W,hW,zW,inside⟩ := shrink r hr U hU origin
  have both := extraAE.and (pullAE _ r selectedAE)
  obtain ⟨q₀,hq₀,p,hp,passes,dFields⟩ := pick _ both W hW zW
  have selected := passes.2 (Metric.ball_subset_closedBall ((inside p hp).2))
  obtain ⟨nom,regularNom,ontoNom,actualNom⟩ :=
    native_room_nominal_packet_family (B:=B₁) (spray:=sp) (q:=p) (material:=material)
      (rawSmooth:=rawSmooth) T H₀ Bg sameSlab hΩ hA hf imm sites.layout.donor_smooth hsf hds
      solved (e p) (decode p) ord frame hframe primal terms selected.1
  exact ⟨q₀,(inside q₀ hq₀).1,p,(inside p hp).1,passes.1,(inside p hp).2,
    selected.1,selected.2,⟨nom,regularNom,ontoNom,actualNom⟩,dFields⟩

include rawSmooth in
/-- The actual parameter of the buffered Gaussian election also reads the full
smooth packet on each selected compact sector. -/
theorem BufferedGaussianProgram.exists_grouped_nominal
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : sampleRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (Equatorial.nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((SliceCoordinates.sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball (0 : GBChart) r ∧
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∃ nominal : T.ids → CoreMark → Shape,
            (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.K i)) ∧
            (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
            ∀ i a (ha : a∈T.K i),nominal i a =
              GBread B₁ sp p (T.decode i a) (ord i) (frame i (T.decode i a).1) (T.K_point i a ha).1) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap := by
  obtain ⟨E,V,B₁,op,slab,smB,normal,cmp,sp,Bg,O,opO,band,sameB,regB,units,member,hΩ,e,decode,r,hr,pick⟩ :=
    BufferedGaussianProgram.exists_grouped_nominal_open
      (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      (material:=material) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      T H₀ primal terms ord frame hframe hf imm hsf hds solved program
  refine ⟨E,V,B₁,op,slab,smB,normal,cmp,sp,Bg,O,opO,band,sameB,regB,units,member,hΩ,e,decode,r,hr,?_⟩
  intro extra extraAE W hW origin
  obtain ⟨q₀,hq₀,p,hp,passes,inside,allK,covered,elected,dFields⟩ := pick extra extraAE W hW origin
  obtain ⟨nom,reg,onto,atPulse⟩ := elected
  exact ⟨q₀,hq₀,p,hp,passes,inside,allK,covered,
    ⟨nom,fun i => (reg i).mono (T.K_subset_smoothDomain i),onto,
      fun i a ha => atPulse i a (T.K_subset_smoothDomain i ha) (T.K_pulse i a ha)⟩,dFields⟩

#print axioms BufferedGaussianProgram.exists_grouped_nominal
#print axioms BufferedGaussianProgram.exists_grouped_nominal_open

include rawSmooth in
private theorem native_grouped_frozen_covector
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    (nm : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bs : ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : CoreMark → Shape) (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i))
    (read : ∀ a (ha : a∈T.smoothDomain i) (_ : a.2.2∈Icc lowerₚ upperₚ),
      nom a=fullMarkRead (T.decode i a) nm (bs (T.decode i a).1)
        ((extChartAt IM (T.center i:M)).map_target ha.2))
    (key : CoreMark) (hk : key∈T.K i) (e : Fin qFrame→ℝ) (Q₀ : Str) (v₀ : Model) :
    let c := (T.center i : M)
    let mark₀ := T.decode i key
    let x := mark₀.1
    let hx := (T.K_point i key hk).1
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1
    let ins : Model →L[ℝ] CoreMark := (0 : Model →L[ℝ] Model).prod (β.prod 0)
    let fast := (fderiv ℝ nom key).comp ins
    let col := fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁
      B spray (materialRawDecode (n:=n) q) (fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 mark₀.2.2) l x
    chartOutputCovector e (fast v₀ Q₀) =
      physicalFastCovector «D» raw z sf d ds δ C code x ((originalChartTensorEquiv material hx).symm Q₀)
        mark₀.2.1 col nm (bs x) e ((chart_tangent_equiv hx).choose.symm v₀) := by
  intro c mark₀ x hx β ins fast col
  let ω := β v₀
  let curve (t : ℝ) : CoreMark := (key.1,key.2.1 + t • ω,key.2.2)
  have zero : curve 0=key := by simp [curve]
  have angleD : HasDerivAt (fun t : ℝ => key.2.1+t • ω) ω 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const ω).const_add key.2.1
  have step : HasDerivAt curve (ins v₀) 0 := by
    simpa only [curve,ins,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply] using
      (hasDerivAt_const (0:ℝ) key.1).prodMk (angleD.prodMk (hasDerivAt_const (0:ℝ) key.2.2))
  have openAt := (T.smoothDomain_open i).mem_nhds (T.K_subset_smoothDomain i hk)
  have dn : HasFDerivAt nom (fderiv ℝ nom key) (curve 0) := by
    rw [zero]
    exact ((sm.contDiffAt openAt).differentiableAt (by simp)).hasFDerivAt
  let scalar := (chartOutputCovector e).comp (ContinuousLinearMap.apply ℝ (CriticalEmbedding.E qFrame) Q₀)
  have observed := scalar.hasFDerivAt.comp_hasDerivAt 0 (dn.comp_hasDerivAt 0 step)
  have rates : ω=mvfderiv IM (masterSlowMap (fundedTorusAxis n) raw) x ((chart_tangent_equiv hx).choose.symm v₀) := by
    change fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1 v₀=_
    rw [←(T.K_point i key hk).2.1]
    exact masterSpeed_in_chart «D» raw rawSmooth c x hx v₀
  have phys := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code rawSmooth
    orderₚ x mark₀.2.2 ((chart_tangent_equiv hx).choose.symm v₀) mark₀.2.1
    ((originalChartTensorEquiv material hx).symm Q₀) col nm (bs x) e
  apply observed.unique
  apply phys.congr_of_eventuallyEq
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), curve t∈T.smoothDomain i :=
    step.continuousAt (by rw [zero]; exact openAt)
  filter_upwards [hnear] with t ht
  have ang : (T.decode i (curve t)).2.1 = torusLine mark₀.2.1 ω t :=
    funext fun l => Real.Angle.coe_add _ _
  change chartOutputCovector e (nom (curve t) Q₀)=_
  rw [read (curve t) ht (T.K_pulse i key hk),chartOutputCovector_apply]
  change (∑ h, e h * completePacketOperator nm (bs x)
    (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
      (x,(T.decode i (curve t)).2.1,mark₀.2.2))
    (originalFourierResidual «D» raw z sf ds x (fun l => (col l).toLinearMap) (T.decode i (curve t)).2.1)
    ((originalChartTensorEquiv material hx).symm Q₀) h)=_
  rw [ang,rates] <;> rfl

section EarlyStructuredTarget
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.SignedPencils SignedPencilScratch Module GlobalEmbedding.Upgrade
open scoped Matrix.Norms.Elementwise
local notation "LocalChart" => Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))
local notation "Cov" => Model →L[ℝ] ℝ
variable {μg : ((CriticalEmbedding.E n) × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × (Icc (0:ℝ) 1)) × (Torus (n/20)))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ((materialPulseInterval 4).2.1.le) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B μg}
  {q₀ : ((Fin (Module.finrank ℝ (((Fin (4*n)) → FourEnergy →L[ℝ] (ReferenceAmbient n)))) → ℝ))} {a₀ : ((CriticalEmbedding.E n) × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha₀ : (q₀,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv (𝓘(ℝ,(CriticalEmbedding.E n))) 𝓘(ℝ,(ReferenceAmbient n)) f x)}
local notation:max "siteG" p:arg a:arg => (a,(P.rawRead (p,a)).2)
local notation:max "cmpG" p:arg a:arg ha:arg => P.cubicCompression b p (siteG p a)
  (P.within_support (materialRawDecode (n:=n) p,a) ha) imm
local notation "cmp₀" => cmpG q₀ a₀ ha₀
local notation:max "regG" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation:max "formsG" s:arg => materialCubicHeld (P.cubicOperator b s)
private local instance earlyFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable {onto : Surjective ((P.cubicCompression b q₀ ((a₀,(P.rawRead (q₀,a₀)).2)) (P.within_support (materialRawDecode (n:=n) q₀,a₀) ha₀) imm))} {τg : ((P.cubicCompression b q₀ ((a₀,(P.rawRead (q₀,a₀)).2)) (P.within_support (materialRawDecode (n:=n) q₀,a₀) ha₀) imm)).ker} {plane : Submodule ℝ ((CriticalEmbedding.E n) →L[ℝ] ℝ)}
  {pivot : Fin (finrank ℝ ((CriticalEmbedding.E n) →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily ((materialCubicHeld (P.cubicOperator b ((a₀,(P.rawRead (q₀,a₀)).2))))) ((P.cubicCompression b q₀ ((a₀,(P.rawRead (q₀,a₀)).2)) (P.within_support (materialRawDecode (n:=n) q₀,a₀) ha₀) imm)) onto τg sign plane
    ((Submodule.span ℝ (Set.range (P.cubicBeta ((a₀,(P.rawRead (q₀,a₀)).2)))))) (originalMaterialPivot pivot) (P.cubicBeta ((a₀,(P.rawRead (q₀,a₀)).2)))
    (P.cubicMask ((a₀,(P.rawRead (q₀,a₀)).2))) n}
local notation "Z" => ((Parameter×LocalChart)×CubicKernelCoordinates (cmp₀).ker)
local notation "Groups" => Fin (n/(17*96))
local notation:max "Mark" w:arg => SliceCoordinates.sprayMark orderₚ (μg (w).1.2)
local notation:max "At" w:arg => siteG (w).1.1 (w).1.2
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" => (fun x => originalGaussianBasis (f:=f) imm (μg x).1.1)
local notation "TC" => (fun x => originalGaussianTangent b (μg x).1.1)
local notation:max "earlyTarget" L:arg =>
  P.continuedGaussianTarget b q₀ a₀ ha₀ imm Names NB TC (L).u (L).right (L).left
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

private theorem native_structured_by_contractions {I : Type*} [Fintype I]
    (X Fv : Fin 2 → Matrix I (Fin 96) ℝ) :
    physicalCubicTarget (columnsOfRealImag (X 0) (X 1)) (columnsOfRealImag (Fv 0) (Fv 1)) =
      cubicStructuredReading (fun ν σ => (X ν).transpose * Fv σ) := by
  symm
  apply cubicStructuredReading_physical
  rw [← contractionReadings_physical (X 0) (X 1) (Fv 0) (Fv 1)]
  apply congrArg contractionReadings
  funext ν σ
  fin_cases ν <;> fin_cases σ <;> rfl

private theorem native_gaussian_target_of_frozen_reads
    (L : P.RawSignedProgram b q₀ a₀ ha₀ imm F)
    (width : lowerₚ<upperₚ) (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) orderₚ radius₁ B) (smoothRaw : ∀ k,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw k))
    (w : Z) (hr : w∈L.region) (hw : w.1∈P.rawSource) (group : Groups)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (fr : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μg w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ t:Fibre,t≠0 → 0<gm t t)
    (coords : Module.Basis (Fin n) ℝ Model) {c : M}
    (chart : (μg w.1.2).1.1∈(extChartAt IM c).source)
    (fast : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h)
    (eval : ∀ (coeff : Fin h → ℝ) (t : Old (μg w.1.2).1.1) (v : Model),
      chartOutputCovector coeff (fast v (originalChartTensorEquiv j chart t))=
        physicalFastCovector «D» raw z sf d ds δ C code (μg w.1.2).1.1 t (μg w.1.2).2
          (materialMarkColumn (f:=f) orderₚ radius₁ B (μg w.1.2) w.1.1) names fr coeff
          ((chart_tangent_equiv chart).choose.symm v)) :
    L.terminalGroupTarget w hw group names fr j gm coords chart fast = earlyTarget L w group := by
  classical
  let mark₀ := μg w.1.2
  let hs := P.within_support (materialRawDecode (n:=n) w.1.1,w.1.2) hw
  let cot := P.cotangentReindex (At w) hs
  let left₀ (k : Fin 96) := P.gaussianLeftTensor b q₀ a₀ ha₀ imm w.1.1 w.1.2 hw (L.left group w k)
  let tang (ν : Fin 2) (i : Fin 96) := originalStressTangent mark₀.1.1 (left₀ i) (cot (L.right group w ν))
  let tangentChart := (chart_tangent_equiv chart).choose
  let v (ν : Fin 2) (i : Fin 96) := tangentChart (tang ν i)
  let Y (k : Fin 96) := originalChartTensorEquiv j chart (left₀ k)
  let e (σ : Fin 2) := P.gaussianNormalRead w.1.1 w.1.2 hw names fr (L.u group w) (L.right group w σ)
  let e₀ (σ : Fin 2) := P.gaussianNormalRead w.1.1 w.1.2 hw Names
    (NB w.1.2) (L.u group w) (L.right group w σ)
  let col := materialMarkColumn (f:=f) orderₚ radius₁ B mark₀ w.1.1
  let f₀ (σ : Fin 2) (k : Fin 96) := physicalFastCovector «D» raw z sf d ds δ C code
    mark₀.1.1 (left₀ k) mark₀.2 col Names (NB w.1.2) (e₀ σ)
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=orderₚ) radius₁ B mark₀ names fr w.1.1
  let shape := chartNamedShape j chart packet.toLinearMap
  let change := cot.trans (originalChartCotangentEquiv chart)
  let tab := fun σ => fullShapeJetTableFor j gm coords (shape,fast)
    (change (L.u group w)) (change (L.right group w σ)) Y
  obtain ⟨_,_,_,_,_,onto₁,right_in,_⟩ := L.physical w hr
  have tabRead (σ : Fin 2) := P.gaussian_full_shape_tables b width spray w.1.1 w.1.2 hw imm onto₁ gonto
    names fr j gm positive chart (L.u group w) (L.right group w σ) (right_in group σ) left₀ coords fast
  let lin (σ : Fin 2) (k : Fin 96) := ((chartOutputCovector (e σ)).comp
    ((ContinuousLinearMap.apply ℝ (CriticalEmbedding.E h) (Y k)).comp fast)).toLinearMap
  have posEq (σ : Fin 2) : (tab σ).1=positionColumns coords (v σ) := by
    funext a k; exact (tabRead σ).2.2.1 a k
  have covEq (σ : Fin 2) : (tab σ).2=covectorColumns coords (lin σ) := by
    funext a k
    change (tab σ).2 a k=chartOutputCovector (e σ) (fast (coords a) (Y k))
    rw [chartOutputCovector_apply]
    exact (tabRead σ).2.2.2 a k
  have sameReader (ν σ : Fin 2) (i k : Fin 96) :
      physicalFastCovector «D» raw z sf d ds δ C code mark₀.1.1 (left₀ k) mark₀.2 col names fr (e σ)
        (tang ν i) = f₀ σ k (tang ν i) := by
    let A₁ (l : Fin 96) := P.gaussianLeftPrimitive b q₀ a₀ ha₀ imm w.1 (L.left group w l)
    let co := originalStressCoordinates b (P.material_source w.1.2 hs)
    have real (l : Fin 96) : co.symm (A₁ l)=left₀ l := by
      rw [show A₁ l=co (left₀ l) from P.gaussianLeftPrimitive_original b q₀ a₀ ha₀ imm w.1 hw _,
        co.symm_apply_apply]
    let η := L.right group w ν
    let sp := P.gaussianSpeedPacket b w.1 (A₁ i) (A₁ k) η
    obtain ⟨Qlift,hQ⟩ := (P.gaussianJointPacket_image b width spray w.1 hw imm onto₁ gonto sp).mpr
      (P.gaussianSpeedPacket_normal b w.1 (A₁ i) (A₁ k) η)
    have h₁ := P.gaussianSpeedPacket_lift_reads b width spray smoothRaw w.1 hw imm onto₁ gonto
      names fr (L.u group w) (L.right group w σ) η (right_in group σ) (A₁ i) (A₁ k) Qlift hQ
    have h₂ := P.gaussianSpeedPacket_lift_reads b width spray smoothRaw w.1 hw imm onto₁ gonto
      Names (NB w.1.2) (L.u group w) (L.right group w σ) η (right_in group σ) (A₁ i) (A₁ k) Qlift hQ
    simpa only [real i,real k] using h₁.trans h₂.symm
  rw [MaterialKernelPatch.continuedGaussianTarget,dif_pos hw]
  let tc := TC w.1.2
  change physicalCubicTarget (columnsOfRealImag (tab 0).1 (tab 1).1) (columnsOfRealImag (tab 0).2 (tab 1).2)
    =physicalCubicTarget (columnsOfRealImag (positionColumns tc (tang 0)) (positionColumns tc (tang 1)))
      (columnsOfRealImag (covectorColumns tc (f₀ 0)) (covectorColumns tc (f₀ 1)))
  rw [native_structured_by_contractions (fun σ => (tab σ).1) (fun σ => (tab σ).2),
    native_structured_by_contractions (fun σ => positionColumns tc (tang σ)) (fun σ => covectorColumns tc (f₀ σ))]
  apply congrArg cubicStructuredReading
  funext ν σ i k
  rw [posEq ν,covEq σ,position_covector_matrix,position_covector_matrix]
  change chartOutputCovector (e σ) (fast (v ν i) (Y k))=f₀ σ k (tang ν i)
  calc
    _ = physicalFastCovector «D» raw z sf d ds δ C code mark₀.1.1 (left₀ k) mark₀.2 col names fr (e σ) (tang ν i) := by
      simpa only [v,Y,tangentChart.symm_apply_apply] using eval (e σ) (left₀ k) (v ν i)
    _ = _ := sameReader ν σ i k
end EarlyStructuredTarget

private theorem native_grouped_signed_unit_guards
    {S₀ : Type*} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (jg : S₀ ≃ₗ[ℝ] SymmetricSquare Model) (gm : S₀ ≃L[ℝ] StrongDual ℝ S₀)
    (gmPos : ∀ v:S₀,v≠0 → 0<gm v v) (e : Module.Basis (Fin n) ℝ Model)
    (dim : Module.finrank ℝ S₀=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (nom : T.ids→CoreMark→S₀→L[ℝ] CriticalEmbedding.E qFrame)
    (fast : T.ids→CoreMark→Model→L[ℝ] S₀→L[ℝ] CriticalEmbedding.E qFrame)
    (cn : ∀ i,ContinuousOn (nom i) (T.smoothDomain i))
    (cd : ∀ i,ContinuousOn (fast i) (T.smoothDomain i))
    (onto : ∀ i k,k∈T.K i → Surjective (nom i k))
    (installed : ∀ s:ℝ,s=1 ∨ s= -1 → ∀ i k (hk : k∈T.K i) (v:S₀),nom i k v=0 →
      let mk := T.decode i k
      let Q := (originalChartTensorEquiv jg (T.K_point i k hk).1).symm v
      stressMetricForm g mk.1 Q Q=1 → InstalledCubicSuccess jg gm e (nom i k) (fast i k) v s)
    (μ : T.ids→ℝ→CoreMark×S₀→∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i s z d,(μ i s z d).IsAddHaarMeasure)
    (L : T.ids→ℝ→CoreMark×S₀→∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ i s z d,IsCompact (L i s z d)) :
    ∃ (I : ∀ i,Finset (↥(T.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
      (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆T.K i),
      (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
        ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (T.center i:M)).symm) ∧
      (∀ i k,k∈T.K i → ∃ l,k∈W i l) ∧
      let P := Σ i : T.ids, (↥(I i)×Bool)
      let K := fun p : P => W p.1 p.2.1
      let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
      let energy := fun (p:P) (z:(↥(K p))×S₀) =>
        let h := sub p.1 p.2.1 z.1.property
        let Q := (originalChartTensorEquiv jg (T.K_point p.1 z.1.val h).1).symm z.2
        stressMetricForm g (T.decode p.1 z.1.val).1 Q Q
      NativeSignedUnitCellBook jg gm e K (fun p => nom p.1) (fun p => fast p.1) energy sg
        (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d) := by
  classical
  choose I W base part covers using fun i : T.ids =>
    native_compact_chart_pieces (T.K i) (T.compactK i) Prod.fst continuous_fst
      (T.center i:M) (fun k hk => T.K_target i k hk)
  let sub (i : T.ids) (l : ↥(I i)) : W i l⊆T.K i := (part i l).2.1
  refine ⟨I,W,base,sub,fun i l => ⟨(part i l).1,(part i l).2.2⟩,covers,?_⟩
  intro P K sg energy
  let c := fun p : P => (T.center p.1:M)
  have target (p:P) (k:K p) : k.val.1∈(extChartAt IM (c p)).target :=
    T.K_target p.1 k.val (sub p.1 p.2.1 k.property)
  let foot := fun (p:P) (k:K p) => (extChartAt IM (c p)).symm k.val.1
  have source (p:P) (k:K p) : foot p k∈(extChartAt IM (c p)).source :=
    (extChartAt IM (c p)).map_target (target p k)
  have cf (p:P) : Continuous (foot p) := continuous_iff_continuousAt.mpr fun k =>
    ((continuousOn_extChartAt_symm (I:=IM) (c p)).continuousAt
      ((isOpen_extChartAt_target (I:=IM) (c p)).mem_nhds (target p k))).comp
      (continuous_fst.comp continuous_subtype_val).continuousAt
  have realE (p:P) := native_original_chart_energy_on (b:=e) (g:=g) (material:=jg)
    (c p) (foot p) (cf p) (source p)
  let physical := fun (p:P) (z:CoreMark×S₀) => base p.1 p.2.1 z.1.1
  have regular (p:P) : ContMDiff 𝓘(ℝ,CoreMark×S₀) IM ∞ (physical p) :=
    (part p.1 p.2.1).2.2.1.comp (contMDiff_fst.comp contMDiff_fst)
  have hs (p:P) : sg p=1 ∨ sg p= -1 := by cases h:p.2.2 <;> simp [sg,h]
  refine native_funded_signed_current_cells (g:=g) jg gm gmPos e dim K
    (fun p => (part p.1 p.2.1).1) (fun p => nom p.1) (fun p => fast p.1)
    (fun p => (cn p.1).mono ((sub p.1 p.2.1).trans (T.K_subset_smoothDomain p.1)))
    (fun p => (cd p.1).mono ((sub p.1 p.2.1).trans (T.K_subset_smoothDomain p.1)))
    (fun p k hk => onto p.1 k (sub p.1 p.2.1 hk)) energy (fun p => (realE p).1)
    (fun p => (realE p).2.1) (fun p => (realE p).2.2) sg ?_ physical regular
    (fun p z d => μ p.1 (sg p) z d) (fun p z d => haar p.1 (sg p) z d)
    (fun p z d => L p.1 (sg p) z d) (fun p z d => hL p.1 (sg p) z d)
  intro p k hk v unit
  exact installed (sg p) (hs p) p.1 k (sub p.1 p.2.1 hk) v.val v.property unit

#print axioms native_grouped_signed_unit_guards

section GaussianCoreAtKey
open GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (jg : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation:max "readG" mk:arg nm:arg bs:arg hx:arg => native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z)
  (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
  (B:=B) (spray:=spray) (q:=q) jg mk nm bs hx

include rawSmooth in
private theorem native_grouped_gaussian_key_read
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    (nm : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bs : ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame)
    (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i))
    (read : ∀ a (ha : a∈T.smoothDomain i) (_ : a.2.2∈Icc lowerₚ upperₚ),
      nom a=readG (T.decode i a) nm (bs (T.decode i a).1)
        ((extChartAt IM (T.center i:M)).map_target ha.2))
    (key : CoreMark) (hk : key∈T.K i) :
    let mk := T.decode i key
    let z₀ : UnitMark := ((mk.1,physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2),mk.2.1)
    let c := (T.center i : M)
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1
    let fast := (fderiv ℝ nom key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
    ∀ z' : UnitMark, z'=z₀ → ∀ hx : z'.1.1∈(extChartAt IM c).source,
      let pkt := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
        (ord:=orderₚ) radius₁ B z' nm (bs z'.1.1) q
      nom key=chartNamedShape jg hx pkt.toLinearMap ∧
      ∀ (e : Fin qFrame→ℝ) (t : Old z'.1.1) (v : Model),
        chartOutputCovector e (fast v (originalChartTensorEquiv jg hx t))=
          physicalFastCovector «D» raw z sf d ds δ C code z'.1.1 t z'.2
            (materialMarkColumn (f:=f) orderₚ radius₁ B z' q) nm (bs z'.1.1) e
            ((chart_tangent_equiv hx).choose.symm v) := by
  intro mk z₀ c β fast z' same hx pkt
  subst z'
  let constTime := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2
  let col := fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
    (materialRawDecode (n:=n) q) constTime l mk.1
  have cols : materialMarkColumn (f:=f) orderₚ radius₁ B z₀ q=col := by
    funext l
    simpa only [z₀,col,constTime,sprayPulse_physicalPulseCoordinate] using
      materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
        (materialPulseInterval 4).2.1 radius₁ B spray z₀ q l
  constructor
  · rw [read key (T.K_subset_smoothDomain i hk) (T.K_pulse i key hk)]
    change chartNamedShape jg hx (completePacketOperator nm (bs mk.1)
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mk)
      (originalFourierResidual «D» raw z sf ds mk.1 (fun l => (col l).toLinearMap) mk.2.1))=_
    change _=chartNamedShape jg hx (completePacketOperator nm (bs mk.1)
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
        (mk.1,mk.2.1,SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ z₀.1.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds mk.1
        (fun l => (materialMarkColumn (f:=f) orderₚ radius₁ B z₀ q l).toLinearMap) mk.2.1))
    rw [show SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ z₀.1.2=mk.2.2 from
      sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2,cols] <;> rfl
  · intro e t v
    rw [cols]
    simpa only [LinearEquiv.symm_apply_apply] using
      (native_grouped_frozen_covector (rawSmooth:=rawSmooth) (spray:=spray) (q:=q) jg T i nm bs nom sm read key hk
        e (originalChartTensorEquiv jg hx t) v)

include rawSmooth in
private theorem native_frozen_success_at_grouped_key
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    (nm : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bs : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame)
    (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i))
    (read : ∀ a (ha : a∈T.smoothDomain i) (_ : a.2.2∈Icc lowerₚ upperₚ),
      nom a=readG (T.decode i a) nm (bs (T.decode i a).1)
        ((extChartAt IM (T.center i:M)).map_target ha.2))
    (key : CoreMark) (hk : key∈T.K i) (primal : Module.Basis (Fin n) ℝ Model)
    (term : nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i key hk primal)
    (q₀ : Parameter) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (order : ℕ) (rad κ cap sign : ℝ) (hrad : 0≤rad) (hκ : 0≤κ)
    (paidRooms : FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B
      imm q₀ q sign order rad κ cap)
    (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ t:Fibre,t≠0 → 0<gm t t)
    (coords : Module.Basis (Fin n) ℝ Model) :
    let mk := T.decode i key
    let c := (T.center i : M)
    let hx := (T.K_point i key hk).1
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1
    let fast := (fderiv ℝ nom key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
    ∀ σ : Fibre, nom key σ=0 →
      let t := (originalChartTensorEquiv jg hx).symm σ
      stressMetricForm g mk.1 t t=1 →
      InstalledCubicSuccess jg gm coords (nom key) fast σ sign := by
  classical
  intro mk c hx β fast σ hker t ht
  let wid := (materialPulseInterval 4).2.1
  let z₀ : UnitMark := ((mk.1,physicalPulseCoordinate wid mk.2.2),mk.2.1)
  have frozen := native_grouped_gaussian_key_read (rawSmooth:=rawSmooth) (spray:=spray)
    (q:=q) jg T i nm bs nom sm read key hk
  let pkt := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
    (ord:=orderₚ) radius₁ B z₀ nm (bs mk.1) q
  have atVal : nom key=chartNamedShape jg hx pkt.toLinearMap := (frozen z₀ rfl hx).1
  let col := materialMarkColumn (f:=f) orderₚ radius₁ B z₀ q
  have payKer : pkt.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) radius₁ B (materialRawDecode (n:=n) q) mk := by
    change (completePacketOperator nm (bs mk.1)
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
        (mk.1,mk.2.1,SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ z₀.1.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds mk.1 (fun l => (col l).toLinearMap) mk.2.1)).ker=_
    rw [completePacketOperator_ker,show SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ z₀.1.2=mk.2.2 from
      sprayPulse_physicalPulseCoordinate wid mk.2.2]
    simpa only [col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code wid radius₁ B spray,
      z₀,sprayPulse_physicalPulseCoordinate] using
      (electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code radius₁ B wid spray
        (materialRawDecode (n:=n) q) (fun _ => mk.2.2) mk.1 mk.2.1)
  have atKer : σ∈(chartNamedShape jg hx pkt.toLinearMap).ker := by
    change chartNamedShape jg hx pkt.toLinearMap σ=0
    rw [←atVal]
    exact hker
  have srcKer : t∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) radius₁ B (materialRawDecode (n:=n) q) mk := by
    rw [←payKer]
    exact ((chartNamedKernelEquiv jg hx pkt.toLinearMap).symm ⟨σ,atKer⟩).property
  let Moving := MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
    (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B
  let y : Moving := ⟨(q,(TotalSpace.mk' (SymmetricSquare Model) (E:=fun x : M => Old x) mk.1 t,mk.2)),srcKer⟩
  obtain ⟨count,opens,room,cover⟩ := paidRooms
  obtain ⟨index,hy⟩ := cover y ht (by change _root_.dist q q≤rad; simpa only [dist_self] using hrad)
  obtain ⟨_,low,high,low_ge,_,μg,Pg,a₀,ha₀,onto₀,τ₀,plane,pivot,rank,F,L,group,v,K,hK,sub,core,jets,lift⟩ := room index
  obtain ⟨w,win,hit⟩ := lift y hy
  let zG := μg w.1.val.2
  have hp : w.1.val.1=q := congrArg (fun z : Moving => z.val.1) hit
  have same : SliceCoordinates.sprayMark orderₚ zG=mk :=
    congrArg (fun z : Moving => ((z.val.2.1.proj,z.val.2.2) : PaidMark n M lowerₚ upperₚ)) hit
  have bx : zG.1.1=mk.1 := congrArg Prod.fst same
  have θeq : zG.2=mk.2.1 := congrArg (fun k : PaidMark n M lowerₚ upperₚ => k.2.1) same
  have pe : SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ zG.1.2=mk.2.2 :=
    congrArg (fun k : PaidMark n M lowerₚ upperₚ => k.2.2) same
  have rt : zG.1.2=physicalPulseCoordinate wid mk.2.2 := by
    apply Subtype.ext
    change (zG.1.2:ℝ) = ((mk.2.2:ℝ)-lowerₚ)/(upperₚ-lowerₚ)
    apply (eq_div_iff (sub_pos.mpr wid).ne').2
    have h := congrArg Subtype.val pe
    change lowerₚ+(upperₚ-lowerₚ)*(zG.1.2:ℝ)=(mk.2.2:ℝ) at h
    linarith [mul_comm (zG.1.2:ℝ) (upperₚ-lowerₚ)]
  have zhit : zG=z₀ := Prod.ext (Prod.ext bx rt) θeq
  have ch : zG.1.1∈(extChartAt IM c).source := by rw [bx]; exact hx
  have packetRead := frozen zG zhit ch
  have hgo : Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (SliceCoordinates.sprayMark orderₚ zG)) := by
    rw [same]
    obtain ⟨_,_,_,hNat,_,_,_,_,_,_⟩ := term
    exact hNat.1.2.1
  let ww := (w.1.val,w.2)
  have valueEq : nom key=chartNamedShape jg ch
      (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
        (ord:=orderₚ) radius₁ B zG nm (bs zG.1.1) w.1.val.1).toLinearMap := by
    rw [hp]
    exact packetRead.1
  have efast := packetRead.2
  have exactTarget := native_gaussian_target_of_frozen_reads L wid spray rawSmooth ww (sub win) w.1.property
    group hgo nm (bs zG.1.1) jg gm positive coords ch fast (by
      change ∀ (coeff : Fin qFrame→ℝ) (t : Old zG.1.1) (v : Model),
        chartOutputCovector coeff (fast v (originalChartTensorEquiv jg ch t))=
          physicalFastCovector «D» raw z sf d ds δ C code zG.1.1 t zG.2
            (materialMarkColumn (f:=f) orderₚ radius₁ B zG w.1.val.1) nm (bs zG.1.1)
            coeff ((chart_tangent_equiv ch).choose.symm v)
      rw [hp]
      exact efast)
  have success := L.installed_at_core_of_jet_distance wid spray group v K low core sub ww win w.1.property hgo
    nm (bs zG.1.1) jg gm coords ch fast (by rw [exactTarget,dist_self]; exact hκ.trans low_ge)
  let readStress (v : Moving) : Fibre :=
    if hv : v.val.2.1.proj∈(extChartAt IM c).source then originalChartTensorEquiv jg hv v.val.2.1.snd else 0
  let t₁ := Pg.varyingStressEquiv b q₀ a₀ ha₀ w.1.val.1 w.1.val.2 w.1.property imm
    ((cubicKernelCoordinatesEquiv _).symm w.2)
  let t₂ := Pg.nativeStressAtMark b w.1.val.1 w.1.val.2 w.1.property imm t₁
  have stress : originalChartTensorEquiv jg ch t₂.val=σ := by
    have fixed := congrArg readStress hit
    change (if hv : zG.1.1∈(extChartAt IM c).source then originalChartTensorEquiv jg hv t₂.val else 0)
      =(if hv : mk.1∈(extChartAt IM c).source then originalChartTensorEquiv jg hv t else 0) at fixed
    simpa only [dif_pos ch,dif_pos hx,t,(originalChartTensorEquiv jg hx).apply_symm_apply] using fixed
  change InstalledCubicSuccess jg gm coords _ fast (originalChartTensorEquiv jg ch t₂.val) sign at success
  rwa [←valueEq,stress] at success

include rawSmooth in
private theorem native_grouped_frozen_continuous
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (nom : CoreMark → E') (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i)) :
    let c := (T.center i : M)
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm)
    ContinuousOn (fun key : CoreMark => (fderiv ℝ nom key).comp
      ((0 : Model →L[ℝ] Model).prod ((β key.1).prod 0))) (T.smoothDomain i) := by
  intro c β
  let e := extChartAt IM c
  let Φ := masterSlowMap (fundedTorusAxis n) raw
  have mreg : ContDiffOn ℝ ∞ (Φ ∘ e.symm) e.target :=
    ((masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm c)).contDiffOn
  have cp : ContinuousOn (fun key : CoreMark => β key.1) (T.smoothDomain i) :=
    (mreg.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target (I:=IM) c) (by simp)).comp
      continuous_fst.continuousOn (fun _ hy => hy.2)
  let addFast : (Fin (n/20) → ℝ) →L[ℝ] CoreMark :=
    (0 : _ →L[ℝ] Model).prod ((ContinuousLinearMap.id ℝ (Fin (n/20) → ℝ)).prod 0)
  have cd := sm.continuousOn_fderiv_of_isOpen (T.smoothDomain_open i) (by simp)
  exact cd.clm_comp ((continuousOn_const (c:=addFast)).clm_comp cp)

local notation:max "earlyRead" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) jg mk nm fr hx

include rawSmooth in
private theorem native_grouped_nominal_with_frozen_success
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : sampleRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (Equatorial.nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((SliceCoordinates.sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball (0 : GBChart) r ∧
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          ∃ nominal : T.ids → CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame,
          let fast := fun (i : T.ids) (key : CoreMark) =>
            let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘
              (extChartAt IM (T.center i:M)).symm) key.1
            (fderiv ℝ (nominal i) key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
          (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
          (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
          (∀ i a (ha : a∈T.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
            nominal i a = earlyRead B₁ sp p (T.decode i a) (ord i)
              (frame i (T.decode i a).1) ((extChartAt IM (T.center i:M)).map_target ha.2)) ∧
          (∀ i,ContinuousOn (fast i) (T.smoothDomain i)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap ∧
            ∀ (i : T.ids) (key : CoreMark) (hk : key∈T.K i)
              (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
              (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre),nominal i key σ=0 →
              let mk := T.decode i key
              let t := (originalChartTensorEquiv jg (T.K_point i key hk).1).symm σ
              stressMetricForm g mk.1 t t=1 →
              InstalledCubicSuccess jg gm coords (nominal i key) (fast i key) σ sign) ∧
          ∀ (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
            (coords : Module.Basis (Fin n) ℝ Model)
            (_ : Module.finrank ℝ Fibre=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model)
            (μ : T.ids→ℝ→CoreMark×Fibre→∀ d,Measure (NativeMarkSource 96 d))
            (_ : ∀ i s z d,(μ i s z d).IsAddHaarMeasure)
            (L : T.ids→ℝ→CoreMark×Fibre→∀ d,Set (NativeMarkSource 96 d))
            (_ : ∀ i s z d,IsCompact (L i s z d)),
          ∃ (I : ∀ i,Finset (↥(T.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
            (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆T.K i),
            (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
              ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (T.center i:M)).symm) ∧
            (∀ i k,k∈T.K i → ∃ l,k∈W i l) ∧
            let P := Σ i : T.ids, (↥(I i)×Bool)
            let K := fun p : P => W p.1 p.2.1
            let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
            let energy := fun (p:P) (z:(↥(K p))×Fibre) =>
              let h := sub p.1 p.2.1 z.1.property
              let Q := (originalChartTensorEquiv jg (T.K_point p.1 z.1.val h).1).symm z.2
              stressMetricForm g (T.decode p.1 z.1.val).1 Q Q
            NativeSignedUnitCellBook jg gm coords K (fun p => nominal p.1) (fun p => fast p.1) energy sg
              (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d) := by
  classical
  obtain ⟨E,V,B₁,hV,slab,smB,normB,cmp,sp,Bg,O,hO,band,sameB,regB,unitB,inN,hΩ,e,dec,r,hr,pick⟩ :=
    BufferedGaussianProgram.exists_grouped_nominal_open
      (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      (material:=jg) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      T H₀ primal terms ord frame hframe hf imm hsf hds solved program
  refine ⟨E,V,B₁,hV,slab,smB,normB,cmp,sp,Bg,O,hO,band,sameB,regB,unitB,inN,hΩ,e,dec,r,hr,?_⟩
  intro extra ae W opened origin
  obtain ⟨q₀,hq₀,p,hp,ok,small,accepted,covered,nomPaid,rotate,four,unit,reads,mixed,
    stable,signed,roomAtOrder⟩ := pick extra ae W opened origin
  obtain ⟨nom,smoothNom,ontoNom,readNom⟩ := nomPaid
  refine ⟨q₀,hq₀,p,hp,ok,small,accepted,covered,nom,?_⟩
  intro fast
  have fastCont (i : T.ids) : ContinuousOn (fast i) (T.smoothDomain i) :=
    native_grouped_frozen_continuous (rawSmooth:=rawSmooth) T i (nom i) (smoothNom i)
  refine ⟨smoothNom,ontoNom,readNom,fastCont,rotate,four,unit,reads,mixed,stable,signed,?_⟩
  intro order
  obtain ⟨rad,κ,cap,hrad,hκ,hcap,bySign⟩ := roomAtOrder order
  have both (sign : ℝ) (hs : sign=1 ∨ sign= -1) :
      FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
        imm q₀ p sign order rad κ cap ∧
      ∀ (i : T.ids) (key : CoreMark) (hk : key∈T.K i)
        (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
        (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre), nom i key σ=0 →
        let mk := T.decode i key
        let t := (originalChartTensorEquiv jg (T.K_point i key hk).1).symm σ
        stressMetricForm g mk.1 t t=1 →
        InstalledCubicSuccess jg gm coords (nom i key) (fast i key) σ sign := by
    let paidRoom := bySign sign hs
    refine ⟨paidRoom,?_⟩
    intro i key hk gm pos coords σ kernel
    exact native_frozen_success_at_grouped_key (rawSmooth:=rawSmooth) (spray:=sp) (q:=p)
      jg T i (ord i) (frame i) (nom i) (smoothNom i) (readNom i) key hk (primal i)
      (terms i key hk) q₀ imm order rad κ cap sign hrad.le hκ.le paidRoom gm pos coords σ kernel
  refine ⟨rad,κ,cap,hrad,hκ,hcap,both,?_⟩
  intro gm gmPos coords dim μ haar L hL
  exact native_grouped_signed_unit_guards (g:=g) jg gm gmPos coords dim T nom fast
    (fun i => (smoothNom i).continuousOn) fastCont ontoNom
    (fun sign hs i key hk v ker unit => (both sign hs).2 i key hk gm gmPos coords v ker unit)
    μ haar L hL

#print axioms native_grouped_frozen_continuous
#print axioms native_grouped_nominal_with_frozen_success
#print axioms native_grouped_frozen_covector
#print axioms native_structured_by_contractions
#print axioms native_gaussian_target_of_frozen_reads
#print axioms native_grouped_gaussian_key_read
#print axioms native_frozen_success_at_grouped_key
end GaussianCoreAtKey



end CommonBufferedParameter

end GroupedPacketCoreFamily

/-- Name the existing funded window and its actual measured frame. -/
private abbrev native_funded_window_frame (a : M) (center : Model) (start : Local) :=
  let i := rooms.chart a
  let w₀ := sampleFundedWindow i center start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  (w, actualFrame a i w)

section FundedGroupedPoint

open CriticalEmbedding.SignedPencils.P03

variable (Tg : NativeCompactMarkAtlas «D».atlas n (materialPulseLower 4) (materialPulseUpper 4))
  {ag : BufferedScalarAtlas Tg.ids n M} (ug : PrefixChartCollars ag («D».beforePulse))
  (rg : FundedPolarChartCover ag ug (referencePolarPatch f))
  (sg : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rg names)

local notation:max "groupedWF" a:arg center:arg start:arg =>
  native_funded_window_frame («ι»:=Tg.ids) (atlas:=ag) (U:=ug) (rooms:=rg) (seeds:=sg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) a center start

local notation:max "roomLiftBase" i:arg w:arg =>
  (fun t : Model => let foot := (ag.chart i).symm ((w).point t)
    ((w).point t,(fun h : Fin (n/20) => masterSlowMap (fundedTorusAxis n) raw foot h / (terminalWidth:ℝ)),(speed foot).val))

local notation:max "roomNamedAction" oo:arg ff:arg a:arg i:arg w:arg gidx:arg =>
  (fun t : Model => let foot := (ag.chart i).symm ((w).point t)
    (CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change names (oo gidx)
      (Nrm foot) (sg.basis a foot) (ff gidx foot)).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem native_grouped_nominal_derivative_price
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j)) :
    ∃ Kname : ℝ, 0≤Kname ∧ ∀ j key, key∈Tg.K j → ‖fderiv ℝ (nominal j) key‖≤Kname := by
  classical
  choose per bound using fun j => (Tg.compactK j).exists_bound_of_continuousOn
    (((regOpen j).fderiv_of_isOpen (Tg.smoothDomain_open j) (m:=0) (by simp)).continuousOn.mono
      (Tg.K_subset_smoothDomain j))
  let Kname : ℝ := ∑ j:Tg.ids,max 0 (per j)
  refine ⟨Kname,Finset.sum_nonneg (fun j _ => le_max_left 0 (per j)),?_⟩
  intro j key hk
  exact (bound j key hk).trans ((le_max_right 0 (per j)).trans
    (Finset.single_le_sum (fun k _ => le_max_left 0 (per k)) (Finset.mem_univ j)))

/-- The price and cap cover all requested derivative orders for the same incoming physical mark. -/
private theorem native_grouped_incoming_radial_price_through (Jrad : ℕ)
    (pad : M → Set Model)
    (compact : ∀ i:Tg.ids, IsCompact (pad i.val.1))
    (inChart : ∀ i:Tg.ids, pad i.val.1 ⊆ (ag.chart i).target)
    (seen : ∀ i:Tg.ids, tsupport (ag.cutoff i) ⊆ pad i.val.1)
    (φ : M → ℝ) (phaseReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (weight : Fin 4 → M → ℝ) (weightReg : ∀ k, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight k))
    (weightBound : ∀ k x, |weight k x|≤1) :
    ∃ qRad : ℝ, 0<qRad ∧ ∃ rRad : ℝ, 0<rRad ∧ rRad≤1 ∧
      ∀ (base pulse : Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤rRad → (pulse:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' 4), data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
        (validAt : cols.Valid (n:=n) data F) (carried : Carries (n:=n) F st)
        (i : Tg.ids) (S : Set Model), S⊆tsupport (ag.cutoff i) →
        let mark := incomingPulseMark data cols F st validAt carried pulse
        ∀ h≤Jrad, JetBudget h pulse (ag.chart i).target S (fun y => (mark ((ag.chart i).symm y)).val) qRad := by
  classical
  obtain ⟨qRad,hq,useWeight⟩ := incoming_radial_jet_prices 4 Jrad ag.chart ag.smoothChart
    (fun i => pad i.val.1) (fun i => (ag.chart i).target) compact (fun i => (ag.chart i).open_target)
    inChart (fun _ => Subset.rfl) φ phaseReg
  obtain ⟨rRad,hr,one,read⟩ := useWeight weight weightReg weightBound
  refine ⟨qRad,hq,rRad,hr,one,?_⟩
  intro base pulse small below N m' data hw hp cols F st validAt carried i S hS
  have obs : S ⊆ (ag.chart i).target ∩ pad i.val.1 := by
    intro y hy
    have hpad := seen i (hS hy)
    exact ⟨inChart i hpad,hpad⟩
  have full := read base pulse small below data hw hp cols F st validAt carried i
    (ag.chart i).target S (ag.chart i).open_target Subset.rfl obs
  intro h hh
  exact ⟨full.1.of_le (by exact_mod_cast hh),full.2.1,
    fun k hk y hy => full.2.2 k (hk.trans hh) y hy⟩

private theorem native_grouped_incoming_radial_price
    (pad : M → Set Model)
    (compact : ∀ i:Tg.ids, IsCompact (pad i.val.1))
    (inChart : ∀ i:Tg.ids, pad i.val.1 ⊆ (ag.chart i).target)
    (seen : ∀ i:Tg.ids, tsupport (ag.cutoff i) ⊆ pad i.val.1)
    (φ : M → ℝ) (phaseReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (weight : Fin 4 → M → ℝ) (weightReg : ∀ k, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight k))
    (weightBound : ∀ k x, |weight k x|≤1) :
    ∃ qRad : ℝ, 0<qRad ∧ ∃ rRad : ℝ, 0<rRad ∧ rRad≤1 ∧
      ∀ (base pulse : Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤rRad → (pulse:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' 4), data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
        (validAt : cols.Valid (n:=n) data F) (carried : Carries (n:=n) F st)
        (i : Tg.ids) (S : Set Model), S⊆tsupport (ag.cutoff i) →
        let mark := incomingPulseMark data cols F st validAt carried pulse
        JetBudget 1 pulse (ag.chart i).target S (fun y => (mark ((ag.chart i).symm y)).val) qRad := by
  obtain ⟨qRad,hq,rRad,hr,one,read⟩ :=
    native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) 1
      pad compact inChart seen φ phaseReg weight weightReg weightBound
  refine ⟨qRad,hq,rRad,hr,one,?_⟩
  intro base pulse small below N m' data hw hp cols F st validAt carried i S hS
  exact read base pulse small below data hw hp cols F st validAt carried i S hS 1 le_rfl

#print axioms native_grouped_nominal_derivative_price
#print axioms native_grouped_incoming_radial_price_through
#print axioms native_grouped_incoming_radial_price

include b rawSmooth in
/-- Every observation of the actual funded room has an equal full packet core,
with the output isometry supplied by that same performed model. -/
private theorem native_funded_grouped_point_fit
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (full : ∀ j key (hk : key∈Tg.K j), nominal j key =
      fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1) (Tg.K_point j key hk).1)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x=1})
    (a : M) (center : Model) (start : Local) (bound : ℝ) (hbound : 0≤bound) :
    let i := (rg).chart a
    let pair := groupedWF a center start
    let w := pair.1
    let fr := pair.2
    ∀ y ∈ w.observations,
      let x := (ag.chart i).symm (w.point y)
      let actual := terminalModelShape material w fr y
      ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20))
        (Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame),
        j.val.1=i.val.1 ∧ key∈Tg.K j ∧
        Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
        Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual=nominal j key ∧
        ‖Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual-nominal j key‖≤bound := by
  classical
  intro i pair w fr y hy x actual
  let z₀ := w.point y
  let markAt := fun b₀ : M => registeredPhysicalPaidMark «D» raw b₀ (terminalWidth:ℝ) (speed b₀)
  have small : z₀∈Metric.ball (ag.chart i a) ((rg).radius a/8) := hy
  have inRoom : z₀∈Metric.closedBall (ag.chart i a) ((rg).radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (show (rg).radius a/8≤(rg).radius a by linarith [(rg).positive a]) small)
  have hc := (rg).supported a z₀ inRoom
  have observed : x∈ag.observationBody i := ⟨z₀,subset_tsupport _ (hc.2.1.trans_ne one_ne_zero),rfl⟩
  obtain ⟨seedMark,rep⟩ := nativeClosedAngleMark_onto (markAt x)
  have foot : seedMark.1=x := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  obtain ⟨j,sameBase,hchart,sector⟩ := sectors i x observed seedMark.2
  have inCore : seedMark∈Tg.core j := by
    change (seedMark.1,seedMark.2)∈Tg.core j
    rw [foot]
    exact interior_subset sector
  let c := (Tg.center j:M)
  let key := nativeLiftCoordinates (I:=IM) c seedMark
  have inK : key∈Tg.K j := ⟨seedMark,inCore,rfl⟩
  have paid : Tg.decode j key=markAt x :=
    (nativeLiftDecode_coordinates (I:=IM) c j.val.2.2 seedMark (Tg.source j seedMark inCore)).trans rep
  have invEq : ((ag.chart i).symm : Model→M) = ((extChartAt IM c).symm : Model→M) := by
    rw [←hchart,chartDesc j] <;> rfl
  have fw : (ag.chart i : M→Model) = (extChartAt IM c : M→Model) := by
    rw [←hchart,chartDesc j] <;> rfl
  have zRead : extChartAt IM c x=z₀ := by
    rw [←fw]
    exact (ag.chart i).right_inv (ug.patch_target i hc.1)
  have coordKey : key.1=z₀ := ((Tg.K_point j key inK).2.1.symm).trans
    ((congrArg (fun v : PaidMark n M lowerₚ upperₚ => extChartAt IM c v.1) paid).trans zRead)
  have hyC : z₀∈(extChartAt IM c).target := coordKey ▸ Tg.K_target j key inK
  let x' := (extChartAt IM c).symm z₀
  have paid' : Tg.decode j key=markAt x' := paid.trans (congrArg markAt (congrFun invEq z₀))
  have transport {v₀ v₁ : PaidMark n M lowerₚ upperₚ} (eq : v₀=v₁)
      (h₀ : v₀.1∈(extChartAt IM c).source) (h₁ : v₁.1∈(extChartAt IM c).source) :
      fullMarkRead v₀ (ord j) (frame j v₀.1) h₀ = fullMarkRead v₁ (ord j) (frame j v₁.1) h₁ := by
    subst v₁
    rfl
  obtain ⟨_,allOutputs⟩ := native_funded_model_on_material_mark
    («ι»:=Tg.ids) (atlas:=ag) (U:=ug) (rooms:=rg) (seeds:=sg)
    (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth)
    (terminalWidth:=terminalWidth) (names:=names) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    material a c center start invEq solved strong ranged marked y hyC
  obtain ⟨Uout,actualRead,_⟩ := allOutputs (ord j) (frame j x')
  have same := transport paid' (Tg.K_point j key inK).1 ((extChartAt IM c).map_target hyC)
  have hit : Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual=nominal j key :=
    actualRead.trans (same.symm.trans (full j key inK).symm)
  refine ⟨j,key,Uout,sameBase,inK,paid,hit,?_⟩
  rw [hit,sub_self,norm_zero]
  exact hbound

#print axioms native_funded_window_frame
#print axioms native_funded_grouped_point_fit
open GlobalEmbedding.NormalPolar CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P04

/-- The two retained normal bases have smooth mutual coefficients on
their common physical room, read through the same registered graph. -/
private theorem native_room_weak_change_entry_smooth
    (a : M) (W : Set M) (next : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nextReg : ∀ k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (next x (EuclideanSpace.basisFun Rnormal ℝ k)).val) W)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (k l : Rnormal) :
    ContMDiffOn IM 𝓘(ℝ,ℝ) ∞ (fun x => inner ℝ (next x (EuclideanSpace.basisFun Rnormal ℝ k))
      (sg.basis a x (EuclideanSpace.basisFun Rnormal ℝ l))) (W ∩ referencePolarPatch f ((rg).frame a)) := by
  let Ω := W ∩ referencePolarPatch f ((rg).frame a)
  let ek := EuclideanSpace.basisFun Rnormal ℝ k
  let el := EuclideanSpace.basisFun Rnormal ℝ l
  let idx := names.symm (.inr (.inr l))
  let vq := EuclideanSpace.basisFun (Fin qFrame) ℝ idx
  let J₀ := inventoryGraphCoordinates «D» h₇
  let inc := (graphLeft (2*n-1) (bCount+1)).toContinuousLinearMap
  let newN := fun x => normalSpace (I:=IM) u x
  let pol := fun x => actualPolarOperator (newN x).starProjection (Nrm x).starProjection
  let rr := graphRegisteredResidual innerData f u physicalHeight s place.smooth
    (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  let placed := fun x : M => J₀ (inc (pol x (next x ek).val))
  have polReg : ContMDiffOn IM 𝓘(ℝ,Amb →L[ℝ] Amb) ∞ pol Ω :=
    contMDiffOn_actualPolarOperator IM _ _ Ω
      (smooth_immersion_normal_projection (I:=IM) u place.smooth place.immersive).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) f refSmooth refImm).contMDiffOn (fun x _ => place.door x)
  have nextPlaced : ContMDiffOn IM 𝓘(ℝ,Target) ∞ placed Ω :=
    J₀.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (inc.contMDiff.comp_contMDiffOn (polReg.clm_apply ((nextReg k).mono Set.inter_subset_left)))
  have oldReg : ContMDiffOn IM 𝓘(ℝ,Target) ∞ (fun x => (sg.critical a x vq).val) Ω :=
    (sg.regular a idx).mono Set.inter_subset_right
  have placedAt (x : M) : placed x=J₀ (rr x (next x ek)).val := by
    dsimp only [placed,rr]
    rw [graphRegisteredResidual_apply]
    change J₀ (inc (actualPolarOperator (newN x).starProjection (Nrm x).starProjection (next x ek).val)) =
      J₀ (inc (actualNormalPolarEquiv (newN x) (Nrm x) (place.door x) (next x ek)).val)
    rw [← actualNormalPolarEquiv_operator (newN x) (Nrm x) (place.door x)]
  have oldAt (x : M) : (sg.critical a x vq).val=J₀ (rr x (sg.basis a x el)).val :=
    (sg.critical_read a x vq).trans (congrArg (fun v => J₀ v) (sg.horizontal_read a x l))
  have pairing := (contDiff_inner (𝕜:=ℝ) (E:=Target) (n:=∞)).contMDiff.comp_contMDiffOn
    (nextPlaced.prodMk_space oldReg)
  apply pairing.congr
  intro x _
  change inner ℝ (next x ek) (sg.basis a x el)=inner ℝ (placed x) (sg.critical a x vq).val
  rw [placedAt,oldAt,J₀.inner_map_map]
  exact ((rr x).inner_map_map _ _).symm

private theorem native_room_weak_change_smooth
    (a : M) (W : Set M) (next : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nextReg : ∀ k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (next x (EuclideanSpace.basisFun Rnormal ℝ k)).val) W)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let E₁ := CriticalEmbedding.E ((2*n-1)-n)
    ContMDiffOn IM 𝓘(ℝ,E₁ →L[ℝ] E₁) ∞
      (fun x => ((sg.basis a x).trans (next x).symm).toContinuousLinearEquiv.toContinuousLinearMap)
      (W ∩ referencePolarPatch f ((rg).frame a)) := by
  classical
  intro E₁
  let eh := EuclideanSpace.basisFun Rnormal ℝ
  let Ω := W ∩ referencePolarPatch f ((rg).frame a)
  let ak := fun x => ((sg.basis a x).trans (next x).symm).toContinuousLinearEquiv.toContinuousLinearMap
  have entry (x : M) (k l : Rnormal) : (ak x (eh l)) k=inner ℝ (next x (eh k)) (sg.basis a x (eh l)) := by
    rw [← EuclideanSpace.basisFun_inner (ak x (eh l)) k]
    change inner ℝ (eh k) ((next x).symm (sg.basis a x (eh l)))=_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      ((next x).inner_map_map (eh k) ((next x).symm (sg.basis a x (eh l)))).symm
  have colReg (l : Rnormal) : ContMDiffOn IM 𝓘(ℝ,E₁) ∞ (fun x => ak x (eh l)) Ω := by
    have entries (k : Rnormal) : ContMDiffOn IM 𝓘(ℝ,ℝ) ∞ (fun x => (ak x (eh l)) k) Ω :=
      (native_room_weak_change_entry_smooth (sg:=sg) a W next nextReg refSmooth refImm k l).congr
        (fun x _ => entry x k l)
    have piReg : ContMDiffOn IM 𝓘(ℝ,Rnormal → ℝ) ∞
        (fun x => (EuclideanSpace.equiv Rnormal ℝ) (ak x (eh l))) Ω :=
      fun x hx => contMDiffWithinAt_pi_module_iff.mpr (fun k => entries k x hx)
    exact ((EuclideanSpace.equiv Rnormal ℝ).symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn piReg).congr
      (fun x _ => ((EuclideanSpace.equiv Rnormal ℝ).symm_apply_apply _).symm)
  let synth (l : Rnormal) := ContinuousLinearMap.smulRightL ℝ E₁ E₁ (EuclideanSpace.proj l)
  have reg : ContMDiffOn IM 𝓘(ℝ,E₁ →L[ℝ] E₁) ∞ (fun x => ∑ l, synth l (ak x (eh l))) Ω :=
    contMDiffOn_finsetSum fun l _ => (synth l).contMDiff.comp_contMDiffOn (colReg l)
  apply reg.congr
  intro x _
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.sum_apply]
  change ak x v = ∑ l, v l • ak x (eh l)
  have eq := congrArg (fun w => ak x w) (eh.sum_repr v)
  simpa only [eh,EuclideanSpace.basisFun_repr,map_sum,map_smul] using eq.symm

private theorem native_room_named_output_smooth
    (a : M) (ord' : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (W : Set M) (next : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nextReg : ∀ k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (next x (EuclideanSpace.basisFun Rnormal ℝ k)).val) W)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let Out := CriticalEmbedding.E qFrame
    ContMDiffOn IM 𝓘(ℝ,Out →L[ℝ] Out) ∞ (fun x =>
      (CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names ord' (Nrm x) (sg.basis a x) (next x)).toContinuousLinearEquiv.toContinuousLinearMap)
      (W ∩ referencePolarPatch f ((rg).frame a)) := by
  intro Out
  let E₀ := EuclideanSpace ℝ (Fin bCount ⊕ Unit)
  let E₁ := CriticalEmbedding.E ((2*n-1)-n)
  let v := WithLp.prodContinuousLinearEquiv 2 ℝ E₀ E₁
  let before := v.toContinuousLinearMap.comp
    (CriticalEmbedding.Installation.TerminalSampledShape.native_packet_order_split names).toContinuousLinearEquiv.toContinuousLinearMap
  let after := (CriticalEmbedding.Installation.TerminalSampledShape.native_packet_order_split ord').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp v.symm.toContinuousLinearMap
  have weakReg := native_room_weak_change_smooth (sg:=sg) a W next nextReg refSmooth refImm
  have middle := (ContinuousLinearMap.prodMapL ℝ E₀ E₀ E₁ E₁).contMDiff.comp_contMDiffOn
    ((contMDiffOn_const (c:=ContinuousLinearMap.id ℝ E₀)).prodMk_space weakReg)
  have whole := (contMDiffOn_const (c:=after)).clm_comp (middle.clm_comp (contMDiffOn_const (c:=before)))
  exact whole.congr (fun x _ => by apply ContinuousLinearMap.ext; intro z₀; rfl)

/-- One bound for the same finite room and frame family is chosen after
the actual seed, before the terminal scale is chosen. -/
private theorem native_named_room_output_radius
    (chartDesc : ∀ i : Tg.ids, ag.chart i = (chartAt Model (Tg.center i:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f i.val.1))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x:M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameReg : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let change := fun (a:M) (j:Tg.ids) (z:Model) =>
      let x := (ag.chart ((rg).chart a)).symm z
      (CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord j) (Nrm x) (sg.basis a x) (frame j x)).toContinuousLinearEquiv.toContinuousLinearMap
    ∃ limit>0,∀ a∈(rg).centers,∀ j:Tg.ids,j.val.1=((rg).chart a).val.1 →
      ∀ (e:Installation.FiniteInstallationFamily.Scale),(e:ℝ)≤limit → ∀ z∈Metric.closedBall (ag.chart ((rg).chart a) a) ((rg).radius a/8),
        ContDiffAt ℝ ∞ (change a j) z ∧ (e:ℝ)*‖fderiv ℝ (change a j) z‖≤1 := by
  classical
  intro change
  let I₀ := {p : (↥(rg).centers) × Tg.ids // p.2.val.1=((rg).chart p.1.val).val.1}
  have each (p : I₀) : ∃ C : ℝ, ∀ z∈Metric.closedBall
      (ag.chart ((rg).chart p.val.1.val) p.val.1.val) ((rg).radius p.val.1.val/8),
      ContDiffAt ℝ ∞ (change p.val.1.val p.val.2) z ∧
        ‖fderiv ℝ (change p.val.1.val p.val.2) z‖≤C := by
    let a := p.val.1.val
    let i := (rg).chart a
    let j := p.val.2
    let ch := ag.chart i
    let W := fun j:Tg.ids => nativePhysicalFrameWindow (I:=IM) f j.val.1
    let Ω := Metric.ball (ch a) ((rg).radius a/4)
    let K := Metric.closedBall (ch a) ((rg).radius a/8)
    have inΩ : K ⊆ Ω := Metric.closedBall_subset_ball (by dsimp [K,Ω]; linarith [(rg).positive a])
    have inPad : Ω ⊆ Metric.closedBall (ch a) ((rg).radius a) :=
      (Metric.ball_subset_ball (by linarith [(rg).positive a])).trans Metric.ball_subset_closedBall
    have target : Ω ⊆ ch.target := fun z hz => ug.patch_target i ((rg).supported a z (inPad hz)).1
    have wopen : IsOpen (W i) := isOpen_lt
      (((smooth_immersion_normal_projection (I:=IM) f refSmooth refImm).continuous.sub continuous_const).norm)
      continuous_const
    have source : ch.source ⊆ W i := by
      change (ag.chart i).source ⊆ W i
      rw [chartDesc i,(chartAt Model (Tg.center i:M)).restr_source' _ wopen]
      exact Set.inter_subset_right
    have lies : MapsTo (ch.symm : Model→M) Ω (W j ∩ referencePolarPatch f ((rg).frame a)) := by
      intro z hz
      have hw : ch.symm z∈W i := source (ch.map_target (target hz))
      have same : j.val.1=i.val.1 := p.property
      exact ⟨by simpa only [W,same] using hw,((rg).supported a z (inPad hz)).2.2⟩
    have reg : ContDiffOn ℝ ∞ (change a j) Ω :=
      ((native_room_named_output_smooth (sg:=sg) a (ord j) (W j) (frame j) (frameReg j) refSmooth refImm).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i)).mono target) lies).contDiffOn
    obtain ⟨C,hC⟩ := (isCompact_closedBall (ch a) ((rg).radius a/8)).exists_bound_of_continuousOn
      (((reg.fderiv_of_isOpen Metric.isOpen_ball (m:=0) (by simp)).continuousOn).mono inΩ)
    exact ⟨C,fun z hz => ⟨reg.contDiffAt (Metric.isOpen_ball.mem_nhds (inΩ hz)),hC z hz⟩⟩
  choose C bound using each
  let P₀ : ℝ := 1+∑ k:I₀,|C k|
  have hP : 0<P₀ := by dsimp [P₀]; positivity
  refine ⟨1/P₀,one_div_pos.mpr hP,?_⟩
  intro a ha j same e he z hz
  let p : I₀ := ⟨(⟨a,ha⟩,j),same⟩
  have term := Finset.single_le_sum (f:=fun k:I₀ => |C k|) (fun k _ => abs_nonneg (C k)) (Finset.mem_univ p)
  have Cp : C p≤P₀ := by dsimp only [P₀]; linarith [le_abs_self (C p)]
  refine ⟨(bound p z hz).1,?_⟩
  calc
    (e:ℝ)*‖fderiv ℝ (change a j) z‖ ≤ (e:ℝ)*P₀ :=
      mul_le_mul_of_nonneg_left (((bound p z hz).2).trans Cp) e.property.le
    _ ≤ (1/P₀)*P₀ := mul_le_mul_of_nonneg_right he hP.le
    _ = 1 := div_mul_cancel₀ _ hP.ne'

#print axioms native_room_weak_change_entry_smooth
#print axioms native_room_weak_change_smooth
#print axioms native_room_named_output_smooth
#print axioms native_named_room_output_radius

open scoped Topology

include b rawSmooth in
/-- An observed model has a smooth original angular lift in one fixed sector. -/
private theorem native_funded_grouped_point_germ
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j))
    (readOpen : ∀ j key (hk : key∈Tg.smoothDomain j) (_hpulse : key.2.2∈Icc lowerₚ upperₚ),
      nominal j key = fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1)
        ((extChartAt IM (Tg.center j:M)).map_target hk.2))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x=1})
    (a : M) (center : Model) (start : Local) :
    let i := (rg).chart a
    let pair := groupedWF a center start
    let w := pair.1
    let fr := pair.2
    ∀ y∈w.observations,
      let x := (ag.chart i).symm (w.point y)
      ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20)) (liftY : Model→HeldChartMark Model (n/20)),
        j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ key∈Tg.K j ∧
        Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
        liftY y=key ∧ ContDiffAt ℝ ∞ liftY y ∧
        let gathered := fun t : Model => nominal j (liftY t)
        gathered y=nominal j key ∧ ContDiffAt ℝ ∞ gathered y ∧
          fderiv ℝ liftY y = ((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).prod
            ((fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw
              ((extChartAt IM (Tg.center j:M)).symm z)) key.1).prod
             (fderiv ℝ (fun t : Model => (speed ((ag.chart i).symm (w.point t))).val) y)) ∧
          (ContDiffOn ℝ ∞ liftY w.observations ∧ ∃ offset : HeldChartMark Model (n/20), liftY=(fun _ : Model => offset)+(roomLiftBase i w)) ∧
          ∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
            Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
              (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
            ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
              (∀ σ : Str, gathered t σ=Uout (terminalModelShape material w fr t σ)) ∧
              Uout=CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
                names (ord j) (Nrm ((ag.chart i).symm (w.point t)))
                (sg.basis a ((ag.chart i).symm (w.point t)))
                (frame j ((ag.chart i).symm (w.point t))) := by
  classical
  intro i pair w fr y hy x
  let z₀ := w.point y
  let markAt := fun b₀ : M => registeredPhysicalPaidMark «D» raw b₀ (terminalWidth:ℝ) (speed b₀)
  have small : z₀∈Metric.ball (ag.chart i a) ((rg).radius a/8) := hy
  have inRoom : z₀∈Metric.closedBall (ag.chart i a) ((rg).radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (show (rg).radius a/8≤(rg).radius a by linarith [(rg).positive a]) small)
  have hc := (rg).supported a z₀ inRoom
  have observed : x∈ag.observationBody i := ⟨z₀,subset_tsupport _ (hc.2.1.trans_ne one_ne_zero),rfl⟩
  obtain ⟨seedMark,rep⟩ := nativeClosedAngleMark_onto (markAt x)
  have foot : seedMark.1=x := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  obtain ⟨j,sameBase,hchart,sector⟩ := sectors i x observed seedMark.2
  have inCore : seedMark∈Tg.core j := by
    change (seedMark.1,seedMark.2)∈Tg.core j
    rw [foot]
    exact interior_subset sector
  let c := (Tg.center j:M)
  let key := nativeLiftCoordinates (I:=IM) c seedMark
  have inK : key∈Tg.K j := ⟨seedMark,inCore,rfl⟩
  have paid : Tg.decode j key=markAt x :=
    (nativeLiftDecode_coordinates (I:=IM) c j.val.2.2 seedMark (Tg.source j seedMark inCore)).trans rep
  have invEq : ((ag.chart i).symm : Model→M) = ((extChartAt IM c).symm : Model→M) := by
    rw [←hchart,chartDesc j] <;> rfl
  have fw : (ag.chart i : M→Model) = (extChartAt IM c : M→Model) := by
    rw [←hchart,chartDesc j] <;> rfl
  have zRead : extChartAt IM c x=z₀ := by
    rw [←fw]
    exact (ag.chart i).right_inv (ug.patch_target i hc.1)
  have coordKey : key.1=z₀ := ((Tg.K_point j key inK).2.1.symm).trans
    ((congrArg (fun v : PaidMark n M lowerₚ upperₚ => extChartAt IM c v.1) paid).trans zRead)
  let footY := fun t : Model => (ag.chart i).symm (w.point t)
  let realPhase := fun (t : Model) (k : Fin (n/20)) =>
    masterSlowMap (fundedTorusAxis n) raw (footY t) k / (terminalWidth:ℝ)
  let radial := fun t : Model => (speed (footY t)).val
  have affine : ContDiff ℝ ∞ w.point := by
    change ContDiff ℝ ∞ (fun t : Model => center+(terminalWidth:ℝ) • t)
    exact contDiff_const.add (contDiff_id.const_smul _)
  have chartAtY := (ag.chart i).open_target.mem_nhds (ug.patch_target i hc.1)
  have slowReg := contMDiff_pi_module_iff.mp (masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth)
  have targetOfObs (t:Model) (ht:t∈w.observations) : w.point t∈(ag.chart i).target := by
    have smallT : w.point t∈Metric.ball (ag.chart i a) ((rg).radius a/8) := ht
    have closedT : w.point t∈Metric.closedBall (ag.chart i a) ((rg).radius a) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (show (rg).radius a/8≤(rg).radius a by linarith [(rg).positive a]) smallT)
    exact ug.patch_target i ((rg).supported a (w.point t) closedT).1
  have phaseAt (t:Model) (ht:w.point t∈(ag.chart i).target) : ContDiffAt ℝ ∞ realPhase t := by
    apply contDiffAt_pi.mpr
    intro k
    exact ((((slowReg k).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (ag.smoothChart i))).contDiffOn.contDiffAt ((ag.chart i).open_target.mem_nhds ht)).comp t affine.contDiffAt).div_const _
  have phaseReg := phaseAt y (targetOfObs y hy)
  have phaseSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (innerData).pulsePhase :=
    (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
  have speedSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => (speed x).val) :=
    CriticalEmbedding.Coefficients.NativeStress.incomingPulseMark_smooth
      innerData sampleGraphColumns sampleInitialGraph prior valid carry fields.1 phaseSmooth pulseWidth
  have radAt (t:Model) (ht:w.point t∈(ag.chart i).target) : ContDiffAt ℝ ∞ radial t :=
    ((speedSmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i))).contDiffOn.contDiffAt
      ((ag.chart i).open_target.mem_nhds ht)).comp t affine.contDiffAt
  have radReg := radAt y (targetOfObs y hy)
  let θseed := fun k : Fin (n/20) => (seedMark.2.1 k : ℝ)
  let liftY := fun t : Model => (w.point t,θseed+(realPhase t-realPhase y),radial t)
  have hθ (k : Fin (n/20)) : (θseed k : Real.Angle)=(realPhase y k : Real.Angle) :=
    congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.2.1 k) rep
  have pulseAnchor : radial y=key.2.2 :=
    (congrArg (fun p : PaidMark n M lowerₚ upperₚ => (p.2.2:ℝ)) rep).symm
  have atCenter : liftY y=key := by
    apply Prod.ext coordKey.symm
    apply Prod.ext
    · change θseed+(realPhase y-realPhase y)=θseed
      rw [sub_self,add_zero]
    · exact pulseAnchor
  have liftAt (t:Model) (ht:w.point t∈(ag.chart i).target) : ContDiffAt ℝ ∞ liftY t :=
    affine.contDiffAt.prodMk
      ((contDiffAt_const.add ((phaseAt t ht).sub contDiffAt_const)).prodMk (radAt t ht))
  have hLift := liftAt y (targetOfObs y hy)
  have liftOnV : ContDiffOn ℝ ∞ liftY w.observations :=
    fun t ht => (liftAt t (targetOfObs t ht)).contDiffWithinAt
  let slowXY := fun z : Model => masterSlowMap (fundedTorusAxis n) raw ((ag.chart i).symm z)
  let dsXY := fderiv ℝ slowXY z₀
  let dx := (terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model
  have hp : HasFDerivAt w.point dx y := by
    change HasFDerivAt (fun t : Model => center+(terminalWidth:ℝ) • t) _ y
    apply (hasFDerivAt_const_add_iff center).2
    exact ((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).hasFDerivAt
  have dsmooth : ContDiffAt ℝ ∞ slowXY z₀ :=
    (((masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i))).contDiffOn.contDiffAt chartAtY)
  have angleFun : realPhase=fun t => (terminalWidth:ℝ)⁻¹ • slowXY (w.point t) := by
    funext t k
    change _ / (terminalWidth:ℝ) = (terminalWidth:ℝ)⁻¹ * _
    exact div_eq_inv_mul _ _
  have cancel : (terminalWidth:ℝ)⁻¹ • (dsXY.comp dx)=dsXY := by
    apply ContinuousLinearMap.ext
    intro v
    change (terminalWidth:ℝ)⁻¹ • dsXY ((terminalWidth:ℝ) • v) = dsXY v
    rw [map_smul,smul_smul,inv_mul_cancel₀ terminalWidth.property.ne',one_smul]
  have dp : HasFDerivAt realPhase dsXY y := by
    rw [angleFun,←cancel]
    exact (((dsmooth.differentiableAt (by simp)).hasFDerivAt.comp y hp).const_smul (terminalWidth:ℝ)⁻¹)
  have da : HasFDerivAt (fun t => θseed+(realPhase t-realPhase y)) dsXY y :=
    (hasFDerivAt_const_add_iff θseed).2 ((hasFDerivAt_sub_const_iff (realPhase y)).2 dp)
  have dY : fderiv ℝ liftY y = dx.prod (dsXY.prod (fderiv ℝ radial y)) :=
    (hp.prodMk (da.prodMk ((radReg.differentiableAt (by simp)).hasFDerivAt))).fderiv
  have dsRead : dsXY = fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw
      ((extChartAt IM (Tg.center j:M)).symm z)) key.1 := by
    change fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw ((ag.chart i).symm z)) z₀ = _
    rw [invEq,coordKey]
  have onChart : liftY y∈Tg.smoothDomain j := by
    rw [atCenter]
    exact Tg.K_subset_smoothDomain j inK
  have guard : ∀ᶠ t in 𝓝 y,liftY t∈Tg.smoothDomain j :=
    hLift.continuousAt ((Tg.smoothDomain_open j).mem_nhds onChart)
  have gatheredSmooth : ContDiffAt ℝ ∞ (fun t : Model=>nominal j (liftY t)) y :=
    ((regOpen j).contDiffAt ((Tg.smoothDomain_open j).mem_nhds onChart)).comp y hLift
  have decodedY (t : Model) : Tg.decode j (liftY t)=markAt (footY t) := by
    apply Prod.ext (congrFun invEq (w.point t)).symm
    apply Prod.ext
    · funext k
      change ((θseed k+(realPhase t k-realPhase y k) : ℝ) : Real.Angle)=(realPhase t k : Real.Angle)
      rw [Real.Angle.coe_add,Real.Angle.coe_sub,hθ k]
      abel
    · change projIcc lowerₚ upperₚ _ (speed (footY t)).val=speed (footY t)
      rw [projIcc_val]
  have transport {v₀ v₁ : PaidMark n M lowerₚ upperₚ} (eq : v₀=v₁)
      (h₀ : v₀.1∈(extChartAt IM c).source) (h₁ : v₁.1∈(extChartAt IM c).source) :
      fullMarkRead v₀ (ord j) (frame j v₀.1) h₀ = fullMarkRead v₁ (ord j) (frame j v₁.1) h₁ := by
    subst v₁
    rfl
  have readModel := native_funded_model_on_material_mark
    («ι»:=Tg.ids) (atlas:=ag) (U:=ug) (rooms:=rg) (seeds:=sg)
    (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth)
    (terminalWidth:=terminalWidth) (names:=names) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    material a c center start invEq solved strong ranged marked
  refine ⟨j,key,liftY,sameBase,hchart,inK,paid,atCenter,hLift,?_⟩
  intro gathered
  have translated : ∃ offset : HeldChartMark Model (n/20),
      liftY=(fun _ : Model => offset)+(roomLiftBase i w) := by
    refine ⟨(0,θseed-realPhase y,0),?_⟩
    funext t
    change (w.point t,θseed+(realPhase t-realPhase y),radial t)=
      (0+w.point t,(θseed-realPhase y)+realPhase t,0+radial t)
    exact Prod.ext (zero_add _).symm (Prod.ext (by abel) (zero_add _).symm)
  refine ⟨congrArg (nominal j) atCenter,gatheredSmooth,by simpa only [dsRead] using dY,⟨liftOnV,translated⟩,?_⟩
  filter_upwards [guard] with t ht
  have inTarget : w.point t∈(extChartAt IM c).target := ht.2
  let otherFoot := (extChartAt IM c).symm (w.point t)
  have sameMark : Tg.decode j (liftY t)=markAt otherFoot :=
    (decodedY t).trans (congrArg markAt (congrFun invEq (w.point t)))
  have pulseIn : (liftY t).2.2∈Icc lowerₚ upperₚ := (speed (footY t)).property
  have v := readOpen j (liftY t) ht pulseIn
  have same := transport sameMark ((extChartAt IM c).map_target ht.2)
    ((extChartAt IM c).map_target inTarget)
  obtain ⟨Uout,hU,hName⟩ := (readModel t inTarget).2 (ord j) (frame j otherFoot)
  have eq := (v.trans same).trans hU.symm
  refine ⟨ht,pulseIn,decodedY t,Uout,fun σ => DFunLike.congr_fun eq σ,?_⟩
  exact hName.trans (congrArg (fun v : M =>
    CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
      names (ord j) (Nrm v) (sg.basis a v) (frame j v))
    (congrFun invEq (w.point t))).symm

#print axioms native_funded_grouped_point_germ

include b rawSmooth in
/-- The actual observed model and its smooth same-sector reading have the
same derivative on the true row kernel, through the same output isometry. -/
private theorem native_funded_grouped_kernel_jet
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j))
    (ontoNom : ∀ j key, key∈Tg.K j → Surjective (nominal j key))
    (readOpen : ∀ j key (hk : key∈Tg.smoothDomain j) (_hpulse : key.2.2∈Icc lowerₚ upperₚ),
      nominal j key = fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1)
        ((extChartAt IM (Tg.center j:M)).map_target hk.2))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x=1})
    (a : M) (center : Model) (start : Local) (metric : Model → Str ≃L[ℝ] StrongDual ℝ Str) :
    let i := (rg).chart a
    let pair := groupedWF a center start
    let w := pair.1
    let fr := pair.2
    let model := terminalModelShape material w fr
    (∀ y∈w.observations, ∀ v:Str, v≠0 → 0<metric y v v) →
    (∀ y∈w.observations, DifferentiableAt ℝ model y) →
    ∀ y∈w.observations,
      let x := (ag.chart i).symm (w.point y)
      ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20)) (liftY : Model→HeldChartMark Model (n/20)),
        j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ key∈Tg.K j ∧
        Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
        liftY y=key ∧ ContDiffAt ℝ ∞ liftY y ∧
        let gathered := fun t : Model => nominal j (liftY t)
        gathered y=nominal j key ∧ ContDiffAt ℝ ∞ gathered y ∧
          (∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
            Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
              (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
            ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
              ∀ σ : Str, gathered t σ=Uout (model t σ)) ∧
          Surjective (model y) ∧
          ∃ Lout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
            gathered y=Lout.toContinuousLinearEquiv.toContinuousLinearMap.comp (model y) ∧
              ∀ t σ, σ∈(model y).ker → fderiv ℝ gathered y t σ=Lout (fderiv ℝ model y t σ) := by
  classical
  intro i pair w fr model positive modelDiff y hy x
  obtain ⟨j,key,liftY,baseAt,chartAt',hk,markAt,liftAt,smoothLift,reading⟩ :=
    native_funded_grouped_point_germ (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg)
      (material:=material) (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      (names:=names) (doors:=doors) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      chartDesc sectors ord frame nominal regOpen readOpen solved strong ranged marked a center start y hy
  let gathered := fun t : Model => nominal j (liftY t)
  obtain ⟨atKey,smoothGathered,_,_,nearNamed⟩ := reading
  have hnear : ∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
      Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
        (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
      ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
        ∀ σ : Str, gathered t σ=Uout (model t σ) := by
    filter_upwards [nearNamed] with t ht
    obtain ⟨U,eq,_⟩ := ht.2.2.2
    exact ⟨ht.1,ht.2.1,ht.2.2.1,U,eq⟩
  obtain ⟨Lout,readAt⟩ := hnear.self_of_nhds.2.2.2
  have ontoGathered : Surjective (gathered y) := by
    rw [show gathered y=nominal j key from atKey]
    exact ontoNom j key hk
  have ontoModel : Surjective (model y) := by
    intro v
    obtain ⟨σ,hσ⟩ := ontoGathered (Lout v)
    exact ⟨σ,Lout.injective ((readAt σ).symm.trans hσ)⟩
  have maps : ∀ᶠ t in 𝓝 y, ∃ U : CriticalEmbedding.E qFrame ≃L[ℝ] CriticalEmbedding.E qFrame,
      ∀ σ : Str, gathered t σ=U (model t σ) := by
    filter_upwards [hnear] with t ht
    obtain ⟨U,hU⟩ := ht.2.2.2
    exact ⟨U.toContinuousLinearEquiv,hU⟩
  obtain ⟨L,readL,readKernel⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_kernel_jet_of_local_output_maps
      (metric y) (positive y hy) model gathered y (modelDiff y hy)
      (smoothGathered.differentiableAt (by simp)) ontoModel maps
  have agree (v : CriticalEmbedding.E qFrame) : L v=Lout v := by
    obtain ⟨σ,rfl⟩ := ontoModel v
    exact (readL σ).symm.trans (readAt σ)
  refine ⟨j,key,liftY,baseAt,chartAt',hk,markAt,liftAt,smoothLift,atKey,smoothGathered,
    hnear,ontoModel,Lout,?_,?_⟩
  · exact ContinuousLinearMap.ext (fun σ => readAt σ)
  · exact fun t σ hσ => (readKernel t σ hσ).trans (agree _)

#print axioms native_funded_grouped_kernel_jet

include b rawSmooth in
private theorem native_funded_grouped_paid_jet
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x:M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameReg : ∀ j k, ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j))
    (readOpen : ∀ j key (hk : key∈Tg.smoothDomain j) (_hpulse : key.2.2∈Icc lowerₚ upperₚ),
      nominal j key=fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1)
        ((extChartAt IM (Tg.center j:M)).map_target hk.2))
    (Kname qRad : ℝ) (nomPrice : ∀ j key,key∈Tg.K j → ‖fderiv ℝ (nominal j) key‖≤Kname)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h, tsupport (d h)⊆interior {x | χ h x=1})
    (a : M) (ha : a∈(rg).centers) (center : Model) (start : Local)
    (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ)) :
    let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg)
      (sg:=sg) (names:=names) chartDesc ord frame frameReg refSmooth refImm
    let i := (rg).chart a
    let pair := groupedWF a center start
    let w := pair.1
    let model := terminalModelShape material w pair.2
    let preRad := fun z : Model => (speed ((ag.chart i).symm z)).val
    let radial := fun t : Model => preRad (w.point t)
    let fee := Kname*((terminalWidth:ℝ)+τ*qRad)
    (terminalWidth:ℝ)≤capU.choose →
    JetBudget 1 pulseWidth (ag.chart i).target (Metric.closedBall (ag.chart i a) ((rg).radius a/8)) preRad qRad →
    (∀ y∈w.observations,DifferentiableAt ℝ model y) →
    ∀ y∈w.observations, let x := (ag.chart i).symm (w.point y)
    ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20)) (liftY : Model→HeldChartMark Model (n/20)),
    let named := fun z : Model => let foot := (ag.chart i).symm z
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord j) (Nrm foot) (sg.basis a foot) (frame j foot)
    let chartRead := fun z : Model => (named z).toContinuousLinearEquiv.toContinuousLinearMap
    let action := fun t : Model => chartRead (w.point t)
    let gathered := fun t : Model => nominal j (liftY t)
    let dAngles := fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw
      ((extChartAt IM (Tg.center j:M)).symm z)) key.1
    let frozen := (0 : Model→L[ℝ]Model).prod (dAngles.prod (0 : Model→L[ℝ]ℝ))
    let Dfast := (fderiv ℝ (nominal j) key).comp frozen
    j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ key∈Tg.K j ∧
    Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
    liftY y=key ∧ ContDiffAt ℝ ∞ liftY y ∧ (ContDiffOn ℝ ∞ liftY w.observations ∧ ∃ offset : HeldChartMark Model (n/20), liftY=(fun _ : Model => offset)+(roomLiftBase i w)) ∧
    gathered y=nominal j key ∧ ContDiffAt ℝ ∞ gathered y ∧
    ContDiffAt ℝ ∞ action y ∧ ContDiffOn ℝ ∞ action w.observations ∧ ‖fderiv ℝ action y‖≤1 ∧
    (∃ O : Set Model, IsOpen O ∧ y∈O ∧ EqOn gathered (fun t => (action t).comp (model t)) O ∧
      ∀ t∈O,liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
        Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
          (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t)))) ∧
    fderiv ℝ liftY y=((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).prod
        (dAngles.prod (fderiv ℝ radial y)) ∧
    ‖fderiv ℝ radial y‖≤τ*qRad ∧ ‖fderiv ℝ gathered y-Dfast‖≤fee ∧
    (∀ t σ,σ∈(model y).ker → fderiv ℝ gathered y t σ=action y (fderiv ℝ model y t σ)) ∧
    ∀ (current : Model→Shape) (ηRow : ℝ), DifferentiableAt ℝ current y →
      _root_.dist (physicalShapeJetAt current y) (physicalShapeJetAt model y)<2*ηRow →
      let test := fun t : Model => (action t).comp (current t)
      DifferentiableAt ℝ test y ∧
        _root_.dist (physicalShapeJetAt test y) (nominal j key,Dfast)<4*ηRow+fee ∧
        ∀ t σ,σ∈(current y).ker → fderiv ℝ test y t σ=action y (fderiv ℝ current y t σ) := by
  classical
  intro capU i pair w model preRad radial fee widthSmall radialBill modelDiff y hy x
  obtain ⟨j,key,liftY,baseAt,chartAt',hk,markAt,liftAt,smoothLift,reading⟩ :=
    native_funded_grouped_point_germ (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg)
      (material:=material) (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      (names:=names) (doors:=doors) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      chartDesc sectors ord frame nominal regOpen readOpen solved strong ranged marked a center start y hy
  refine ⟨j,key,liftY,?_⟩
  intro named chartRead action gathered dAngles frozen Dfast
  obtain ⟨atKey,smoothGathered,dLift,liftCert,nearNamed⟩ := reading
  let dx := (terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model
  let dRad := fderiv ℝ radial y
  let dNom := fderiv ℝ (nominal j) key
  have dfLift : fderiv ℝ liftY y=dx.prod (dAngles.prod dRad) := dLift
  have inside : w.point y∈Metric.closedBall (ag.chart i a) ((rg).radius a/8) :=
    Metric.ball_subset_closedBall (show w.point y∈Metric.ball (ag.chart i a) ((rg).radius a/8) from hy)
  have chartZone : w.point y∈(ag.chart i).target := ug.patch_target i
    ((rg).supported a (w.point y) (Metric.closedBall_subset_closedBall
      (show (rg).radius a/8≤(rg).radius a by linarith [(rg).positive a]) inside)).1
  have pointJet : HasFDerivAt w.point dx y := by
    change HasFDerivAt (fun t : Model => center+(terminalWidth:ℝ) • t) _ y
    apply (hasFDerivAt_const_add_iff center).2
    exact ((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).hasFDerivAt
  have pointSmooth : ContDiff ℝ ∞ w.point := by
    change ContDiff ℝ ∞ (fun t : Model => center+(terminalWidth:ℝ) • t)
    exact contDiff_const.add (contDiff_id.const_smul _)
  have affineRead {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (F : Model→Y) (hd : DifferentiableAt ℝ F (w.point y)) :
      fderiv ℝ (fun t => F (w.point t)) y=(terminalWidth:ℝ) • fderiv ℝ F (w.point y) := by
    refine (hd.hasFDerivAt.comp y pointJet).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ F (w.point y) ((terminalWidth:ℝ) • v)=(terminalWidth:ℝ) • fderiv ℝ F (w.point y) v
    exact map_smul _ _ _
  obtain ⟨chartReg,chartFee⟩ := capU.choose_spec.2 a ha j baseAt terminalWidth widthSmall (w.point y) inside
  have actionSmooth : ContDiffAt ℝ ∞ action y := chartReg.comp y pointSmooth.contDiffAt
  have actionOn : ContDiffOn ℝ ∞ action w.observations := by
    intro t ht
    have inPad : w.point t∈Metric.closedBall (ag.chart i a) ((rg).radius a/8) :=
      Metric.ball_subset_closedBall (show w.point t∈Metric.ball (ag.chart i a) ((rg).radius a/8) from ht)
    have here := (capU.choose_spec.2 a ha j baseAt terminalWidth widthSmall (w.point t) inPad).1
    exact (here.comp t pointSmooth.contDiffAt).contDiffWithinAt
  have actionPrice : ‖fderiv ℝ action y‖≤1 := by
    change ‖fderiv ℝ (fun t => chartRead (w.point t)) y‖≤1
    rw [affineRead chartRead (chartReg.differentiableAt (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos terminalWidth.property]
    exact chartFee
  have preRadReg : DifferentiableAt ℝ preRad (w.point y) :=
    (radialBill.1.contDiffAt ((ag.chart i).open_target.mem_nhds chartZone)).differentiableAt_one
  have pfee : (pulseWidth:ℝ)*‖fderiv ℝ preRad (w.point y)‖≤qRad := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using radialBill.2.2 1 le_rfl (w.point y) inside
  have radPrice : ‖dRad‖≤τ*qRad := by
    change ‖fderiv ℝ (fun t => preRad (w.point t)) y‖≤τ*qRad
    rw [affineRead preRad preRadReg,norm_smul,Real.norm_eq_abs,abs_of_pos terminalWidth.property,ratio]
    calc
      _ = ((terminalWidth:ℝ)/(pulseWidth:ℝ))*((pulseWidth:ℝ)*‖fderiv ℝ preRad (w.point y)‖) := by
        field_simp [pulseWidth.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pfee (div_nonneg terminalWidth.property.le pulseWidth.property.le)
  have nearRead : ∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
      Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
        (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
      gathered t=(action t).comp (model t) := by
    filter_upwards [nearNamed] with t ht
    obtain ⟨Ut,readUt,nameUt⟩ := ht.2.2.2
    subst Ut
    exact ⟨ht.1,ht.2.1,ht.2.2.1,ContinuousLinearMap.ext (fun σ => readUt σ)⟩
  have whole : gathered =ᶠ[𝓝 y] fun t => (action t).comp (model t) := nearRead.mono (fun _ ht => ht.2.2.2)
  obtain ⟨O,subO,openO,atO⟩ := eventually_nhds_iff.mp nearRead
  have sameOn : EqOn gathered (fun t => (action t).comp (model t)) O := fun t h => (subO t h).2.2.2
  have unit : ‖action y‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul] using ((named (w.point y)).norm_map v).le
  let remainder := dx.prod ((0 : Model→L[ℝ](Fin (n/20)→ℝ)).prod dRad)
  have hg : DifferentiableAt ℝ (nominal j) (liftY y) := by
    rw [liftAt]
    exact ((regOpen j).contDiffAt ((Tg.smoothDomain_open j).mem_nhds
      (Tg.K_subset_smoothDomain j hk))).differentiableAt (by simp)
  have deriv : fderiv ℝ gathered y=dNom.comp (fderiv ℝ liftY y) := by
    simpa only [dNom,liftAt] using (hg.hasFDerivAt.comp y
      (smoothLift.differentiableAt (by simp)).hasFDerivAt).fderiv
  have split : fderiv ℝ gathered y-Dfast=dNom.comp remainder := by
    rw [deriv,dfLift]
    apply ContinuousLinearMap.ext
    intro v
    change dNom ((terminalWidth:ℝ) • v,(dAngles v,dRad v))-dNom (0,(dAngles v,0)) =
      dNom ((terminalWidth:ℝ) • v,(0,dRad v))
    rw [←map_sub]
    exact congrArg dNom (Prod.ext (sub_zero _) (Prod.ext (sub_self _) (sub_zero _)))
  have radNN : 0≤τ*qRad := (norm_nonneg dRad).trans radPrice
  have xprice : ‖dx‖≤(terminalWidth:ℝ) := by
    change ‖(terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos terminalWidth.property]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le terminalWidth.property.le).trans_eq (mul_one _)
  have movePrice : ‖remainder‖≤(terminalWidth:ℝ)+τ*qRad := by
    simpa only [remainder,ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero,
      max_eq_right (norm_nonneg dRad)] using
        (max_le (xprice.trans (le_add_of_nonneg_right radNN))
        (radPrice.trans (le_add_of_nonneg_left terminalWidth.property.le)))
  have kprice : ‖dNom‖≤Kname := nomPrice j key hk
  have fastError : ‖fderiv ℝ gathered y-Dfast‖≤fee := by
    rw [split]
    exact (dNom.opNorm_comp_le remainder).trans
      (mul_le_mul kprice movePrice (norm_nonneg remainder) ((norm_nonneg dNom).trans kprice))
  have kerModel := CriticalEmbedding.Installation.TerminalSampledShape.native_kernel_jet_of_output_germ
    model gathered action y (modelDiff y hy) (actionSmooth.differentiableAt (by simp)) whole
  refine ⟨baseAt,chartAt',hk,markAt,liftAt,smoothLift,liftCert,atKey,smoothGathered,actionSmooth,actionOn,actionPrice,
    ?_,dfLift,radPrice,fastError,kerModel,?_⟩
  · refine ⟨O,openO,atO,sameOn,?_⟩
    intro t ht
    exact ⟨(subO t ht).1,(subO t ht).2.1,(subO t ht).2.2.1⟩
  · intro current ηRow dCurrent gap test
    obtain ⟨dtest,priced,ker⟩ := CriticalEmbedding.Installation.TerminalSampledShape.native_changed_row_test_jet
      model gathered current action y Dfast ηRow fee (modelDiff y hy) dCurrent
      (actionSmooth.differentiableAt (by simp)) unit actionPrice whole gap fastError
    refine ⟨dtest,?_,ker⟩
    change _root_.dist (test y,fderiv ℝ test y) (nominal j key,Dfast)<4*ηRow+fee
    rw [←show gathered y=nominal j key from atKey]
    exact priced

#print axioms native_funded_grouped_paid_jet


section InstalledCutoff

variable {place width pulseWidth terminalWidth doors rawSmooth core copies}

/-- The installed correction on the chosen last map pays the physical cutoff at its actual slope. -/
theorem OriginalInstalledCorrectionAt.chartHistoryTensor_le
    {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ → ℝ} {hα : ∀ j, 0 < analytic j}
    {guard : ℝ} {hg : 0 < guard}
    (receipt : OriginalInstalledCorrectionAt (atlas:=atlas) (hh:=hh) (place:=place)
      (seed:=seed) (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg)) :
    ∀ i, ∀ z ∈ tsupport (atlas.cutoff i), ‖chartHistoryTensor g αt Fout (atlas.chart i) z‖ ≤
      installedQuarticAmplitude atlas blocks analytic guard hg := by
  obtain ⟨_,jets,_⟩ := receipt (fun _ => 0)
  apply chartHistoryTensor_le_of_native_cutoff atlas g Fout αt _ (fun _ => 0) terminalWidth
  intro i y hy
  simpa only [norm_iteratedFDeriv_zero] using jets i y hy 0 (Nat.zero_le _)

#print axioms OriginalInstalledCorrectionAt.chartHistoryTensor_le

/-- Endpoint data on the map, widths and blocks elected by one installation. -/
structure NativeInstalledEndpointData (blocks : PhysicalTransferBlocks atlas)
    (analytic : ℕ→ℝ) (hα : ∀ j, 0<analytic j) (guard : ℝ) (hg : 0<guard)
    (grade : ℕ) (L₀ α₀ : ℝ) : Prop where
  entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
  installedHeight : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
  firstTable : OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks analytic guard hg)
  feedback : OriginalMeasuredFeedbackAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (guard:=guard) (hg:=hg) grade L₀ α₀

/-- The saved installation gives the embedded metric start on its literal terminal map. -/
theorem NativeInstalledEndpointData.embedded_start
    {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ→ℝ} {hα : ∀ j,0<analytic j}
    {guard : ℝ} {hg : 0<guard} {«G» : ℕ} {L₀ α₀ : ℝ}
    (data : NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
      (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg «G» L₀ α₀) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
        (guard:=guard) (hg:=hg) (fun x => s • height x) cb db Fout terminalWidth αt := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  obtain ⟨smooth,⟨installed,len,_,_⟩,heightAt⟩ := data.installedHeight
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ samplePhysicalGraph = (fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨smooth,closed,margin,?_,data.entrance⟩
  rw [← exactHeight]
  exact ⟨installed,len.symm ▸ (by omega : 2≤bCount+2)⟩

#print axioms NativeInstalledEndpointData.embedded_start

/-- Request the full first feedback order before electing the installed history. Its block
prices then pay the correction at the original state for any later chart centers. -/
theorem NativeInstalledEndpointData.first_quartic_at_preordered
    {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ→ℝ} {hα : ∀ k,0<analytic k}
    {guard : ℝ} {hg : 0<guard} {L₀ α₀ : ℝ} {comparison velocity : ℕ→ℝ≥0}
    (requestedJ : ℕ)
    (data : let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
            let j := max 1 (max requestedJ (need+1))
            let «G» := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
            NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
              (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg «G» L₀ α₀)
    (book : ObservedQuarticBlockPrices blocks comparison velocity) (centers : «ι»→Model) :
    let entry := installedQuarticAmplitude atlas blocks analytic guard hg
    let spec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) entry spec.1 spec.2.1
    ∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤analytic k) ∧ budget 0=analytic 0 ∧
      installedQuarticAmplitude atlas blocks budget guard hg=entry ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard hg ∧
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 start ∧
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ guard 0
        (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) start := by
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let «G» := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  have full : firstMeasuredFeedbackOrder blocks «G» 0 =
      quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0) := by
    apply firstMeasuredFeedbackOrder_full blocks
    rw [(book.prices 1).1]
    change need ≤ «G»
    have enough : need ≤ j := ((Nat.le_succ need).trans (le_max_right requestedJ (need+1))).trans
      (le_max_right 1 (max requestedJ (need+1)))
    exact (enough.trans (Nat.le_succ j)).trans (le_max_left _ _)
  exact (data.feedback.installed_first_quartic data.entrance full).2 centers

#print axioms NativeInstalledEndpointData.first_quartic_at_preordered

end InstalledCutoff

/-- The final width, slope, smooth map and physical metric estimate of the same installation. -/
abbrev native_installed_stage_data (entry : ℝ) : Prop :=
  (terminalWidth:ℝ)≤1 ∧ 0<αt ∧ αt≤1 ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
    ∀ i, ∀ z ∈ tsupport (ag.cutoff i), ‖chartHistoryTensor g αt Fout (ag.chart i) z‖ ≤ entry

#print axioms native_installed_stage_data

/-- The actual funded-room conclusion, including one fixed selector before all updates. -/
private abbrev native_funded_room_history_result
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (starts : Tg.ids → Model → Local) (j : ℕ) (ηRow r tol Kname qRad : ℝ)
    (high : ℕ → ℕ → ℝ) (fullPrice : Option (↥(rg).centers → ℝ) := none) : Prop :=
    ∃ part : SmoothPartitionOfUnity (↥(rg).centers) IM M (univ : Set M),
      (part.IsSubordinate (fun l => (ag.chart ((rg).chart l.val)).source ∩
        (ag.chart ((rg).chart l.val)) ⁻¹' Metric.ball (ag.chart ((rg).chart l.val) l.val) ((rg).radius l.val/8)) ∧
        ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part l x))) ∧
      (∀ x : M, ∑ l,part l x=1) ∧
      ∀ mOrd NOrd : ℕ,
      let Hu := high mOrd NOrd
      ∀ (centers : Tg.ids → Model) (l : ↥(rg).centers),
      let i := (rg).chart l.val
      let ctr := centers i
      let ep := ag.nativeCharts centers terminalWidth i
      let w := (groupedWF l.val ctr (starts i ctr)).1
      let fr := (groupedWF l.val ctr (starts i ctr)).2
      let V := w.observations
      let K := ep '' tsupport (part l)
      let f₀ := nativeReferenceMap ag centers terminalWidth Fout i
      let ef := terminalCarrierFrame w fr
      let gainF := terminalHeldStrength fr w.C
      let readCore := fun (met : Model → Str ≃L[ℝ] StrongDual ℝ Str)
          (Jg : Str ≃ₗ[ℝ] SymmetricSquare Model) =>
        ∀ (y : Model) (_ : y∈V) (j' : Tg.ids) (key : HeldChartMark Model (n/20))
          (hk : key∈Tg.K j') (_ : (Tg.center j':M)=(Tg.center i:M))
          (_ : (Tg.decode j' key).1=ep.symm y) (u v : Str),
          met y u v = stressMetricForm g (Tg.decode j' key).1
            ((originalChartTensorEquiv Jg (Tg.K_point j' key hk).1).symm u)
            ((originalChartTensorEquiv Jg (Tg.K_point j' key hk).1).symm v)
      ∃ metric : Model → Str ≃L[ℝ] StrongDual ℝ Str,
        ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) V ∧
        (∀ y∈V,∀ v : Str,v≠0 → 0<metric y v v) ∧
        ∀ rawForce : Model → StrongDual ℝ Str,ContDiffOn ℝ ∞ rawForce V →
        let force := fun y => part l (ep.symm y) • rawForce y
        ∃ (old : NormalMeanChart Str qFrame Fout ep ((terminalWidth:ℝ)*αt)) (pad : ℝ),
          0<pad ∧ thickening pad K⊆old.domain ∧ V⊆old.domain ∧ old.domain⊆V ∧
          old.support=K ∧ old.stress=material ∧ old.metric=metric ∧ readCore old.metric old.stress ∧ old.forcing=force ∧
          old.frame=(fun y => (ef y).comp (gainF y)) ∧ old.row=physicalMaterialShapeRow material αt f₀ ef gainF ∧
          EqOn old.row (terminalPhysicalShape material w fr) V ∧
          EqOn (fun y => old.row y-terminalModelShape material w fr y)
            (fun y => terminalTensorStressRead material (shapeResidual w fr y)) V ∧
          (let lowJet := ∀ (_ : 1≤j) x∈V,
            DifferentiableAt ℝ (terminalModelShape material w fr) x ∧
            _root_.dist (physicalShapeJetAt old.row x) (physicalShapeJetAt (terminalModelShape material w fr) x) ≤
              ‖terminalTensorStressRead (q:=qFrame) material‖*tol
           match fullPrice with
           | none => lowJet
           | some price => lowJet ∧ Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet
               j V αt f₀ (price l)) ∧
        ∃ (sectorAt : (y:Model) → y∈V → Tg.ids)
          (keyAt : (y:Model) → y∈V → HeldChartMark Model (n/20))
          (liftAtChart : (y:Model) → y∈V → Model → HeldChartMark Model (n/20)),
        ((∀ (y:Model) (hy:y∈V),
          (sectorAt y hy).val.1=i.val.1 ∧ ag.chart (sectorAt y hy)=ag.chart i ∧
          keyAt y hy∈Tg.K (sectorAt y hy) ∧
          Tg.decode (sectorAt y hy) (keyAt y hy)=registeredPhysicalPaidMark «D» raw
            ((ag.chart i).symm (w.point y)) (terminalWidth:ℝ)
            (speed ((ag.chart i).symm (w.point y))) ∧
          liftAtChart y hy y=keyAt y hy ∧ (ContDiffOn ℝ ∞ (liftAtChart y hy) V ∧ ∃ offset : HeldChartMark Model (n/20), liftAtChart y hy=(fun _ : Model=>offset)+(roomLiftBase i w))) ∧
          (∀ (Jraw : ℕ), (Jraw+1)+1≤NOrd → ∀ (Kbuf : Set Model), IsCompact Kbuf → Kbuf⊆V →
          ∃ Kraw : ℝ, 1≤Kraw ∧
          ∀ (state : PhysicalIterationState (n:=n) (M:=M)), ‖state.low ag centers terminalWidth‖≤r →
          ∀ (β : ℝ),0<β → β≤1 → 2*β≤ag.radius → ∀ D₀ : SymmetricTensorSection (I:=IM)(M:=M),
          let pair := smoothedCorrectionPair mOrd ((terminalWidth:ℝ)*β) ag.part ag.chart ag.cutoff state.position D₀
          let Fbar := installedPosition Fout pair.1 ((terminalWidth:ℝ)*αt)
          let fbar := nativeReferenceMap ag centers terminalWidth Fbar i
          let moved := carrierTransportedFrame f₀ fbar ef
          let cur := physicalMaterialShapeRow material αt fbar moved gainF
          ∀ (x:Model) (hx:x∈V),
          let test := fun t : Model => ((roomNamedAction ord frame l.val i w (sectorAt x hx)) t).comp (cur t)
          ∀ k,1≤k → k≤Jraw+1 → ∀ y∈Kbuf, β^k*‖iteratedFDeriv ℝ k
              (fun t : Model => (liftAtChart x hx t,(test t,fderiv ℝ test t))) y‖≤Kraw)) ∧
        ∀ (state : PhysicalIterationState (n:=n) (M:=M)), ‖state.low ag centers terminalWidth‖≤r →
        ∀ (b₀ : ℝ),0<b₀ → b₀≤1 → 2*b₀≤ag.radius → ∀ D₀ : SymmetricTensorSection (I:=IM) (M:=M),
        let pair := smoothedCorrectionPair mOrd ((terminalWidth:ℝ)*b₀) ag.part ag.chart ag.cutoff state.position D₀
        let Fbar := installedPosition Fout pair.1 ((terminalWidth:ℝ)*αt)
        let fbar := nativeReferenceMap ag centers terminalWidth Fbar i
        let moved := carrierTransportedFrame f₀ fbar ef
        ∃ upd : NormalMeanChart Str qFrame Fbar ep ((terminalWidth:ℝ)*αt),
          V⊆upd.domain ∧ upd.domain⊆old.domain ∧ upd.support=old.support ∧
          upd.stress=old.stress ∧ upd.metric=old.metric ∧ readCore upd.metric upd.stress ∧ upd.forcing=old.forcing ∧
          upd.frame=(fun y => (moved y).comp (gainF y)) ∧ upd.row=physicalMaterialShapeRow material αt fbar moved gainF ∧
          ∀ (x:Model) (hx:x∈V), (‖upd.row x-old.row x‖<ηRow ∧ ‖fderiv ℝ upd.row x-fderiv ℝ old.row x‖<ηRow) ∧
            (∀ d≤NOrd,b₀^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (αt⁻¹ • (fbar-f₀))) x‖≤Hu) ∧
            (∀ _ : 1≤j, _root_.dist (physicalShapeJetAt upd.row x)
              (physicalShapeJetAt (terminalModelShape material w fr) x)<2*ηRow ∧
              ∃ (gidx:Tg.ids) (key:HeldChartMark Model (n/20)) (liftY:Model→HeldChartMark Model (n/20)),
              let named := fun t : Model => let foot := (ag.chart i).symm (w.point t)
                CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
                  names (ord gidx) (Nrm foot) (sg.basis l.val foot) (frame gidx foot)
              let action := fun t : Model => (named t).toContinuousLinearEquiv.toContinuousLinearMap
              let test := fun t : Model => (action t).comp (upd.row t)
              let β := fderiv ℝ (fun z₀ : Model => masterSlowMap (fundedTorusAxis n) raw
                ((extChartAt IM (Tg.center gidx:M)).symm z₀)) key.1
              let fast := (fderiv ℝ (nom gidx) key).comp
                ((0 : Model→L[ℝ]Model).prod (β.prod (0 : Model→L[ℝ]ℝ)))
              gidx=sectorAt x hx ∧ key=keyAt x hx ∧ liftY=liftAtChart x hx ∧
              gidx.val.1=i.val.1 ∧ ag.chart gidx=ag.chart i ∧ key∈Tg.K gidx ∧
              Tg.decode gidx key=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point x))
                (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point x))) ∧
              liftY x=key ∧ ContDiffOn ℝ ∞ liftY V ∧ ContDiffOn ℝ ∞ test V ∧
              DifferentiableAt ℝ test x ∧
              (∀ d₀ σ,σ∈(upd.row x).ker →
                fderiv ℝ test x d₀ σ=action x (fderiv ℝ upd.row x d₀ σ)) ∧
              (∀ ρCell δCell:ℝ,4*ηRow+Kname*((terminalWidth:ℝ)+τ*qRad)≤min ρCell δCell →
                ‖test x-nom gidx key‖<min ρCell δCell ∧ ‖fderiv ℝ test x-fast‖<ρCell) ∧
              ContDiffOn ℝ ∞ (fun t : Model => (liftY t,(test t,fderiv ℝ test t))) V ∧
              ∀ y∈V,Surjective (test y) ∧
                (∀ v : Str,upd.row y v=(named y).symm (test y v)) ∧
                ∀ (h : Model) (v : Str),v∈(test y).ker →
                  fderiv ℝ upd.row y h v=(named y).symm (fderiv ℝ test y h v))

include b rawSmooth hh in
/-- The same elected packet and prepaid shape readings supply every actual
funded room, with one common nominal floor and one radius for all room fibers. -/
private theorem native_funded_grouped_mean_rooms
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (nom : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regNom : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.K i))
    (ontoNom : ∀ i x, x∈Tg.K i → Surjective (nom i x))
    (fullNom : ∀ i key (hk : key∈Tg.K i), nom i key =
      fullMarkRead (Tg.decode i key) (ord i) (frame i (Tg.decode i key).1) (Tg.K_point i key hk).1)
    (regOpen : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (readOpen : ∀ i key (hk:key∈Tg.smoothDomain i) (_hpulse:key.2.2∈Icc lowerₚ upperₚ),
      nom i key=fullMarkRead (Tg.decode i key) (ord i) (frame i (Tg.decode i key).1)
        ((extChartAt IM (Tg.center i:M)).map_target hk.2))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (baseSel : Installation.FiniteInstallationFamily.Scale) (pulseBelow : (pulseWidth:ℝ)≤baseSel)
    (Lbook aBook rBase ηRow : ℝ) (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
    (book : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase) (hηRow : 0<ηRow)
    (j : ℕ) (oneGrade : 1≤j) (order : j+1≤J) (L B₀ low : ℝ) (hL : 0<L) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : Tg.ids → HistoryPrices) (fees : Tg.ids → FundedShapeCaps)
    (regular : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ h)) (ranged : ∀ h,range (χ h)⊆Icc 0 1)
    (outer : ∀ h,tsupport (d h)⊆interior {x | ds h x=1})
    (layer : ∀ h,tsupport (d h)⊆interior {x | χ h x=1} ∧ tsupport (χ h)⊆interior {x | ds h x=1})
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre) (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (relative : ∀ x v, |originalResidual g Fout x v v|≤(1/2:ℝ)*g.inner x v v)
    (source : ∀ centers : Tg.ids → Model, NativeReferenceSecondThird ag centers terminalWidth (1/2) Fout)
    (rateO : sampleSlopes=(fun k => L*(width k:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) (small : (terminalWidth:ℝ)≤1) (posCharge : 0<charge)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (starts : Tg.ids → Model → Local)
    (components : ∀ i ctr,
      FundedReferenceWindowAt («ι»:=Tg.ids) (atlas:=ag) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=ug) (J:=J)
        (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i ctr (starts i ctr) j (hist i) (fees i) divided)
    (reads : ∀ i, PrefixChartReadings innerData samplePaidColumns samplePhysicalGraph (ag.chart i) (ug.patch i) J
      width pulseWidth sampleSlopes αp L B₀ low column cap)
    (axesAt : ∀ l : ↥(rg).centers,
      let i := (rg).chart l.val
      let e := ag.chart i
      let Ω := Metric.ball (e l.val) ((rg).radius l.val/4)
      let axis := fun (k : Fin qFrame) x => (sg.critical l.val (e.symm x)
        (EuclideanSpace.basisFun (Fin qFrame) ℝ k)).val
      let cd := (innerData).inChart e
      let cb := (samplePaidColumns).inChart e
      let past := ordinaryPrefix (n:=n) cd cb (samplePhysicalGraph ∘ (e.symm : Model→M)) width sampleSlopes bCount
      let post := pulseStep (n:=n) cd cb past pulseWidth αp
      (∀ k,ContDiffOn ℝ ∞ (post.read (axis k)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis k)) axes) ∧
      (∀ k (S : Set Model), S⊆Ω → JetBudget J pulseWidth Ω S (fraction k ∘ (e.symm : Model→M)) 2)) (saveNormal : Bool := false) :
    let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
    let Kname := nomTicket.choose
    let radialTicket := native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) (max 1 j)
      padM compactPad inChartPad seenPad (innerData).pulsePhase
      ((contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)) weight fields.1
      (fun k x => (fields.2.1 k x).2)
    let qRad := radialTicket.choose
    let rRad := radialTicket.choose_spec.2.choose
    let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg)
      (sg:=sg) (names:=names) chartDesc ord frame frameOn refSmooth refImm
    let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
      (M:=M) («ι»:=Tg.ids) (q:=qFrame) material Tg.K Tg.compactK nom
      (fun i => (regNom i).continuousOn) ontoNom
    let αCore := purchased.choose
    let kp := purchased.choose_spec.2
    let κ := kp.choose
    let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne book (by norm_num) hηRow
    let r := atLow.choose
    let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) material‖))
    let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
    let roomTable := fun l : ↥(rg).centers => terminalFourierChartData (Th zeroTime) ((ag.chart ((rg).chart l.val)).symm : Model→M)
    let roomDebit := fun l : ↥(rg).centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart ((rg).chart l.val)).symm : Model→M)
    let roomMaterialAt := fun l : ↥(rg).centers => funded_original_room_material
      (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
      (atlas:=ag) (U:=ug) (rooms:=rg) (rawSmooth:=rawSmooth) (charge:=charge) l.val hn hz posCharge
    let shapePay := CriticalEmbedding.Installation.TerminalSampledShape.funded_dependent_room_shape_readings
      (Donor:=Fin bCount) (Copy:=Fin 2) roomTable roomDebit (fun l=>(roomMaterialAt l).choose)
      j qFrame tol gain gainTol (lt_min (half_pos kp.choose_spec.1) (div_pos hηRow (by positivity))) hGain
    let prices := fun l : ↥(rg).centers => fundedShapePrices (fees ((rg).chart l.val)) (hist ((rg).chart l.val))
      j bCount qFrame B₀ low hlow column divided axes 2
    let lowBuy := fun l : ↥(rg).centers => exists_funded_low_shape_columns
      (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame) (Reg:=Register n)
      (Lab:=Endpoint.InvoicePrimitives.physicalTerminalLabels (Hdebit ε (fun _=>1) 1 1 1)) (Donor:=Fin bCount) (Copy:=Fin 2) (prices l)
    ∀ large : shapePay.choose≤strength,
    let late := shapePay.choose_spec.2 strength large prices
    cap≤late.choose → τ≤late.choose → αt≤late.choose →
    (∀ l : ↥(rg).centers,αt*((prices l).firsts:ℝ)≤(prices l).elliptic/6) →
    τ*(2*(1+(2:ℝ))*(axes:ℝ))≤1 →
    (∀ l : ↥(rg).centers,αt≤(lowBuy l).choose) →
    (∀ l : ↥(rg).centers,αt*(lowBuy l).choose_spec.2.choose≤1) →
    (baseSel:ℝ)≤rRad → (terminalWidth:ℝ)≤capU.choose →
    native_funded_room_history_result
      (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (material:=material)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      ord frame nom starts j ηRow r tol Kname qRad
      (fun mOrd NOrd => (atLow.choose_spec.2.2 mOrd NOrd).choose)
      (if saveNormal then some (fun l : ↥(rg).centers =>
        let i := (rg).chart l.val
        let S₀ := (roomMaterialAt l).choose
        Installation.TerminalSampledShape.nativeFundedFullNormalJetPrice (Register n) j S₀.compact S₀.openSet
          (materialPhase (roomTable l) (roomDebit l))
          (recipeRowPhase names innerData ((ag.chart i).symm : Model → M)) (prices l)
          strength (late.choose_spec.2.2.choose l) tol qRad) else none) := by
  classical
  intro nomTicket Kname radialTicket qRad rRad capU purchased αCore kp κ atLow r tol
    zeroTime roomTable roomDebit roomMaterialAt shapePay prices lowBuy
    large late oldAtCut tauAtCut muAtCut polar lowRatio lowAmp lowReader bRad widthNamed
  obtain ⟨part,sub,total,domains⟩ := native_funded_room_sampling_domains (atlas:=ag) (U:=ug) rg
  refine ⟨part,sub,total,?_⟩
  intro mOrd NOrd
  let orders := atLow.choose_spec.2.2 mOrd NOrd
  intro Hu centers l i ctr ep w fr V K f₀ ef gainF readCore
  have geometry := domains centers terminalWidth l (fun _ : Model => (0 : StrongDual ℝ Str)) contDiffOn_const
  obtain ⟨zObs,hzObs,openV,observed,inTarget,compactK,bodyK,_,_⟩ := geometry
  have parentSource : (ag.chart i).source ⊆ (extChartAt IM (Tg.center i:M)).source := by
    rw [chartDesc i,extChartAt_source]
    intro x hx
    exact hx.1
  have src : MapsTo (ep.symm : Model→M) V (extChartAt IM (Tg.center i:M)).source :=
    fun _ hy => parentSource (ep.map_target (inTarget hy))
  obtain ⟨metric,metReg,metPos,coreAt⟩ := native_updated_room_core_metric
    (b:=b) («D»:=«D») (g:=g) (material:=material) Tg i ep V openV
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) ctr terminalWidth) inTarget src
  refine ⟨metric,metReg,metPos,?_⟩
  intro rawForce rawReg force
  obtain ⟨_,_,_,_,_,_,_,forceReg,off⟩ := domains centers terminalWidth l rawForce rawReg
  have hxApp := funded_applied_last_waveform_at_room
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rg) (seeds:=sg) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=ug) (J:=J)
    (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
    l.val ctr (starts i ctr) j order L B₀ low hL hlow column divided axes (hist i) (fees i)
    regular ranged outer layer solved hn hz smoothPre smoothEnd rateO rateP rateT ratio oneP posCharge
    (components i ctr) (reads i) (axesAt l).1 (axesAt l).2 (polar l)
  obtain ⟨H,Sl,hK,hO,hI,appAt⟩ := hxApp
  obtain ⟨app,hwindow,hfr,hSame,frameReg,strengthReg,lowCols⟩ := appAt zObs hzObs
  have hw : app.window=w := hwindow
  have hf : app.frame=fr := hfr
  have hCenter : app.window.center=ctr := by rw [hw] <;> rfl
  have muEq : app.window.μ=αt := by rw [hw] <;> rfl
  let inv := ((ag.chart i).symm : Model → M)
  let Hc := terminalDebitChartData H₁ inv
  let bg : Endpoint.TerminalBackground (Fin bCount) Model :=
    ⟨Hc.ordinaryWeight,Hc.pulseAmplitude,Hc.pulseEnergy,ratios,rp⟩
  let pref := historyDebit (n:=n) innerData samplePaidColumns samplePhysicalGraph width sampleSlopes pulseWidth αp
  let finalDebit : Phase1.CovariantTwoTensorField n M := fun x =>
    ((sampleFourierTable).install H₁).family A x - ∑ k ∈ Finset.range (bCount+1),pref k x
  let allD := fun k : ℕ => if k=bCount+1 then finalDebit else pref k
  let allSl := fun k : ℕ => if k=bCount+1 then αt else historySlope sampleSlopes αp k
  have stageEq : path (bCount+1+1)=Fout := if_neg (by omega)
  obtain ⟨readForApp,readerForApp⟩ := late.choose_spec.2.2.choose_spec.2 l Sl
    (hK.trans (roomMaterialAt l).choose_spec.1.symm) (hO.trans (roomMaterialAt l).choose_spec.2.1.symm)
    (hI.trans (roomMaterialAt l).choose_spec.2.2.symm)
    bg rt (hist i) app.window A app.geometry
    (by rw [hw]; exact oldAtCut) (by rw [hw]; exact tauAtCut) (by rw [hw]; exact muAtCut)
    app.frame app.shape
  have two := lowCols oneGrade lowRatio (lowAmp l) (lowReader l)
  have atModel := native_funded_grouped_point_fit
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (material:=material)
    (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    chartDesc sectors ord frame nom fullNom solved (shapePay.choose_spec.1.trans large)
    ranged (fun h => (layer h).1) l.val ctr (starts i ctr) αCore purchased.choose_spec.1.le
  have fits : ∀ y∈app.window.observations, ∃ (j' : Tg.ids) (key : HeldChartMark Model (n/20))
      (uOut : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame),
      key∈Tg.K j' ∧ ‖uOut.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (terminalModelShape material app.window app.frame y)-nom j' key‖≤αCore := by
    intro y hy
    obtain ⟨j',key,uOut,_,hk,_,_,err⟩ := atModel y (by simpa only [hw] using hy)
    exact ⟨j',key,uOut,hk,by simpa only [hw,hf] using err⟩
  have shiftEq : (fun y : Model => lastWaveOffset app.window.center ctr terminalWidth+y)=id := by
    funext y
    simp only [hCenter,lastWaveOffset,sub_self,smul_zero,zero_add,id_eq]
  have dom : MapsTo (fun y : Model => lastWaveOffset app.window.center ctr terminalWidth+y) V app.window.domain := by
    rw [shiftEq,hw]
    exact fun _ hx => hx
  have seen : MapsTo (fun y : Model => lastWaveOffset app.window.center ctr terminalWidth+y) V app.window.observations := by
    rw [shiftEq,hw]
    exact fun _ hx => hx
  have result := orders.choose_spec.2 centers terminalWidth small path i zObs allD allSl (roomTable l)
    (bg.install (roomDebit l) rt) (Endpoint.terminalMaterialWithBackground Sl bg rt) (hist i) (prices l)
    strength A 0 cap (pulseWidth:ℝ) app frameReg strengthReg two
    (by rw [stageEq]; exact smoothEnd) (by rw [stageEq]; exact relative)
    (by rw [stageEq]; exact source centers) tol gain gainTol readForApp (min_le_left _ _) fits
    V V K openV Subset.rfl inTarget compactK bodyK observed dom seen metric force metReg metPos forceReg off
  simp only [stageEq,muEq,shiftEq,Function.comp_id] at result
  simp only [hw,hf] at result
  obtain ⟨old,pad,hpad,thick,vOld,oldV,suppOld,sOld,metOld,forceOld,frameOld,rowOld,applyState⟩ := result
  have physAt := CriticalEmbedding.Installation.TerminalSampledShape.native_same_center_performed_physical_row
    ag material centers terminalWidth path i app hCenter
  simp only [stageEq,muEq,hw,hf] at physAt
  have exactRow : EqOn old.row (terminalPhysicalShape material w fr) V := by
    rw [rowOld]
    exact fun y hy => (physAt y hy).1
  have ab (y) (hy : y∈app.window.domain) : (terminalCarrierReader app.window app.frame y).comp
      (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) y)).starProjection =
      terminalCarrierReader app.window app.frame y := by
    simpa only [terminalCarrierReader,app.geometry.strength] using readForApp.2.2.1 y hy
  have residualEq := terminalPhysicalShape_difference material app.window app.frame app.shape.valid.μ_pos ab
  have err := terminalPhysicalShape_errorJets material app.window app.frame app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed tol readForApp.1 ab
  simp only [hw,hf] at residualEq err
  let model := terminalModelShape material w fr
  let readCost := ‖terminalTensorStressRead (q:=qFrame) material‖
  have hden : 0<1+readCost := by dsimp only [readCost]; positivity
  have htol : 0<tol := lt_min (half_pos kp.choose_spec.1) (div_pos hηRow hden)
  have hprice : readCost*tol≤ηRow := calc
    readCost*tol = tol*readCost := mul_comm _ _
    _ ≤ tol*(1+readCost) := mul_le_mul_of_nonneg_left (by linarith) htol.le
    _ ≤ ηRow := (le_div_iff₀ hden).mp (show tol≤ηRow/(1+readCost) from min_le_right _ _)
  have paidJet : ∀ (_ : 1≤j) x∈V, DifferentiableAt ℝ model x ∧
      _root_.dist (physicalShapeJetAt old.row x) (physicalShapeJetAt model x) ≤ readCost*tol := by
    intro one x hx
    let real := terminalPhysicalShape material w fr
    let delta := fun y => real y-model y
    have hnear := exactRow.eventuallyEq_of_mem (openV.mem_nhds hx)
    have dr : DifferentiableAt ℝ real x :=
      ((old.rowSmooth.contDiffAt (old.openDomain.mem_nhds (vOld hx))).differentiableAt
        (by simp)).congr_of_eventuallyEq hnear.symm
    have h1 : (1 : ℕ∞ω) ≤ j := by exact_mod_cast one
    have dd : DifferentiableAt ℝ delta x :=
      ((err.1.of_le h1).contDiffAt (openV.mem_nhds hx)).differentiableAt_one
    have rhs : model = fun y => real y-delta y := by funext y; dsimp only [delta]; abel
    have dm : DifferentiableAt ℝ model x := by rw [rhs]; exact dr.sub dd
    refine ⟨dm,?_⟩
    have sub : fderiv ℝ real x-fderiv ℝ model x=fderiv ℝ delta x :=
      (dr.hasFDerivAt.sub dm.hasFDerivAt).fderiv.symm
    change max (_root_.dist (old.row x) (model x)) (_root_.dist (fderiv ℝ old.row x) (fderiv ℝ model x)) ≤ _
    rw [hnear.eq_of_nhds,hnear.fderiv_eq]
    change max (_root_.dist (real x) (model x)) (_root_.dist (fderiv ℝ real x) (fderiv ℝ model x)) ≤ _
    apply max_le
    · simpa only [dist_eq_norm,DonorGramJets.nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero]
        using err.2.2 0 (Nat.zero_le _) x hx
    · rw [dist_eq_norm,sub]
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one]
        using err.2.2 1 one x hx
  have oldCore : readCore old.metric old.stress := coreAt old old sOld rfl metOld rfl
  let radSet := Metric.closedBall (ag.chart i l.val) ((rg).radius l.val/8)
  have cutRad : radSet⊆tsupport (ag.cutoff i) := by
    intro z₀ hz
    have hz' : z₀∈Metric.closedBall (ag.chart i l.val) ((rg).radius l.val) :=
      Metric.closedBall_subset_closedBall
        (show (rg).radius l.val/8≤(rg).radius l.val by linarith [(rg).positive l.val]) hz
    exact subset_tsupport _ (((rg).supported l.val z₀ hz').2.1.trans_ne one_ne_zero)
  have radialOrders := radialTicket.choose_spec.2.choose_spec.2.2 baseSel pulseWidth bRad pulseBelow
    innerData rfl rfl sampleGraphColumns sampleInitialGraph prior valid carry i radSet cutRad
  have radialBill := radialOrders 1 (le_max_left 1 j)
  have paidFrame := measured_polar_frame_eq «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rg names sg
    width sampleSlopes pulseWidth αp doors l.val inv w.point
  change fr = _ at paidFrame
  have paidTarget : Sl.openSet ⊆ (ag.chart i).target := by
    rw [hO]
    intro x hx
    exact ug.patch_target i (((rg).supported l.val x (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (show (rg).radius l.val/4 ≤ (rg).radius l.val by linarith [(rg).positive l.val]) hx))).1)
  have paidPrev : app.shape.previousWidth = pulseWidth := Subtype.ext app.previousWidth
  have chartPhase {φ : M → ℝ} (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
      ContDiffOn ℝ ∞ (φ ∘ inv) Sl.openSet :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i))).contDiffOn.mono paidTarget
  have phaseRegular (r₀ : Fin qFrame) : ContDiffOn ℝ ∞ (app.frame.phase r₀) Sl.openSet := by
    rw [hf,paidFrame]
    change ContDiffOn ℝ ∞ (recipeRowPhase names innerData inv r₀) Sl.openSet
    rcases tag : names r₀ with k | u₀
    · have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).phase k) :=
        (contMDiff_pi_module_iff.mp solved.2.1) k.castSucc
      simpa only [recipeRowPhase,tag] using chartPhase smooth
    · rcases u₀ with unit | spare
      · have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (innerData).pulsePhase :=
          (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
        simpa only [recipeRowPhase,tag] using chartPhase smooth
      · simp only [recipeRowPhase,tag]
        exact contDiffOn_const
  have cutRows (r₀ : Fin qFrame) (kind : app.frame.kind r₀ = .ordinary) :
      ∃ raw : Model → ℝ, EqOn (app.frame.cutoff r₀) (raw ∘ app.window.point) app.window.domain ∧
        JetBudget j app.shape.previousWidth Sl.openSet (app.window.point '' app.window.observations) raw 2 := by
    rw [hf,paidFrame] at kind
    change recipeKind names r₀ = .ordinary at kind
    rcases tag : names r₀ with k | u₀
    · refine ⟨(fraction k) ∘ inv,?_,?_⟩
      · intro y _
        simp only [hf,paidFrame,hw,recipeTerminalFrame,tag,Function.comp_apply]
      · rw [paidPrev,hw,hO]
        have inside : w.point '' w.observations ⊆ Metric.ball (ag.chart i l.val) ((rg).radius l.val/4) := by
          rintro _ ⟨y,hy,rfl⟩
          exact Metric.ball_subset_ball
            (show (rg).radius l.val/8 ≤ (rg).radius l.val/4 by linarith [(rg).positive l.val]) hy
        have cut := (axesAt l).2 k (w.point '' w.observations) inside
        have low : j ≤ J := by omega
        exact ⟨cut.1.of_le (by exact_mod_cast low),cut.2.1,
          fun t ht x hx => cut.2.2 t (ht.trans low) x hx⟩
    · rcases u₀ with unit | spare <;> simp [recipeKind,tag] at kind
  let radialRaw := fun z : Model => (speed ((ag.chart i).symm z)).val
  have radialAtRoom : JetBudget j pulseWidth (ag.chart i).target radSet radialRaw qRad :=
    radialOrders j (le_max_right 1 j)
  have pulseRows (r₀ : Fin qFrame) (_kind : app.frame.kind r₀ = .pulse) :
      ∃ raw : Model → ℝ,
        EqOn (fun y => app.frame.pulseAmplitude r₀ y * ‖app.frame.pulseAcceleration r₀ y‖)
          (raw ∘ app.window.point) app.window.domain ∧
        JetBudget j app.shape.previousWidth Sl.openSet (app.window.point '' app.window.observations)
          raw qRad := by
    refine ⟨radialRaw,?_,?_⟩
    · rw [hw,hf]
      rw [paidFrame]
      intro y _
      let x := (ag.chart i).symm (w.point y)
      change 1 * ‖(inventoryGraphCoordinates «D» h₇) (originalPulse x)‖ = ‖originalPulse x‖
      rw [one_mul,LinearIsometryEquiv.norm_map]
    · rw [paidPrev,hw]
      have inside : w.point '' w.observations ⊆ radSet := by
        rintro _ ⟨y,hy,rfl⟩
        exact Metric.ball_subset_closedBall hy
      exact ⟨radialAtRoom.1.mono paidTarget,radialAtRoom.2.1,
        fun k hk y hy => radialAtRoom.2.2 k hk y (inside hy)⟩
  have mainRegular : ∀ k, ContDiffOn ℝ ∞ (materialPhase (roomTable l) (roomDebit l) k) Sl.openSet := Sl.phases
  have exactFull : JetBudget j DonorGramJets.nativeScale app.window.domain app.window.observations
      (fun y => app.window.μ⁻¹ • nativeSecondFormArray
        (nativeReferenceMap ag centers terminalWidth (path (bCount+1+1)) i) y)
      (Installation.TerminalSampledShape.nativeFundedFullNormalJetPrice (Register n) j Sl.compact Sl.openSet
        (materialPhase (roomTable l) (roomDebit l)) app.frame.phase (prices l) app.window.C
        (late.choose_spec.2.2.choose l) tol qRad) := by
    have ok : IsCompact Sl.compact ∧ IsOpen Sl.openSet ∧ Sl.compact ⊆ Sl.openSet ∧
        1 ≤ app.window.C ∧
        (∀ k, ContDiffOn ℝ ∞ (materialPhase (roomTable l) (roomDebit l) k) Sl.openSet) ∧
        ∀ k, ContDiffOn ℝ ∞ (app.frame.phase k) Sl.openSet :=
      ⟨Sl.isCompact,Sl.isOpen,Sl.included,app.shape.valid.C_ge,mainRegular,phaseRegular⟩
    rw [Installation.TerminalSampledShape.nativeFundedFullNormalJetPrice,dif_pos ok]
    exact Installation.TerminalSampledShape.native_performed_full_normal_shape_jet_budget ag centers
      terminalWidth path i app hCenter (by rw [muEq]; exact polar l)
      2 (late.choose_spec.2.2.choose l) tol qRad (by norm_num) phaseRegular
      cutRows pulseRows readForApp.1 readerForApp
  have phaseSame : app.frame.phase = recipeRowPhase names innerData inv := by rw [hf,paidFrame] <;> rfl
  have heldSame : app.window.C = strength := app.geometry.strength
  have compactSame := hK.trans (roomMaterialAt l).choose_spec.1.symm
  have openSame := hO.trans (roomMaterialAt l).choose_spec.2.1.symm
  rw [stageEq,muEq,phaseSame,heldSame,compactSame,openSame,hw] at exactFull
  have roomPaid (one:1≤j) := native_funded_grouped_paid_jet
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (material:=material)
    (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    chartDesc sectors ord frame frameOn refSmooth refImm nom regOpen readOpen Kname qRad nomTicket.choose_spec.2
    solved (shapePay.choose_spec.1.trans large) ranged (fun h => (layer h).1)
    l.val l.property ctr (starts i ctr) ratio widthNamed radialBill (fun y hy => (paidJet one y hy).1)
  choose sectorAt keyAt liftAtChart dataAt using fun (y:Model) (hy:y∈V) => roomPaid oneGrade y hy
  refine ⟨old,pad,hpad,thick,vOld,oldV,suppOld,sOld,metOld,oldCore,forceOld,frameOld,rowOld,exactRow,?_,?_,?_⟩
  · intro x hx
    rw [exactRow hx]
    exact residualEq hx
  · cases saveNormal with
    | false => exact paidJet
    | true => exact ⟨paidJet,exactFull⟩
  · refine ⟨sectorAt,keyAt,liftAtChart,⟨?_,?_⟩,?_⟩
    · intro y hy
      have p := dataAt y hy
      exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.2.1⟩
    · intro Jraw hOrd Kbuf compactBuf bufInV
      let Used := {gidx:Tg.ids // ∃ (x:Model) (hx:x∈V),sectorAt x hx=gidx}
      letI : Fintype Used := Fintype.ofFinite Used
      let act := fun gidx:Tg.ids => roomNamedAction ord frame l.val i w gidx
      have actReg (j₀:Used) : ContDiffOn ℝ ∞ (act j₀.val) V := by
        obtain ⟨x,hx,eqj⟩ := j₀.property
        obtain ⟨_,_,_,_,_,_,_,_,_,_,reg,_⟩ := dataAt x hx
        have real : ContDiffOn ℝ ∞ (act (sectorAt x hx)) V := reg
        exact eqj ▸ real
      have commonReg : ContDiffOn ℝ ∞ (roomLiftBase i w) V := by
        have saved := (dataAt zObs hzObs).2.2.2.2.2.2.1
        obtain ⟨c₀,eq₀⟩ := saved.2
        have dropOffset : roomLiftBase i w=(fun _ : Model => -c₀)+(liftAtChart zObs hzObs) := by
          rw [eq₀]
          funext t
          change (roomLiftBase i w) t= -c₀+(c₀+(roomLiftBase i w) t)
          abel
        rw [dropOffset]
        exact contDiffOn_const.add saved.1
      obtain ⟨Clift,hClift,buyRaw⟩ := CriticalEmbedding.Installation.TerminalSampledShape.native_translated_parameter_row_price
        (T:=Str →L[ℝ] CriticalEmbedding.E qFrame) Jraw V Kbuf openV compactBuf bufInV (roomLiftBase i w) commonReg
      have hμ : 0<αt := by rw [←muEq]; exact app.shape.valid.μ_pos
      have hμ1 : αt≤1 := by rw [←muEq]; exact app.shape.valid.μ_le
      have rf := native_reference_smooth_on_chart ag centers terminalWidth Fout smoothEnd i V inTarget
      have ref₀ : ContDiffOn ℝ ∞ ef V := by simpa only [hw,hf] using frameReg
      have gainSmooth : ContDiffOn ℝ ∞ gainF V := by simpa only [hw,hf] using strengthReg
      have normal : ∀ z∈V,∀ v,ef z v∈firstJetNormal (fderiv ℝ f₀ z) := fun z hz => (physAt z hz).2
      choose Crow hCrow useRow using fun j₀:Used =>
        CriticalEmbedding.Installation.TerminalSampledShape.native_named_row_buffer_transport
          material (Jraw+1) Lbook aBook Hu αt haBook hμ hμ1 V Kbuf openV compactBuf bufInV
          f₀ ef gainF (act j₀.val) rf ref₀ gainSmooth (actReg j₀) normal
      let totalRow := ∑ j₀:Used,Crow j₀
      refine ⟨max 1 (max Clift totalRow),le_max_left _ _,?_⟩
      intro state lowState β hb hOne hSize D₀ pair Fbar fbar moved cur x hx test k hk hJ y hy
      let uNow := applyState state lowState β hb hOne hSize D₀
      let upd := uNow.choose
      obtain ⟨toUpd,_,_,_,_,_,_,rowAt,est⟩ := uNow.choose_spec
      have regFbar := physicalComparison_contMDiff ag terminalWidth αt mOrd β Fout state.position
        smoothEnd state.smooth D₀
      have regFb := native_reference_smooth_on_chart ag centers terminalWidth Fbar regFbar i V inTarget
      have firstAt := atLow.choose_spec.2.1.2 mOrd centers terminalWidth small αt β hμ hμ1
        hb hOne hSize Fout smoothEnd relative (source centers) state lowState D₀ i
      let jₓ : Used := ⟨sectorAt x hx,x,hx,rfl⟩
      have physicalPrice := useRow jₓ β hb hOne fbar regFb (fun z hz => firstAt z (observed (bufInV hz)))
        (fun d hd z hz => (est z (bufInV hz)).2 d (hd.trans hOrd))
      have singleBound : Crow jₓ≤totalRow := Finset.single_le_sum (s:=Finset.univ) (f:=Crow)
        (fun j₀ _ => hCrow j₀) (Finset.mem_univ jₓ)
      have regCur : ContDiffOn ℝ ∞ cur V := by
        rw [show cur=upd.row from rowAt.symm]
        exact upd.rowSmooth.mono toUpd
      have regTest : ContDiffOn ℝ ∞ test V := (actReg jₓ).clm_comp regCur
      have rowPaid : ∀ h≤Jraw+1,∀ z∈Kbuf,β^h*‖iteratedFDeriv ℝ h (fderiv ℝ test) z‖≤totalRow :=
        fun h hh z hz => (physicalPrice h hh z hz).trans singleBound
      exact (buyRaw (liftAtChart x hx) (dataAt x hx).2.2.2.2.2.2.1.2 β hb hOne
        test totalRow regTest rowPaid k hk hJ y hy).trans (le_max_right _ _)
    · intro state hstate b₀ hb hOne hSize D₀ pair Fbar fbar moved
      let uNow := applyState state hstate b₀ hb hOne hSize D₀
      let upd := uNow.choose
      obtain ⟨vUpd,subUpd,suppUpd,sUpd,metUpd,forceUpd,frUpd,rowUpd,est⟩ := uNow.choose_spec
      have updCore : readCore upd.metric upd.stress := coreAt old upd sOld sUpd metOld metUpd
      refine ⟨upd,vUpd,subUpd,suppUpd,sUpd,metUpd,updCore,forceUpd,frUpd,rowUpd,?_⟩
      intro x hx
      obtain ⟨nearby,highPrices⟩ := est x hx
      refine ⟨nearby,highPrices,?_⟩
      intro one
      have dNow : _root_.dist (physicalShapeJetAt upd.row x) (physicalShapeJetAt old.row x)<ηRow := by
        change max (_root_.dist (upd.row x) (old.row x)) (_root_.dist (fderiv ℝ upd.row x) (fderiv ℝ old.row x))<ηRow
        exact max_lt (by simpa only [dist_eq_norm] using nearby.1) (by simpa only [dist_eq_norm] using nearby.2)
      have currentClose : _root_.dist (physicalShapeJetAt upd.row x) (physicalShapeJetAt model x)<2*ηRow := by
        calc
          _root_.dist (physicalShapeJetAt upd.row x) (physicalShapeJetAt model x) ≤
              _root_.dist (physicalShapeJetAt upd.row x) (physicalShapeJetAt old.row x) +
              _root_.dist (physicalShapeJetAt old.row x) (physicalShapeJetAt model x) := _root_.dist_triangle _ _ _
          _ < ηRow+ηRow := add_lt_add_of_lt_of_le dNow ((paidJet one x hx).2.trans hprice)
          _ = 2*ηRow := (two_mul ηRow).symm

      let gidx := sectorAt x hx
      let key := keyAt x hx
      let liftY := liftAtChart x hx
      have pointCert := dataAt x hx
      obtain ⟨sameBase,sameChart,hKey,hMark,liftAt,_smoothLift,⟨liftOnV,_translated⟩,_atNom,_smoothGather,
        _smoothAction,actionOn,_actionFee,_localEq,_dLift,_radFee,_gatherFee,_modelKer,useCurrent⟩ := pointCert
      have updDiff := (upd.rowSmooth.contDiffAt (upd.openDomain.mem_nhds (vUpd hx))).differentiableAt (by simp)
      obtain ⟨testDiff,jetClose,kerJet⟩ := useCurrent upd.row ηRow updDiff currentClose
      refine ⟨currentClose,gidx,key,liftY,?_⟩
      intro named action test β fast
      have testOn : ContDiffOn ℝ ∞ test V := actionOn.clm_comp (upd.rowSmooth.mono vUpd)
      have rawOn : ContDiffOn ℝ ∞ (fun t : Model => (liftY t,(test t,fderiv ℝ test t))) V :=
        liftOnV.prodMk (testOn.prodMk (testOn.fderiv_of_isOpen openV (m:=∞) (by simp)))
      refine ⟨rfl,rfl,rfl,sameBase,sameChart,hKey,hMark,liftAt,liftOnV,testOn,testDiff,kerJet,?_,rawOn,?_⟩
      · intro ρCell δCell budget
        have both := jetClose.trans_le budget
        change max (_root_.dist (test x) (nom gidx key)) (_root_.dist (fderiv ℝ test x) fast)<min ρCell δCell at both
        exact ⟨by simpa only [dist_eq_norm] using (le_max_left _ _).trans_lt both,
          by simpa only [dist_eq_norm] using ((le_max_right _ _).trans_lt both).trans_le (min_le_left ρCell δCell)⟩
      · intro y hy
        refine ⟨(named y).surjective.comp (upd.onto y (vUpd hy)),?_,?_⟩
        · intro v
          exact ((named y).symm_apply_apply (upd.row y v)).symm
        · intro h v hv
          have testZero : test y v=0 := hv
          have physicalKer : v∈(upd.row y).ker := by
            change upd.row y v=0
            apply (named y).injective
            simpa only [map_zero] using testZero
          have dr : DifferentiableAt ℝ upd.row y :=
            (upd.rowSmooth.contDiffAt (upd.openDomain.mem_nhds (vUpd hy))).differentiableAt (by simp)
          have da : DifferentiableAt ℝ action y :=
            (actionOn.contDiffAt (openV.mem_nhds hy)).differentiableAt (by simp)
          have eqJet := CriticalEmbedding.Installation.TerminalSampledShape.native_kernel_jet_of_output_germ
            upd.row test action y dr da Filter.EventuallyEq.rfl h v physicalKer
          calc
            fderiv ℝ upd.row y h v = (named y).symm ((named y) (fderiv ℝ upd.row y h v)) :=
              ((named y).symm_apply_apply _).symm
            _ = (named y).symm (fderiv ℝ test y h v) :=
              congrArg (fun z => (named y).symm z) eqJet.symm


#print axioms native_funded_grouped_mean_rooms

/-- Retain one room-price function before choosing the installation amplitude. -/
abbrev NativeFundedRoomJetPurchase {I : Type*} (save : Bool) (P : Option (I → ℝ) → Prop) : Prop :=
  match save with
  | true => ∃ price : I → ℝ, P (some price)
  | false => P none

private theorem native_buy_full_normal_room_price {I : Type*} (save : Bool) (price : I → ℝ)
    {P : Option (I → ℝ) → Prop} (paid : P (if save then some price else none)) :
    NativeFundedRoomJetPurchase save P := by
  cases save with
  | false => exact paid
  | true => exact ⟨price,paid⟩

include b rawSmooth hh in
/-- Spend the original tight history once after all room and cell prices are fixed. -/
private theorem native_funded_rooms_from_tight_history
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (nom : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regNom : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.K i))
    (ontoNom : ∀ i x, x∈Tg.K i → Surjective (nom i x))
    (fullNom : ∀ i key (hk : key∈Tg.K i), nom i key =
      fullMarkRead (Tg.decode i key) (ord i) (frame i (Tg.decode i key).1) (Tg.K_point i key hk).1)
    (regOpen : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (readOpen : ∀ i key (hk:key∈Tg.smoothDomain i) (_hpulse:key.2.2∈Icc lowerₚ upperₚ),
      nom i key=fullMarkRead (Tg.decode i key) (ord i) (frame i (Tg.decode i key).1)
        ((extChartAt IM (Tg.center i:M)).map_target hk.2))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (Lbook aBook rBase : ℝ) (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
    (book : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase)
    (ρCell δCell : ℝ) (hρ : 0<ρCell) (hδ : 0<δCell) (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name
        (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n)))
        (paidSiteColor (n:=n))) ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (debits : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields) (saveNormal : Bool := false) :
    let j := max 1 requestedJ
    let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
    let Kname := nomTicket.choose
    let ζ := min ρCell δCell
    let ηRow := ζ/16
    let limitE := ζ/(8*(Kname+1))
    let hηRow : 0<ηRow := div_pos (lt_min hρ hδ) (by norm_num)
    let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
      (M:=M) («ι»:=Tg.ids) (q:=qFrame) material Tg.K Tg.compactK nom
      (fun i => (regNom i).continuousOn) ontoNom
    let αCore := purchased.choose
    let kp := purchased.choose_spec.2
    let κ := kp.choose
    let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne book (by norm_num) hηRow
    let r := atLow.choose
    let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) material‖))
    ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧ radius≤r ∧
    ∀ guard : ℝ,∀ hg : 0<guard,guard≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
    ∃ blocks : PhysicalTransferBlocks ag,
      (ObservedQuarticBlockPrices blocks comparison velocity ∧ ∀ r,
        CorrectionSourceObservation ag (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
    ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g ag mc ∧
    ∀ request : ℕ→ℝ,∀ req : ∀ k,0<request k,
    let analytic := weightInitialAllowance request mc
    let hα := weightInitialAllowance_pos req mcPos
    let gradeHigh := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    ∃ UG : PrefixChartCollars ag bCount,
    ∃ RG : FundedPolarChartCover ag UG (referencePolarPatch f),
    ∃ charge : ℝ,∃ posCharge : 0<charge,
    let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
    let roomTable := fun l : ↥RG.centers => terminalFourierChartData (Th zeroTime) ((ag.chart (RG.chart l.val)).symm : Model→M)
    let roomDebit := fun l : ↥RG.centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart (RG.chart l.val)).symm : Model→M)
    let roomMaterialAt := fun l : ↥RG.centers => funded_original_room_material
      (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
      (atlas:=ag) (U:=UG) (rooms:=RG) (rawSmooth:=rawSmooth) (charge:=charge) l.val hn hz posCharge
    let shapePay := CriticalEmbedding.Installation.TerminalSampledShape.funded_dependent_room_shape_readings
      (Donor:=Fin bCount) (Copy:=Fin 2) roomTable roomDebit (fun l=>(roomMaterialAt l).choose)
      j qFrame tol gain gainTol (lt_min (half_pos kp.choose_spec.1) (div_pos hηRow (by positivity))) hGain
    ∃ minimum : ℝ,1≤minimum ∧ ∀ held : ℝ,minimum≤held →
    let radialTicket := native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) (max 1 j)
      padM compactPad inChartPad seenPad (innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight).pulsePhase
      ((contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)) weight fields.1 (fun k x => (fields.2.1 k x).2)
    let qRad := radialTicket.choose
    let rRad := radialTicket.choose_spec.2.choose
    let limitTau := limitE/(qRad+1)
    ∃ ax : ℝ,0<ax ∧ ∃ initialPrice : ℝ,2≤ initialPrice ∧ ∃ B₀ low : ℝ,∃ hl : 0<low,
    ∃ stages : ℝ,0<stages ∧ ∃ col : ℝ,0<col ∧ ∃ fund : ℝ,0<fund ∧
    ∃ hist : Tg.ids→HistoryPrices,∃ fees : Tg.ids→FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
    ∃ τ : ℝ,τ∈Ioc 0 1 ∧ τ≤limitTau ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
    ∃ maxA : ℝ,0<maxA ∧ ∃ price : ℝ,0<price ∧
    NativeFundedRoomJetPurchase (I:=↥RG.centers) saveNormal fun fullPrice =>
    ∀ A : ℝ,A∈Ioo 0 maxA → ∃ η : ℝ,η∈Ioc 0 (1/4) ∧ ∃ u : M→Amb,
    let rat := fun k : Fin bCount => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last bCount)
    let rt₀ := totalRatio τ t
    let H := Hdebit ε rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family (n:=n) A) A price η u,
    ∃ sg₀ : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door RG names,
    let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG)
      (sg:=sg₀) (names:=names) chartDesc ord frame frameOn refSmooth refImm
    ∀ ceiling : ℝ,0<ceiling → ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤ceiling ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤rRad ∧
    ∃ (widths : Fin bCount→Installation.FiniteInstallationFamily.Scale) (pulse e : Installation.FiniteInstallationFamily.Scale),
    (pulse:ℝ)≤base ∧ (e:ℝ)≤capU.choose ∧ (e:ℝ)≤limitE ∧
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u physicalHeight s pl.immersive pl.door weak member₄
    let bank₀ := criticalHistoryColumns «D» h₇ cols₀
    let initial₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    let entryD := installedQuarticAmplitude ag blocks analytic guard hg
    let run₀ := realize (n:=n) data₀ cols₀ (referenceGraph u physicalHeight s) widths
      (fun k => A*rat k) pulse (A*rp₀)
    NativePrefixPayment UG data₀ bank₀ initial₀ (blocks.block 0).grade t τ (entryD/4) A base widths pulse e ∧
    ∃ dsGap : ∀ k≤bCount,ProjectionDoor (n:=n) (run₀ k).F (run₀ (k+1)).F,
    ∃ oldCap : ℝ,oldCap≤τ^2*(entryD/4)/((bCount:ℝ)+2) ∧
    ∃ starts : Tg.ids→Model→Window (Register n) (Endpoint.InvoicePrimitives.physicalTerminalLabels H)
      (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
    (native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entryD)
      (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
    4*ηRow+Kname*((e:ℝ)+τ*qRad)≤(min ρCell δCell)/2 ∧
    native_funded_room_history_result
      (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG) (sg:=sg₀) (material:=material)
      (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q) (ratios:=rat) (rp:=rp₀) (rt:=rt₀)
      (strength:=held) (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=oldCap) (τ:=τ)
      ord frame nom starts j ηRow r tol Kname qRad
      (fun m₀ N₀ => (atLow.choose_spec.2.2 m₀ N₀).choose) fullPrice) ∧
    NativeInstalledEndpointData (atlas:=ag) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg
      gradeHigh L₀ α₀ := by
  classical
  intro j nomTicket Kname ζ ηRow limitE hηRow purchased αCore kp κ atLow r tol
  have oneGrade : 1≤j := le_max_left 1 requestedJ
  have limitEPos : 0<limitE :=
    div_pos (lt_min hρ hδ) (by nlinarith only [nomTicket.choose_spec.1])
  obtain ⟨L₀,α₀,rD,hL₀,hα₀,hrD,oneD,atGuard⟩ := elect_first_feedback_polar_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=ag) (names:=names) j unitCut refSmooth refImm regular ranged hsf hds hd outer layer
    (@firsts) hn hz solved debits
  refine ⟨L₀,α₀,min rD r,hL₀,hα₀,lt_min hrD atLow.choose_spec.1,
    (min_le_left _ _).trans oneD,min_le_right _ _,?_⟩
  intro guard hg inside comparison velocity
  obtain ⟨blocks,blockReceipts,highObservation,mc,mcPos,metricAt,atRequest⟩ :=
    atGuard guard hg (inside.trans (min_le_left _ _)) comparison velocity
  refine ⟨blocks,⟨blockReceipts,highObservation⟩,mc,mcPos,metricAt,?_⟩
  intro request req analytic hα gradeHigh
  obtain ⟨ug,rg,charge,posCharge,hldFloor,floorOne,atStrength⟩ := atRequest request req
  refine ⟨ug,rg,charge,posCharge,?_⟩
  intro zeroTime roomTable roomDebit roomMaterialAt shapePay
  refine ⟨max hldFloor shapePay.choose,floorOne.trans (le_max_left _ _),?_⟩
  intro held big radialTicket qRad rRad limitTau
  have large : shapePay.choose≤held := (le_max_right _ _).trans big
  have limitTauPos : 0<limitTau :=
    div_pos limitEPos (by linarith only [radialTicket.choose_spec.1])
  obtain ⟨ax,hx,initialPrice,hinit,B₀,low,hl,stages,hs,col,hc,fund,hf,hist,fees,bill,hb,pick⟩ :=
    atStrength held ((le_max_left _ _).trans big)
  refine ⟨ax,hx,initialPrice,hinit,B₀,low,hl,stages,hs,col,hc,fund,hf,hist,fees,bill,hb,?_⟩
  let Idx := ↥(rg).centers
  let prices := fun l : Idx =>
    fundedShapePrices (fees ((rg).chart l.val)) (hist ((rg).chart l.val))
      j bCount qFrame B₀ low hl ⟨col,hc.le⟩ ⟨bill,hb⟩ ⟨ax,hx.le⟩ 2
  let lowBuy := fun l : Idx => exists_funded_low_shape_columns
    (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame) (Reg:=Register n)
    (Lab:=Endpoint.InvoicePrimitives.physicalTerminalLabels (Hdebit ε (fun _=>1) 1 1 1))
    (Donor:=Fin bCount) (Copy:=Fin 2) (prices l)
  let late := shapePay.choose_spec.2 held large prices
  let amp (l : Idx) := min (lowBuy l).choose ((lowBuy l).choose_spec.2.choose)⁻¹
  have ampPos (l : Idx) : 0<amp l :=
    lt_min (lowBuy l).choose_spec.1 (inv_pos.mpr (lowBuy l).choose_spec.2.choose_spec.1)
  obtain ⟨tCol,ptCol,aCol,paCol,_,_,payCol⟩ :=
    finite_polar_terminal_caps (Finset.univ : Finset Idx) amp (fun _ => (1:ℝ))
      (fun l _ => ampPos l) (fun _ _ => zero_lt_one)
  obtain ⟨polarMax,ppolar,payPolar⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_common_polar_slope_cap prices
  let axis := 2*(1+(2:ℝ))*ax
  have axisNN : 0≤axis := mul_nonneg (by norm_num) hx.le
  have da : 0<1+axis := by linarith
  let tCeil := min tCol (min late.choose (min limitTau ((1+axis)⁻¹)))
  let aCeil := min aCol (min late.choose polarMax)
  have pt : 0<tCeil :=
    lt_min ptCol (lt_min late.choose_spec.1 (lt_min limitTauPos (inv_pos.mpr da)))
  have pa : 0<aCeil := lt_min paCol (lt_min late.choose_spec.1 ppolar)
  obtain ⟨τ,hτ,τcap,t,ht,maxA,posA,Aunder,price,hprice,graph⟩ := pick tCeil pt aCeil pa
  have τCol := τcap.trans (min_le_left _ _)
  have τrest := τcap.trans (min_le_right _ _)
  have τLate := τrest.trans (min_le_left _ _)
  have τCaps := τrest.trans (min_le_right _ _)
  have τSmall := τCaps.trans (min_le_left _ _)
  have axisRoom : τ*axis≤1 :=
    (mul_le_mul_of_nonneg_left (show axis≤1+axis by linarith) hτ.1.le).trans
      ((le_div_iff₀ da).mp (by simpa only [one_div] using τCaps.trans (min_le_right _ _)))
  refine ⟨τ,hτ,τSmall,t,ht,maxA,posA,price,hprice,?_⟩
  let physicalRecipe := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
  let beforeAmplitude := fun l : Idx =>
    let i := (rg).chart l.val
    let S₀ := (roomMaterialAt l).choose
    Installation.TerminalSampledShape.nativeFundedFullNormalJetPrice (Register n) j S₀.compact S₀.openSet
      (materialPhase (roomTable l) (roomDebit l))
      (recipeRowPhase names physicalRecipe ((ag.chart i).symm : Model → M)) (prices l)
      held (late.choose_spec.2.2.choose l) tol qRad
  apply native_buy_full_normal_room_price saveNormal beforeAmplitude
  intro A hA
  have Aroom := hA.2.le.trans Aunder
  have acol := Aroom.trans (min_le_left _ _)
  have Arest := Aroom.trans (min_le_right _ _)
  obtain ⟨μPos, μA⟩ := sampled_ratio_bound hτ ht hA.1
  have μLate := μA.trans (Arest.trans (min_le_left _ _))
  have polar l := payPolar l _ μPos (μA.trans (Arest.trans (min_le_right _ _)))
  obtain ⟨η,hη,u,pl,strong⟩ := graph A hA
  obtain ⟨sg₀,atWidth⟩ := strong
  refine ⟨η,hη,u,?_⟩
  intro rat rp₀ rt₀ H
  refine ⟨pl,sg₀,?_⟩
  intro capU ceiling hCeil
  let joint := min ceiling (min capU.choose (min rRad limitE))
  have hJoint : 0<joint :=
    lt_min hCeil (lt_min capU.choose_spec.1
      (lt_min radialTicket.choose_spec.2.choose_spec.1 limitEPos))
  obtain ⟨base,hbase,baseOne,horiz,widths,pulse,e,payment,dsGap,entrance,heightOk,
    first,feedbackAt,axisAt,err₀,init₀,fixed,oldCap,oldBound,reads,starts,components⟩ :=
    atWidth joint hJoint
  have requestedBase := hbase.trans (min_le_left _ _)
  have restB := hbase.trans (min_le_right _ _)
  have baseU := restB.trans (min_le_left _ _)
  have br := restB.trans (min_le_right _ _)
  have baseRad := br.trans (min_le_left _ _)
  have eNamed := payment.terminal_below_base.trans baseU
  have eLimit := payment.terminal_below_base.trans (br.trans (min_le_right _ _))
  have past (k : ℕ) (hk : k≤bCount) : (previousWidth base widths k:ℝ)≤base := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let i : Fin bCount := ⟨k,by omega⟩
      rw [show k+1=i.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting i).trans (ih (by omega))
  have pulseBelow := payment.pulse_nesting.trans (past bCount le_rfl)
  have pulseOne := pulseBelow.trans baseOne
  obtain ⟨eOne,_,_,elliptic,_,_⟩ := entrance (fun _ => 0)
  refine ⟨base,requestedBase,baseOne,baseRad,widths,pulse,e,pulseBelow,eNamed,eLimit,?_⟩
  intro data₀ cols₀ bank₀ initial₀ entryD run₀
  refine ⟨payment,dsGap,oldCap,oldBound,starts,⟨?_,?_,?_⟩,
    ⟨entrance,heightOk,first,feedbackAt⟩⟩
  · exact ⟨eOne,μPos,μLate.trans late.choose_spec.2.1,heightOk.1,
      OriginalInstalledCorrectionAt.chartHistoryTensor_le entrance⟩
  · have dq : 0<qRad+1 := by linarith only [radialTicket.choose_spec.1]
    have dk : 0<8*(Kname+1) := by linarith only [nomTicket.choose_spec.1]
    have radialUnder : τ*qRad≤limitE :=
      (mul_le_mul_of_nonneg_left (show qRad≤qRad+1 by linarith) hτ.1.le).trans
        ((le_div_iff₀ dq).mp τSmall)
    have scale : (e:ℝ)+τ*qRad≤2*limitE := by linarith only [eLimit,radialUnder]
    have exactE : limitE*(8*(Kname+1))=min ρCell δCell := div_mul_cancel₀ _ dk.ne'
    change 4*(min ρCell δCell/16)+Kname*((e:ℝ)+τ*qRad)≤(min ρCell δCell)/2
    nlinarith only [exactE,limitEPos.le,(lt_min hρ hδ).le,
      mul_le_mul_of_nonneg_left scale nomTicket.choose_spec.1]
  · have rates := paid_chart_rate_identities ug data₀ bank₀ initial₀
      (blocks.block 0).grade t τ (entryD/4) A base widths pulse e payment
    have hpre := (payment.smooth_immersed (bCount+1)).1
    have entryOne : entryD≤1 := (installedQuarticAmplitude_spec ag blocks analytic hα guard hg).2.1.le
    have den : 1≤(bCount:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) bCount]
    have τsq : τ^2≤τ := by
      nlinarith only [mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2)]
    have oldTau : oldCap≤τ :=
      oldBound.trans ((div_le_iff₀ (zero_lt_one.trans_le den)).mpr
        (((mul_le_of_le_one_right (sq_nonneg τ)
          (show entryD/4≤1 by linarith only [entryOne])).trans τsq).trans
            (le_mul_of_one_le_right hτ.1.le den)))
    have smallRoom (l : Idx) :=
      (payCol τ A entryD oldCap t ⟨hτ.1,τCol⟩ ⟨hA.1,acol⟩ ht
        entryOne oldBound l (Finset.mem_univ l)).1
    have lowAmp (l : Idx) : A*totalRatio τ t≤(lowBuy l).choose :=
      (smallRoom l).trans (min_le_left _ _)
    have lowDC (l : Idx) : (A*totalRatio τ t)*(lowBuy l).choose_spec.2.choose≤1 := by
      apply (le_div_iff₀ (lowBuy l).choose_spec.2.choose_spec.1).mp
      simpa only [one_div] using (smallRoom l).trans (min_le_right _ _)
    exact native_funded_grouped_mean_rooms
      (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg₀) (material:=material)
      (b:=b) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=fun k : Fin bCount => prefixRatio t k.castSucc)
      (rp:=prefixRatio t (Fin.last bCount)) (rt:=totalRatio τ t) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (J:=gradeHigh)
      (charge:=charge) (fund:=fund) (cap:=oldCap) (τ:=τ)
      chartDesc sectors ord frame frameOn refSmooth refImm nom regNom ontoNom fullNom regOpen readOpen
      padM compactPad inChartPad seenPad base pulseBelow
      Lbook aBook rBase ηRow haBook hrBase hrOne book hηRow
      j oneGrade (le_max_left _ _) (A/(base:ℝ)) B₀ low (div_pos hA.1 base.property) hl
      ⟨col,hc.le⟩ ⟨bill,hb⟩ ⟨ax,hx.le⟩ hist fees regular ranged outer layer solved hn hz
      hpre heightOk.1 elliptic.relative (fun centers => (first centers).1)
      rates.1 rates.2.1 rates.2.2.1 rates.2.2.2 pulseOne eOne posCharge gain gainTol hGain
      starts components reads (fun l => axisAt l.val l.property)
      large (oldTau.trans τLate) τLate μLate polar axisRoom lowAmp lowDC baseRad eNamed saveNormal

#print axioms native_funded_room_history_result
#print axioms native_funded_rooms_from_tight_history


section FrozenFundedCells
open scoped Matrix.Norms.Elementwise
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module
local notation "CoreMark" => HeldChartMark Model (n/20)

section SpentRoomHistory
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (jg : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable {I : ∀ i:Tg.ids,Finset (↥(Tg.K i))} {W : ∀ i,↥(I i)→Set (HeldChartMark (CriticalEmbedding.E n) (n/20))}
  (subK : ∀ i l,W i l⊆Tg.K i)
  (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (coords : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (μ : Tg.ids→ℝ→(HeldChartMark (CriticalEmbedding.E n) (n/20))×Fibre→∀ d,Measure (NativeMarkSource 96 d))
  (L : Tg.ids→ℝ→(HeldChartMark (CriticalEmbedding.E n) (n/20))×Fibre→∀ d,Set (NativeMarkSource 96 d))
  (ord : Tg.ids → Fin qFrame ≃ Fin («D».beforePulse) ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))
  (frame : Tg.ids → ∀ x:M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] (normalSpace (I := (𝓘(ℝ,(CriticalEmbedding.E n)))) f) x)
  (nom : Tg.ids→(HeldChartMark (CriticalEmbedding.E n) (n/20))→Fibre→L[ℝ]CriticalEmbedding.E qFrame)
  (starts : Tg.ids→(CriticalEmbedding.E n)→(Window (Register n) (Endpoint.InvoicePrimitives.physicalTerminalLabels ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength))) (Fin («D».beforePulse)) (Fin 2) n (criticalDim n) (criticalDim n))) (j:ℕ) (ηRow r tol Kname qRad:ℝ) (high:ℕ→ℕ→ℝ)
local notation "HistIndex" => Σ i:Tg.ids, ↥(I i)×Bool
local notation "HistK" => (fun a:HistIndex => W a.1 a.2.1)
local notation "HistSign" => (fun a:HistIndex => if a.2.2 then (-1:ℝ) else 1)
local notation "HistFast" => (fun (i:Tg.ids) (k:CoreMark) =>
  let β:=fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM (Tg.center i:M)).symm) k.1
  (fderiv ℝ (nom i) k).comp ((0:Model→L[ℝ]Model).prod (β.prod 0)))
local notation "HistEnergy" => (fun (a:HistIndex) (z₀:(↥(HistK a))×Fibre) =>
  let hk:=subK a.1 a.2.1 z₀.1.property
  let Q:=(originalChartTensorEquiv jg (Tg.K_point a.1 z₀.1.val hk).1).symm z₀.2
  stressMetricForm g (Tg.decode a.1 z₀.1.val).1 Q Q)
local notation "HistMu" => (fun (a:HistIndex) z d => μ a.1 (HistSign a) z d)
local notation "HistSupport" => (fun (a:HistIndex) z d => L a.1 (HistSign a) z d)
local notation "RoomBook" => NativeSignedUnitCellBook jg gm coords HistK (fun a:HistIndex => nom a.1)
  (fun a:HistIndex => HistFast a.1) HistEnergy HistSign HistMu HistSupport
local notation:max "RoomResultAt" price:arg => native_funded_room_history_result
  (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (material:=jg)
  (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
  (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
  (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
  ord frame nom starts j ηRow r tol Kname qRad high price
variable {roomJetPrice : Option (↥(rg).centers → ℝ)}
local notation "RoomResult" => RoomResultAt roomJetPrice

/-- Price the canonical root of the saved partition before choosing the native origins and scales. -/
private theorem native_funded_history_root_observer_price (history : RoomResult) (J : ℕ) :
    ∃ P : ℝ, 0≤P ∧ ∀ (c : Tg.ids→Model) (s₀ : Installation.FiniteInstallationFamily.Scale), (s₀:ℝ)≤1 →
      ∀ (bw : Installation.FiniteInstallationFamily.Scale), (bw:ℝ)≤1 → ∀ (l : ↥(rg).centers) (o : Tg.ids),
      WeightedJetBound J bw (ag.observationSet c s₀ o)
        ((fun x : M => Real.sqrt (history.choose l x)) ∘
          ((ag.nativeCharts c s₀ o).symm : Model→M)) P := by
  classical
  let body := fun p : ↥(rg).centers × Tg.ids => tsupport (ag.cutoff p.2)
  let φ := fun (p : ↥(rg).centers × Tg.ids) (z : Model) =>
    Real.sqrt (history.choose p.1 ((ag.chart p.2).symm z))
  have comp (p : ↥(rg).centers × Tg.ids) : IsCompact (body p) := ag.compactCutoff p.2
  have reg (p : ↥(rg).centers × Tg.ids) (z : Model) (hz : z∈body p) :
      ContDiffAt ℝ ∞ (φ p) z :=
    (((history.choose_spec.1.2 p.1).contMDiffAt).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (ag.smoothChart p.2) (ag.supportCutoff p.2 hz))).contDiffAt
  obtain ⟨P,hP,pay⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
    body comp φ reg 0 J
  refine ⟨P,hP,?_⟩
  intro c s₀ hs bw hw l o
  refine ⟨hP,?_⟩
  intro k hk y hy
  have phys : c o+(s₀:ℝ) • y∈body (l,o) := by
    change y∈tsupport (nativeOuterCutoff (ag.cutoff o) (c o) s₀) at hy
    rw [nativeOuterCutoff_tsupport] at hy
    exact hy
  have bound : ‖iteratedFDeriv ℝ k (φ (l,o)) (c o+(s₀:ℝ) • y)‖≤P := by
    simpa only [Nat.add_zero,Nat.zero_add] using pay (l,o) k hk _ phys
  have dil := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    (φ (l,o)) (c o) (inv_ne_zero s₀.property.ne') k y
  simp only [inv_inv] at dil
  change (bw:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => φ (l,o) (c o+(s₀:ℝ) • z)) y‖≤P
  rw [dil,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s₀.property.le _)]
  exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg s₀.property.le _) (norm_nonneg _))
    (pow_le_one₀ bw.property.le hw)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s₀.property.le hs)).trans bound)

#print axioms native_funded_history_root_observer_price

/-- Physical amplitudes from the saved funded partition and a specified
local partition on each of its original compact chart supports. -/
private theorem native_funded_history_room_amplitudes
    (history : RoomResult) (centers : Tg.ids → Model) :
    let part := history.choose
    let owner := fun l : ↥(rg).centers => ag.nativeCharts centers terminalWidth ((rg).chart l.val)
    let K := fun l : ↥(rg).centers => owner l '' tsupport (part l)
    ∀ {tags : ↥(rg).centers → Type*} [∀ l, Fintype (tags l)]
      (θ : ∀ l, SmoothPartitionOfUnity (tags l) 𝓘(ℝ,Model) Model (K l)),
    let den := fun (l : ↥(rg).centers) (z : Model) =>
      (1-∑ a : tags l, θ l a z)^2 + ∑ a : tags l,(θ l a z)^2
    let mask := fun (l : ↥(rg).centers) (a : tags l) (z : Model) => θ l a z / Real.sqrt (den l z)
    let amp := fun (l : ↥(rg).centers) (a : tags l) (p : M) => Real.sqrt (part l p)*mask l a (owner l p)
    (∀ l a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (amp l a) ∧
      tsupport (amp l a) ⊆ tsupport (part l) ∩ (owner l) ⁻¹' tsupport (θ l a)) ∧
    (∀ l a z, (amp l a ((owner l).symm z))^2 =
      part l ((owner l).symm z)*(mask l a (owner l ((owner l).symm z)))^2) ∧
    (∀ l a p, (amp l a p)^2 = part l p *
      (mask l a (owner l ((owner l).symm (owner l p))))^2) ∧
    (∀ l p, ∑ a : tags l,(amp l a p)^2 = part l p) ∧
    ∀ p : M, ∑ l, ∑ a : tags l,(amp l a p)^2 = 1 := by
  classical
  intro part owner K tags instTags θ den mask amp
  have denPos (l : ↥(rg).centers) (z : Model) : 0 < den l z := by
    by_cases ex : ∃ a : tags l, θ l a z ≠ 0
    · obtain ⟨a,ha⟩ := ex
      have pos := sq_pos_of_pos (lt_of_le_of_ne ((θ l).nonneg a z) ha.symm)
      have term := Finset.single_le_sum (s:=Finset.univ) (f:=fun b : tags l => (θ l b z)^2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pos.trans_le term)
    · push_neg at ex
      simp only [den,ex,Finset.sum_const_zero,sub_zero,one_pow,
        zero_pow (by decide : 2≠0),add_zero,zero_lt_one]
  have maskReg (l : ↥(rg).centers) (a : tags l) : ContDiff ℝ ∞ (mask l a) := by
    have smooth (b : tags l) : ContDiff ℝ ∞ (fun z : Model => θ l b z) :=
      (θ l b).contMDiff.contDiff
    have dr : ContDiff ℝ ∞ (den l) :=
      ((contDiff_const.sub (ContDiff.sum (s:=Finset.univ) (fun b _ => smooth b))).pow 2).add
        (ContDiff.sum (s:=Finset.univ) (fun b _ => (smooth b).pow 2))
    exact (smooth a).div (dr.sqrt (fun z => (denPos l z).ne'))
      (fun z => (Real.sqrt_pos.mpr (denPos l z)).ne')
  have maskSum (l : ↥(rg).centers) (z : Model) (hz : z ∈ K l) :
      ∑ a : tags l,(mask l a z)^2 = 1 := by
    have one : (∑ a : tags l,θ l a z) = 1 := by
      simpa only [finsum_fintype] using (θ l).sum_eq_one hz
    have de : den l z = ∑ a : tags l,(θ l a z)^2 := by
      simp only [den,one,sub_self,zero_pow (by decide : 2≠0),zero_add]
    calc
      (∑ a : tags l,(mask l a z)^2) = (∑ a : tags l,(θ l a z)^2)/den l z := by
        simp only [mask,div_pow,Real.sq_sqrt (denPos l z).le,←Finset.sum_div]
      _ = den l z/den l z := congrArg (fun s:ℝ=>s/den l z) de.symm
      _ = 1 := div_self (denPos l z).ne'
  have sqAt (l : ↥(rg).centers) (a : tags l) (p : M) :
      (amp l a p)^2 = part l p*(mask l a (owner l p))^2 := by
    change (Real.sqrt (part l p)*mask l a (owner l p))^2 = _
    rw [mul_pow,Real.sq_sqrt (part.nonneg l p)]
  have regular (l : ↥(rg).centers) (a : tags l) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (amp l a) := by
    intro p
    by_cases hp : p ∈ tsupport (part l)
    · have hchart := nativeChart_mem_maximalAtlas (ag.smoothChart ((rg).chart l.val))
          (centers ((rg).chart l.val)) terminalWidth
      have he := contMDiffAt_of_mem_maximalAtlas hchart
        (show p ∈ (owner l).source from (history.choose_spec.1.1 l hp).1)
      exact ((history.choose_spec.1.2 l) p).mul
        ((maskReg l a).contDiffAt.contMDiffAt.comp p he)
    · have off := notMem_tsupport_iff_eventuallyEq.mp hp
      have zreg : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) p := contMDiffAt_const
      apply zreg.congr_of_eventuallyEq
      filter_upwards [off] with p' hp'
      change part l p' = 0 at hp'
      change Real.sqrt (part l p') * mask l a (owner l p') = 0
      rw [hp',Real.sqrt_zero,zero_mul]
  have supp (l : ↥(rg).centers) (a : tags l) : tsupport (amp l a) ⊆ tsupport (part l) := by
    apply closure_mono
    intro p hp nz
    apply hp
    change Real.sqrt (part l p)*mask l a (owner l p)=0
    rw [show part l p=0 from nz,Real.sqrt_zero,zero_mul]
  have innerSupp (l : ↥(rg).centers) (a : tags l) (p : M) (hp : p∈tsupport (amp l a)) :
      owner l p∈tsupport (θ l a) := by
    have src : p ∈ (owner l).source := (history.choose_spec.1.1 l (supp l a hp)).1
    have he := (owner l).continuousOn.continuousAt ((owner l).open_source.mem_nhds src)
    by_contra hn
    have off := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto he
    have vanish : amp l a =ᶠ[𝓝 p] (0 : M→ℝ) := by
      filter_upwards [off] with p' hzero
      change θ l a (owner l p') = 0 at hzero
      change Real.sqrt (part l p')*(θ l a (owner l p')/Real.sqrt (den l (owner l p'))) = 0
      rw [hzero,zero_div,mul_zero]
    exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hp
  have sqReread (l : ↥(rg).centers) (a : tags l) (p : M) :
      (amp l a p)^2 = part l p*(mask l a (owner l ((owner l).symm (owner l p))))^2 := by
    rw [sqAt]
    by_cases hp : part l p=0
    · simp only [hp,zero_mul]
    · have src : p∈(owner l).source := (history.choose_spec.1.1 l (subset_tsupport _ hp)).1
      rw [(owner l).left_inv src]
  have total (l : ↥(rg).centers) (p : M) : ∑ a : tags l,(amp l a p)^2 = part l p := by
    simp_rw [sqAt]
    rw [← Finset.mul_sum]
    by_cases hp : part l p=0
    · rw [hp,zero_mul]
    · have active : owner l p ∈ K l := ⟨p,subset_tsupport _ hp,rfl⟩
      rw [maskSum l _ active,mul_one]
  refine ⟨fun l a => ⟨regular l a,fun p hp => ⟨supp l a hp,innerSupp l a p hp⟩⟩,
    fun l a z => sqAt l a ((owner l).symm z),sqReread,total,?_⟩
  intro p
  calc
    (∑ l, ∑ a : tags l,(amp l a p)^2) = ∑ l,part l p :=
      Finset.sum_congr rfl (fun l _ => total l p)
    _ = 1 := history.choose_spec.2.1 p

#print axioms native_funded_history_room_amplitudes

private abbrev native_funded_room_history_spent (bought : RoomBook)
    (fullPrice : Option (↥(rg).centers → ℝ) := none) : Prop :=
  let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
  ∃ joint : 4*ηRow+Kname*((terminalWidth:ℝ)+τ*qRad)≤(min prices.choose prices.choose_spec.2.choose)/2,
  ∃ history : RoomResultAt fullPrice,
  ∀ (mOrd NOrd:ℕ) (centers:Tg.ids→Model) (l:↥(rg).centers),
    let i := (rg).chart l.val
    let w := (groupedWF l.val (centers i) (starts i (centers i))).1
    let V := w.observations
    let room := history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce:Model→StrongDual ℝ Fibre) (hr:ContDiffOn ℝ ∞ rawForce V),
    let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let sectorAt := picked.choose
    let keyAt := picked.choose_spec.choose
    let liftAt := picked.choose_spec.choose_spec.choose
    let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
    ∀ (x:Model) (hx:x∈V),let gi:=sectorAt x hx; let key:=keyAt x hx; let liftY:=liftAt x hx
    ∃ tile:↥(I gi),key∈W gi tile ∧
    ∀ (state:PhysicalIterationState (n:=n) (M:=M)) (low : ‖state.low ag centers terminalWidth‖≤r)
      (b₀:ℝ) (hb:0<b₀) (h1:b₀≤1) (hs:2*b₀≤ag.radius) (D₀:SymmetricTensorSection (I:=IM) (M:=M)),
      let upd := (atUpdate state low b₀ hb h1 hs D₀).choose
      let named := fun t:Model =>
        let foot := (ag.chart i).symm (w.point t)
        CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
          names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
      let test := fun t:Model => (named t).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row t)
      ∃ each : (∀ (bit:Bool) (σ:Fibre),σ∈(upd.row x).ker → upd.metric x σ σ=1 →
        native_signed_physical_cell_receipt jg gm coords HistK (fun a:HistIndex=>nom a.1)
          (fun a:HistIndex=>HistFast a.1) HistEnergy HistSign HistMu HistSupport bought
          (⟨gi,tile,bit⟩:HistIndex) V x liftY key test upd.row upd.metric σ),
      let At := {v:Fibre // v∈(upd.row x).ker ∧ upd.metric x v v=1}
      let sheet := fun (u:At) (b:Bool) => each b u.val u.property.1 u.property.2
      let anchor := fun (u:At) (b:Bool) => (sheet u b).choose.val.2
      let label := fun (u:At) (b:Bool) => (sheet u b).choose_spec.choose
      let window := fun (u:At) (b:Bool) => (sheet u b).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
      let roomOf := fun (u:At) (b:Bool) => (window u b).choose
      let both := fun u:At => roomOf u false ∩ roomOf u true
      let facts := prices.choose_spec.2.choose_spec.2
      let rad := fun b:Bool => facts.2.2.1.choose_spec.choose (⟨gi,tile,b⟩:HistIndex)
      ∃ (J₀ : Finset {u:At // x∈both u}) (Onew:Set Model),
        J₀.Nonempty ∧ IsOpen Onew ∧ x∈Onew ∧ Onew⊆V ∧
        (∀ t:↥J₀,∀ b:Bool,Onew⊆roomOf t.val.val b) ∧
        ∀ y∈Onew,∀ v:Fibre,v∈(upd.row y).ker → upd.metric y v v=1 →
          ∃ t:↥J₀,∀ b:Bool,
            let u := t.val.val
            let idx : HistIndex := ⟨gi,tile,b⟩
            let labelAt := label u b
            let c := bought.choose_spec.choose_spec.choose_spec.choose idx labelAt
            let center := bought.choose_spec.choose idx labelAt.val
            let rawY := fun w':Model => ((liftY w',u.val),(test w',fderiv ℝ test w'))
            ‖v-anchor u b‖<rad b ∧
              ∀ a:ℝ,0≤a → a≤rad b → ∀ θ∈HistSupport idx labelAt.val.val c.d,
                rad b<c.sampledStress jg center.chart (rawY y) v (HistSign idx) a θ

local notation "SpentRoomAt" => native_funded_room_history_spent
  (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
  (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
  (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
  (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
  (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
  (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
  (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
local notation:max "SpentRoom" receipt:arg => SpentRoomAt receipt roomJetPrice

private theorem native_funded_room_history_spent_iff
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (covered : ∀ i k,k∈Tg.K i → ∃ a,k∈W i a)
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (strict : Module.finrank ℝ (CriticalEmbedding.E qFrame)<Module.finrank ℝ Fibre) (bought : RoomBook)
    {fullPrice : Option (↥(rg).centers → ℝ)} :
    let prices:=bought.choose_spec.choose_spec.choose_spec.choose_spec
    SpentRoomAt bought fullPrice ↔ (4*ηRow+Kname*((terminalWidth:ℝ)+τ*qRad)≤(min prices.choose prices.choose_spec.2.choose)/2
      ∧ RoomResultAt fullPrice) := by
  classical
  intro prices
  constructor
  · rintro ⟨joint,history,_⟩
    exact ⟨joint,history⟩
  · rintro ⟨joint,history⟩
    refine ⟨joint,history,?_⟩
    intro mOrd NOrd centers l i w V room rawForce hr oldData picked sectorAt keyAt liftAt atUpdate
      x hx gi key liftY
    have pickedAt := picked.choose_spec.choose_spec.choose_spec.1.1 x hx
    obtain ⟨tile,inTile⟩ := covered gi key pickedAt.2.2.1
    refine ⟨tile,inTile,?_⟩
    intro state low b₀ hb h1 hs D₀ upd named test
    obtain ⟨vUpd,_,_,sUpd,_,updCore,_,_,_,atX⟩ :=
      (atUpdate state low b₀ hb h1 hs D₀).choose_spec
    obtain ⟨si,ki,li,paidAt⟩ := ((atX x hx).2.2 one).2
    obtain ⟨es,ek,el,baseEq,_,hKey,hMark,hLift,_,_,_,_,fit,rawOn,whole⟩ := paidAt
    subst si
    subst ki
    subst li
    have openV : IsOpen V := by
      have domEq : V=(room.choose_spec.2.2 rawForce hr).choose.domain :=
        Set.Subset.antisymm oldData.2.2.1 oldData.2.2.2.1
      rw [domEq]
      exact (room.choose_spec.2.2 rawForce hr).choose.openDomain
    have foot : (Tg.decode gi key).1=(ag.nativeCharts centers terminalWidth i).symm x := by
      change (Tg.decode gi key).1=(ag.chart i).symm (w.point x)
      exact congrArg (fun p₀:PaidMark n M lowerₚ upperₚ => p₀.1) hMark
    have each (bit:Bool) (σ:Fibre) (hKernel:σ∈(upd.row x).ker) (hUnit:upd.metric x σ σ=1) :
        native_signed_physical_cell_receipt jg gm coords HistK (fun a:HistIndex=>nom a.1)
          (fun a:HistIndex=>HistFast a.1) HistEnergy HistSign HistMu HistSupport bought
          (⟨gi,tile,bit⟩:HistIndex) V x liftY key test upd.row upd.metric σ := by
      have energyRead := updCore x hx gi key hKey (shared gi i baseEq) foot σ σ
      have oldStress := oldData.2.2.2.2.2.1
      rw [sUpd,oldStress] at energyRead
      let idx : HistIndex := ⟨gi,tile,bit⟩
      have unit : HistEnergy idx (⟨key,inTile⟩,σ)=1 := energyRead.symm.trans hUnit
      have ker : σ∈(test x).ker := by
        change test x σ=0
        apply (named x).symm.injective
        exact (((whole x hx).2.1 σ).symm.trans (show upd.row x σ=0 from hKernel)).trans
          (map_zero (named x).symm).symm
      have small := fit prices.choose prices.choose_spec.2.choose (joint.trans (half_le_self (le_min prices.choose_spec.1.le prices.choose_spec.2.choose_spec.1.le)))
      exact native_signed_unit_cell_physical_sampling jg gm gmPos coords HistK
        (fun a:HistIndex=>nom a.1) (fun a:HistIndex=>HistFast a.1) HistEnergy HistSign HistMu HistSupport
        bought idx V openV x hx liftY key inTile hLift test upd.row named rawOn
        upd.metric (fun y hy=>upd.positive y (vUpd hy)) whole σ ker unit small.1 small.2
    refine ⟨each,?_⟩
    intro At sheet anchor label window roomOf both facts rad
    have opened (u:At) (b:Bool) : IsOpen (roomOf u b) := (window u b).choose_spec.1
    have contains (u:At) (b:Bool) : x∈roomOf u b := (window u b).choose_spec.2.1
    have insideStress (u:At) (b:Bool) : ‖(u:Fibre)-anchor u b‖<rad b :=
      (sheet u b).choose_spec.choose_spec.2.2.2.1
    obtain ⟨J₀,Onew,hJ,op,hxO,sub,sheetInside,allStress⟩ :=
      native_finite_paired_owner_windows upd V openV vUpd x hx strict roomOf anchor
        (fun _ b => rad b) opened contains insideStress
    refine ⟨J₀,Onew,hJ,op,hxO,sub,sheetInside,?_⟩
    intro y hy v hKer hUnit
    obtain ⟨t,close⟩ := allStress y hy v hKer hUnit
    refine ⟨t,?_⟩
    intro b u idx labelAt c center rawY
    have onSheet : y∈roomOf u b := sheetInside t b hy
    exact ⟨close b,(window u b).choose_spec.2.2.2.2.2.2 y onSheet v (close b)⟩

#print axioms native_funded_room_history_spent_iff

/-- Read the same pre-amplitude room price on the performed map at any chart origins. -/
theorem native_funded_room_full_normal_jets (price : ↥(rg).centers → ℝ)
    (bought : RoomBook) (spent : SpentRoomAt bought (some price)) :
    ∀ (centers : Tg.ids → Model) (l : ↥(rg).centers),
      let i := (rg).chart l.val
      let w := (groupedWF l.val (centers i) (starts i (centers i))).1
      Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet j w.observations αt
        (nativeReferenceMap ag centers terminalWidth Fout i) (price l) := by
  intro centers l i w
  let history := spent.choose_spec.choose
  let room := history.choose_spec.2.2 0 0 centers l
  let backed := (room.choose_spec.2.2 (fun _ : Model => (0 : StrongDual ℝ Fibre))
    contDiffOn_const).choose_spec.choose_spec
  exact backed.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

#print axioms native_funded_room_full_normal_jets

private theorem native_spent_room_raw_parameters
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (one : 1≤j) (bought : RoomBook) (spent : SpentRoom bought) :
    let prices:=bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ζ:=min prices.choose prices.choose_spec.2.choose
    let history:=spent.choose_spec.choose
    ∀ (mOrd NOrd:ℕ) (centers:Tg.ids→Model) (l:↥(rg).centers),
    let i:=(rg).chart l.val
    let w:=(groupedWF l.val (centers i) (starts i (centers i))).1
    let V:=w.observations
    let room:=history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce:Model→StrongDual ℝ Fibre) (hr:ContDiffOn ℝ ∞ rawForce V),
    let oldData:=(room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked:=oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let sectorAt:=picked.choose
    let keyAt:=picked.choose_spec.choose
    let liftAt:=picked.choose_spec.choose_spec.choose
    let atUpdate:=picked.choose_spec.choose_spec.choose_spec.2
    ∀ (Jraw:ℕ),Jraw+1+1≤NOrd→∀ (Kbuf:Set Model),IsCompact Kbuf→Kbuf⊆V→
    ∃ Kraw:ℝ,1≤Kraw ∧
    ∀ (x:Model) (hx:x∈V),
    let gi:=sectorAt x hx
    let key:=keyAt x hx
    let liftY:=liftAt x hx
    let ticket:=spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
    let tile:=ticket.choose
    let idx:HistIndex:=⟨gi,tile,false⟩
    ∀ (state:PhysicalIterationState (n:=n) (M:=M)) (low:‖state.low ag centers terminalWidth‖≤r)
      (b₀:ℝ) (hb:0<b₀) (h1:b₀≤1) (hs:2*b₀≤ag.radius) (D₀:SymmetricTensorSection (I:=IM) (M:=M)),
    let upd:=(atUpdate state low b₀ hb h1 hs D₀).choose
    let named:=fun t:Model=>let foot:=(ag.chart i).symm (w.point t)
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
    let test:=fun t:Model=>(named t).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row t)
    let par:=fun t:Model=>(liftY t,(test t,fderiv ℝ test t))
    let R:=Fibre→L[ℝ] CriticalEmbedding.E qFrame
    let Par:=CoreMark × (R × (Model→L[ℝ] R))
    let graph:Set (Par×Fibre):={z | ∃ hk:z.1.1∈HistK idx,
      HistEnergy idx (⟨z.1.1,hk⟩,z.2)=1 ∧ z.1.2.1 z.2=0 ∧
      ‖z.1.2.1-nom gi z.1.1‖≤ζ/2 ∧ ‖z.1.2.2-HistFast gi z.1.1‖≤ζ/2}
    ContDiffOn ℝ ∞ par V ∧ par x∈Prod.fst '' graph ∧
      ∀k,1≤k→k≤Jraw+1→∀y∈Kbuf,b₀^k*‖iteratedFDeriv ℝ k par y‖≤Kraw := by
  classical
  intro prices ζ history mOrd NOrd centers l i w V room rawForce hr oldData picked sectorAt keyAt
    liftAt atUpdate Jraw hOrd Kbuf hKbuf inside
  obtain ⟨Kraw,oneK,rawPrice⟩ :=
    picked.choose_spec.choose_spec.choose_spec.1.2 Jraw hOrd Kbuf hKbuf inside
  refine ⟨Kraw,oneK,?_⟩
  intro x hx gi key liftY ticket tile idx state low b₀ hb h1 hs D₀ upd named test par R Par graph
  have inTile : key∈HistK idx := ticket.choose_spec.1
  let cellTicket:=ticket.choose_spec.2 state low b₀ hb h1 hs D₀
  obtain ⟨u,_⟩:=cellTicket.choose_spec.choose_spec.choose_spec.1
  let σ:Fibre:=u.val.val
  have hker:σ∈(upd.row x).ker:=u.val.property.1
  have hunit:upd.metric x σ σ=1:=u.val.property.2
  obtain ⟨_,_,_,sUpd,_,updCore,_,_,rowAt,atX⟩:=(atUpdate state low b₀ hb h1 hs D₀).choose_spec
  obtain ⟨si,ki,li,eqs⟩:=((atX x hx).2.2 one).2
  obtain ⟨es,ek,el,baseEq,_,hKey,hMark,hLift,_,_,_,_,fit,reg,whole⟩:=eqs
  subst si
  subst ki
  subst li
  have foot : (Tg.decode gi key).1=(ag.nativeCharts centers terminalWidth i).symm x := by
    change _=(ag.chart i).symm (w.point x)
    exact congrArg (fun p:PaidMark n M lowerₚ upperₚ=>p.1) hMark
  have readUnit:=updCore x hx gi key hKey (shared gi i baseEq) foot σ σ
  rw [sUpd,oldData.2.2.2.2.2.1] at readUnit
  have unit : HistEnergy idx (⟨key,inTile⟩,σ)=1:=readUnit.symm.trans hunit
  have ker : test x σ=0 := by
    apply (named x).symm.injective
    exact (((whole x hx).2.1 σ).symm.trans (show upd.row x σ=0 from hker)).trans
      (map_zero (named x).symm).symm
  have close:=fit (ζ/2) (ζ/2) (by simpa only[min_self] using spent.choose)
  refine ⟨reg,⟨(par x,σ),?_,rfl⟩,?_⟩
  · change ∃ h:liftY x∈HistK idx,HistEnergy idx (⟨liftY x,h⟩,σ)=1 ∧ test x σ=0 ∧
      ‖test x-nom gi (liftY x)‖≤ζ/2 ∧ ‖fderiv ℝ test x-HistFast gi (liftY x)‖≤ζ/2
    rw [hLift]
    exact ⟨inTile,unit,ker,by simpa only[min_self] using close.1.le,close.2.le⟩
  · intro k hk hJ y hy
    simpa only[par,test,rowAt] using rawPrice state low b₀ hb h1 hs D₀ x hx k hk hJ y hy

#print axioms native_spent_room_raw_parameters

section AngularEnergy

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

private theorem native_ground_coefficient_zero {y : Model} (hy : y∈N.domain)
    (f : StrongDual ℝ (CriticalEmbedding.E k))
    (off : N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm f)=0) : f=0 := by
  have orthogonal (a : CriticalEmbedding.E (criticalDim n)) : f ((N.frame y).adjoint a)=0 := calc
    _ = inner ℝ ((N.frame y).adjoint a) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm f) :=
      ((real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply).symm
    _ = inner ℝ a (N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm f)) :=
      (N.frame y).adjoint_inner_left _ a
    _ = 0 := by rw [off,inner_zero_right]
  let read := f.toLinearMap.comp ((N.row y).toLinearMap.comp N.stress.symm.toLinearMap)
  have vanishes : read=0 := by
    apply (symmetricSquareRelations Model).linearMap_qext
    apply TensorProduct.ext'
    intro v w
    change f (N.row y (N.stress.symm (symmetricSquareProduct Model v w)))=0
    rw [N.shape y hy v w,map_smul,orthogonal,smul_zero]
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨q,rfl⟩ := N.onto y hy a
  have h := DFunLike.congr_fun vanishes (N.stress q)
  change f (N.row y (N.stress.symm (N.stress q)))=0 at h
  simpa only [LinearEquiv.symm_apply_apply] using h

/-- The positive phase Gram forces some real ground vector to survive in the
actual normal frame. Its square therefore contributes strictly positive mass. -/
private theorem native_angular_ground_energy_pos
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] {basis : Module.Basis (Fin n) ℝ Model}
    {ξ : Model×Z→StrongDual ℝ Model} {anchor : Model×Z}
    («G» : NativeAngularField N basis (fderiv ℝ N.row) ξ anchor)
    (p : Model×Z) (hp : p∈«G».guard) : 0<N.groundEnergy p.1 (ξ p) («G».right p 0) («G».right p 1) := by
  by_contra! small
  change ‖«G».realGround 0 p‖^2+‖«G».realGround 1 p‖^2≤0 at small
  have off (b : Fin 2) : «G».realGround b p=0 := by
    by_contra h
    have pos := sq_pos_of_pos (norm_pos_iff.mpr h)
    fin_cases b <;> nlinarith only [small,pos,sq_nonneg ‖«G».realGround 0 p‖,sq_nonneg ‖«G».realGround 1 p‖]
  have zeroCoeff (b : Fin 2) : metricRowCoefficient (N.metric p.1) (N.row p.1)
      (mixedStressCovector N.stress (ξ p) («G».right p b))=0 :=
    native_ground_coefficient_zero N («G».inDomain p hp) _ (off b)
  let pair := nativePhysicalPair N.stress (N.metric p.1) basis (N.row p.1) (fderiv ℝ N.row p.1)
    (ξ p) («G».right p) («G».left p)
  have last : pair.2=0 := by
    ext i a <;> simp [pair,nativePhysicalPair,fullShapeJetTable,fullShapeJetTableFor,zeroCoeff,
      openedRightTable,physicalRightColumns,columnsOfRealImag,Fintype.linearCombination_apply_single]
  have positive : (phaseRowGram pair.1 pair.2).PosDef := («G».physical p hp).2.2.2.2.2.2.1
  have diag := positive.diag_pos (i:=(0:Fin 2))
  simpa [last,phaseRowGram] using diag

/-- Positive weights for the actual finite columns. The unit offset keeps
every selected column present while the moment equation sets its target. -/
private theorem native_exact_positive_node_weights {T V : Type*} [Fintype T] [Nonempty T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : T → V) (signed : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u)
    (target : V) :
    let aim := target - ∑ i, v i
    let z := matrixExponentialMomentInverse v aim
    let w := fun i => 1 + Real.exp (inner ℝ (v i) z)
    (∀ i, 1 < w i) ∧ (∑ i, w i • v i) = target ∧ ∀ i, w i ≤ ∑ t, w t := by
  classical
  intro aim z w
  have full : (∑ i, Real.exp (inner ℝ (v i) z) • v i) = aim := by
    change matrixExponentialMoment v (matrixExponentialMomentInverse v aim) = aim
    rw [matrixExponentialMomentInverse_moment v signed]
  have positive (i : T) : 1 < w i := lt_add_of_pos_right _ (Real.exp_pos _)
  refine ⟨positive,?_,fun i => Finset.single_le_sum
    (fun t _ => zero_le_one.trans (positive t).le) (Finset.mem_univ i)⟩
  simp only [w,add_smul,one_smul,Finset.sum_add_distrib,full,aim]
  abel

private theorem native_kernel_metric_test {y : Model} (hy : y∈N.domain)
    {dim : ℕ} (coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (a : CriticalEmbedding.E dim) (ha : a≠0) :
    ∃ v : (N.row y).ker,(v:Fibre)≠0 ∧
      ∀ w : (N.row y).ker,N.metric y w v=inner ℝ a (coordinates w) := by
  let K := (N.row y).ker
  let T : K →L[ℝ] StrongDual ℝ K :=
    (metricRowTranspose K.subtypeL).comp ((N.metric y).toContinuousLinearMap.flip.comp K.subtypeL)
  have inj : Injective T := by
    change Injective T.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.eq_bot_iff.mpr
    intro v hv
    by_contra nz
    have nv : (v:Fibre)≠0 := fun h => nz (Subtype.ext h)
    have eq := DFunLike.congr_fun (show T v=0 from hv) v
    exact (N.positive y hy v nv).ne' eq
  have dimEq : Module.finrank ℝ K=Module.finrank ℝ (StrongDual ℝ K) := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ K) := Subspace.dual_finrank_eq.symm
      _ = _ := (LinearMap.toContinuousLinearMap : Module.Dual ℝ K ≃ₗ[ℝ] StrongDual ℝ K).finrank_eq
  let target := (InnerProductSpace.toDual ℝ _ a).comp coordinates.toContinuousLinearMap
  obtain ⟨v,hv⟩ := (T.toLinearMap.linearEquivOfInjective inj dimEq).surjective target
  have eval (w : K) : N.metric y w v=inner ℝ a (coordinates w) := DFunLike.congr_fun hv w
  refine ⟨v,?_,eval⟩
  intro zero
  have e := eval (coordinates.symm a)
  rw [zero,map_zero,coordinates.apply_symm_apply] at e
  exact (real_inner_self_pos.mpr ha).ne e

private theorem native_tagged_source_embedding {T : Type*} {B : T→Type*}
    [∀ t,MeasurableSpace (B t)] (t:T) : MeasurableEmbedding (@Sigma.mk T B t) := by
  classical
  refine ⟨sigma_mk_injective,Measurable.of_le_map (iInf_le _ t),?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  change MeasurableSet ((Sigma.mk i) ⁻¹' (Sigma.mk t '' s))
  by_cases eq : i=t
  · subst i
    simpa only [sigma_mk_injective.preimage_image] using hs
  · rw [Set.preimage_image_sigmaMk_of_ne eq s]
    exact MeasurableSet.empty

/-- A site's named smooth columns and the performed intensity on its original kernel. -/
structure NativeSiteForcing (T:Type*) [Fintype T] (y:Model) (mask:Model→ℝ) where
  window : Set Model
  opened : IsOpen window
  center : y∈window
  column : Model→T→StrongDual ℝ Fibre
  intensity : ℝ→Model→T→ℝ
  column_smooth : ∀ t,ContDiffOn ℝ ∞ (fun x=>column x t) window
  intensity_smooth : ∀ C t,ContDiffOn ℝ ∞ (fun x=>intensity C x t) window
  reading : ∀ x∈window,∀ C,∀ v∈(N.row x).ker,
    (∑ t,intensity C x t • column x t) v=(mask x)^2*N.forcing x v
  positive : ∃ C₀>0,∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆window ∧ ∀ C≥C₀,
    (∀ x∈W,∀ t,1< intensity C x t) ∧ ∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ P≥0,
      ∀ t k,k≤J → ∀ x∈K,‖iteratedFDeriv ℝ k (fun z=>intensity C z t) x‖≤P

end AngularEnergy
end SpentRoomHistory

/- PhysicalMeanMenu takes a Type-valued stress fibre. The abstract history,
site forcing and terminal installation retain their independent universes. -/
section PhysicalRoomMenus
variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (jg : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable {I : ∀ i:Tg.ids,Finset (↥(Tg.K i))} {W : ∀ i,↥(I i)→Set (HeldChartMark (CriticalEmbedding.E n) (n/20))}
  (subK : ∀ i l,W i l⊆Tg.K i)
  (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (coords : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (μ : Tg.ids→ℝ→(HeldChartMark (CriticalEmbedding.E n) (n/20))×Fibre→∀ d,Measure (NativeMarkSource 96 d))
  (L : Tg.ids→ℝ→(HeldChartMark (CriticalEmbedding.E n) (n/20))×Fibre→∀ d,Set (NativeMarkSource 96 d))
  (ord : Tg.ids → Fin qFrame ≃ Fin («D».beforePulse) ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))
  (frame : Tg.ids → ∀ x:M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] (normalSpace (I := (𝓘(ℝ,(CriticalEmbedding.E n)))) f) x)
  (nom : Tg.ids→(HeldChartMark (CriticalEmbedding.E n) (n/20))→Fibre→L[ℝ]CriticalEmbedding.E qFrame)
  (starts : Tg.ids→(CriticalEmbedding.E n)→(Window (Register n) (Endpoint.InvoicePrimitives.physicalTerminalLabels ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength))) (Fin («D».beforePulse)) (Fin 2) n (criticalDim n) (criticalDim n))) (j:ℕ) (ηRow r tol Kname qRad:ℝ) (high:ℕ→ℕ→ℝ)
local notation "HistIndex" => Σ i:Tg.ids, ↥(I i)×Bool
local notation "HistK" => (fun a:HistIndex => W a.1 a.2.1)
local notation "HistSign" => (fun a:HistIndex => if a.2.2 then (-1:ℝ) else 1)
local notation "HistFast" => (fun (i:Tg.ids) (k:CoreMark) =>
  let β:=fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM (Tg.center i:M)).symm) k.1
  (fderiv ℝ (nom i) k).comp ((0:Model→L[ℝ]Model).prod (β.prod 0)))
local notation "HistEnergy" => (fun (a:HistIndex) (z₀:(↥(HistK a))×Fibre) =>
  let hk:=subK a.1 a.2.1 z₀.1.property
  let Q:=(originalChartTensorEquiv jg (Tg.K_point a.1 z₀.1.val hk).1).symm z₀.2
  stressMetricForm g (Tg.decode a.1 z₀.1.val).1 Q Q)
local notation "HistMu" => (fun (a:HistIndex) z d => μ a.1 (HistSign a) z d)
local notation "HistSupport" => (fun (a:HistIndex) z d => L a.1 (HistSign a) z d)
local notation "RoomBook" => NativeSignedUnitCellBook jg gm coords HistK (fun a:HistIndex => nom a.1)
  (fun a:HistIndex => HistFast a.1) HistEnergy HistSign HistMu HistSupport
variable {roomJetPrice : Option (↥(rg).centers → ℝ)}
local notation "SpentRoomAt" => native_funded_room_history_spent
  (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
  (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
  (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
  (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
  (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
  (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
  (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
local notation:max "SpentRoom" receipt:arg => SpentRoomAt receipt roomJetPrice

section PhysicalAngularEnergy

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

/-- On the tagged union, every selected component retains its original measure,
mark and integrated column. All coefficients refer to that common-source menu. -/
abbrev NativeTaggedMeanMenu {T : Type*} [Fintype T] {B : T→Type*}
    [∀ t,MeasurableSpace (B t)] {y:Model} (hy:y∈N.domain) {dim:ℕ}
    (coordinates:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (menu:∀ t,PhysicalMeanMenu N y hy (B t)) (slot:∀ t,Fin (menu t).count) : Prop :=
  ∃ Q : PhysicalMeanMenu N y hy (Σ t,B t),Q.count=Fintype.card T ∧
    Q.dim=dim ∧ HEq Q.coordinates coordinates ∧ ∃ index : Fin Q.count ≃ T,
      (∀ j,Q.law j=Measure.map (Sigma.mk (index j)) ((menu (index j)).law (slot (index j)))) ∧
      (∀ j (s:Set (B (index j))),Q.law j (Sigma.mk (index j) '' s)=(menu (index j)).law (slot (index j)) s) ∧
      (∀ j (θ:B (index j)),Q.mark j ⟨index j,θ⟩=(menu (index j)).mark (slot (index j)) θ) ∧
      (∀ j,Q.column j=(menu (index j)).column (slot (index j))) ∧ Q.Signed ∧
      (∑ j,Q.positiveWeight j • Q.vector j=0) ∧
      ∀ v:CriticalEmbedding.E Q.dim,∑ j,Q.gramCoefficient v j • Q.vector j=v

private theorem native_tagged_menu_of_signed_columns {T : Type*} [Fintype T] [Nonempty T]
    {B:T→Type*} [∀ t,MeasurableSpace (B t)] {y:Model} (hy:y∈N.domain)
    {dim:ℕ} (coordinates:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (menu:∀ t,PhysicalMeanMenu N y hy (B t)) (slot:∀ t,Fin (menu t).count)
    (signed:∀ x:CriticalEmbedding.E dim,x≠0 → ∃ t,
      0< inner ℝ x (coordinates (N.projectMean y hy ((menu t).column (slot t))))) :
    NativeTaggedMeanMenu N hy coordinates menu slot := by
  classical
  let index := (Fintype.equivFin T).symm
  let mark := fun p:Σ t,B t => (menu p.1).mark (slot p.1) p.2
  let Q : PhysicalMeanMenu N y hy (Σ t,B t) :=
    { count := Fintype.card T
      count_pos := Fintype.card_pos
      dim := dim
      coordinates := coordinates
      law := fun j=>Measure.map (Sigma.mk (index j)) ((menu (index j)).law (slot (index j)))
      mark := fun _=>mark
      integrable := fun j=>(native_tagged_source_embedding (index j)).integrable_map_iff.mpr
        ((menu (index j)).integrable (slot (index j))) }
  have same (j:Fin Q.count) : Q.column j=(menu (index j)).column (slot (index j)) :=
    (native_tagged_source_embedding (index j)).integral_map (fun p=>N.primaryIntegrand y (mark p))
  have measureRead (j:Fin Q.count) (s:Set (B (index j))) :
      Q.law j (Sigma.mk (index j) '' s)=(menu (index j)).law (slot (index j)) s := by
    change (Measure.map (Sigma.mk (index j)) _) (Sigma.mk (index j) '' s)=_
    rw [(native_tagged_source_embedding (index j)).map_apply,sigma_mk_injective.preimage_image]
  have sign : Q.Signed := by
    intro x nx
    obtain ⟨t,hit⟩ := signed x nx
    refine ⟨index.symm t,?_⟩
    change 0< inner ℝ (coordinates (N.projectMean y hy (Q.column (index.symm t)))) x
    rw [same,index.apply_symm_apply,real_inner_comm]
    exact hit
  exact ⟨Q,rfl,rfl,HEq.rfl,index,fun _=>rfl,measureRead,fun _ _=>rfl,same,sign,
    Q.positiveWeight_moment sign,Q.gramCoefficient_moment sign⟩

/-- A common physical cover for the named sites preserves each component measure,
mark, complete integrated column, coordinates and exponential/Gram intensities. -/
abbrev NativeSupportedMeanCover {Site:Type*} [Fintype Site] {B:Site→Type*}
    [∀ s,MeasurableSpace (B s)] {x:Model} (hx:x∈N.domain)
    (Q:∀ s,PhysicalMeanMenu N x hx (B s)) (mask gate:Site→ℝ) : Prop :=
  ∃ A:PhysicalMeanCover N x hx (Σ s,B s),A.count=Fintype.card Site ∧
    ∃ index:Fin A.count≃Site,
      (∀ i,A.mask i=mask (index i) ∧ A.guard i=gate (index i) ∧
        (A.menu i).dim=(Q (index i)).dim ∧ HEq (A.menu i).coordinates (Q (index i)).coordinates ∧
        ∃ eq:(A.menu i).count=(Q (index i)).count,∀ j,
          (A.menu i).law j=Measure.map (Sigma.mk (index i)) ((Q (index i)).law (Fin.cast eq j)) ∧
          (∀ U:Set (B (index i)),(A.menu i).law j (Sigma.mk (index i) '' U)=(Q (index i)).law (Fin.cast eq j) U) ∧
          (∀ θ:B (index i),(A.menu i).mark j ⟨index i,θ⟩=(Q (index i)).mark (Fin.cast eq j) θ) ∧
          (A.menu i).column j=(Q (index i)).column (Fin.cast eq j) ∧
          ∀ b m target,(A.menu i).intensity b m target j=(Q (index i)).intensity b m target (Fin.cast eq j)) ∧
      ∀ order C target,
        A.leading (A.selected order C target)=
          ∑ s,(Q s).fullMean ((Q s).intensity (if order=0 then C*(gate s)^2 else 0) (mask s) target) ∧
        ∀ v∈(N.row x).ker,A.leading (A.selected order C target) v=target v

private theorem native_supported_mean_cover {Site:Type*} [Fintype Site] {B:Site→Type*}
    [∀ s,MeasurableSpace (B s)] {x:Model} (hx:x∈N.domain)
    (Q:∀ s,PhysicalMeanMenu N x hx (B s)) (signed:∀ s,(Q s).Signed)
    (mask gate:Site→ℝ) (partition:(∑ s,(mask s)^2)=1) :
    NativeSupportedMeanCover N hx Q mask gate := by
  classical
  let index := (Fintype.equivFin Site).symm
  let mark (s:Site) (j:Fin (Q s).count) (p:Σ t,B t) :=
    if h:p.1=s then (Q p.1).mark (Fin.cast (congrArg (fun t=>(Q t).count) h.symm) j) p.2
    else (Q p.1).mark ⟨0,(Q p.1).count_pos⟩ p.2
  have own (s:Site) (j:Fin (Q s).count) (θ:B s) : mark s j ⟨s,θ⟩=(Q s).mark j θ := by simp [mark]
  let lifted (s:Site) : PhysicalMeanMenu N x hx (Σ t,B t) :=
    { count := (Q s).count
      count_pos := (Q s).count_pos
      dim := (Q s).dim
      coordinates := (Q s).coordinates
      law := fun j=>Measure.map (Sigma.mk s) ((Q s).law j)
      mark := mark s
      integrable := fun j=>(native_tagged_source_embedding s).integrable_map_iff.mpr (by
        simpa only [Function.comp_def,own] using (Q s).integrable j) }
  have column (s:Site) (j:Fin (Q s).count) : (lifted s).column j=(Q s).column j := by
    change (∫ p,N.primaryIntegrand x (mark s j p) ∂(Measure.map (Sigma.mk s) ((Q s).law j)))=
      ∫ θ,N.primaryIntegrand x ((Q s).mark j θ) ∂((Q s).law j)
    rw [(native_tagged_source_embedding s).integral_map]
    simp only [Function.comp_apply,own]
  have vector (s:Site) : (lifted s).vector=(Q s).vector := by
    funext j
    exact congrArg (fun H=>(Q s).coordinates (N.projectMean x hx H)) (column s j)
  have intensity (s:Site) (b m:ℝ) (target:StrongDual ℝ Fibre) (j:Fin (Q s).count) :
      (lifted s).intensity b m target j=(Q s).intensity b m target j := by
    simp only [PhysicalMeanMenu.intensity,PhysicalMeanMenu.positiveWeight,PhysicalMeanMenu.gramCoefficient,vector] <;> rfl
  let A : PhysicalMeanCover N x hx (Σ s,B s) :=
    { count := Fintype.card Site
      menu := fun i=>lifted (index i)
      signed := fun i=>by simpa only [PhysicalMeanMenu.Signed,vector] using signed (index i)
      mask := fun i=>mask (index i)
      «guard» := fun i=>gate (index i)
      partition := (index.sum_comp (fun s=>(mask s)^2)).trans partition }
  refine ⟨A,rfl,index,?_,?_⟩
  · intro i
    let s := index i
    refine ⟨rfl,rfl,rfl,HEq.rfl,rfl,?_⟩
    intro j
    refine ⟨rfl,?_,own s j,column s j,fun b m target=>intensity s b m target j⟩
    intro U
    change (Measure.map (Sigma.mk s) _) (Sigma.mk s '' U)=_
    rw [(native_tagged_source_embedding s).map_apply,sigma_mk_injective.preimage_image]
  · intro order C target
    let b := fun s=>if order=0 then C*(gate s)^2 else 0
    refine ⟨?_,A.selected_reading order C target⟩
    calc
      A.leading (A.selected order C target) =
        ∑ i,(Q (index i)).fullMean ((Q (index i)).intensity (b (index i)) (mask (index i)) target) := by
          change (∑ i,(lifted (index i)).fullMean ((lifted (index i)).intensity (b (index i)) (mask (index i)) target))=_
          apply Finset.sum_congr rfl
          intro i _
          change (∑ j,(lifted (index i)).intensity _ _ target j • (lifted (index i)).column j)=_
          simp only [intensity,column,PhysicalMeanMenu.fullMean]
      _ = _ := index.sum_comp (fun s=>(Q s).fullMean ((Q s).intensity (b s) (mask s) target))

private theorem native_named_intensity {T : Type*} [Fintype T] [Nonempty T] {Θ : Type*}
    [MeasurableSpace Θ] {x:Model} (hx:x∈N.domain) (Q:PhysicalMeanMenu N x hx Θ)
    {dim:ℕ} (frame:(N.row x).ker≃L[ℝ]CriticalEmbedding.E dim) (index:Fin Q.count≃T)
    (dimEq:Q.dim=dim) (coordsEq:HEq Q.coordinates frame)
    (H:T→StrongDual ℝ Fibre) (columns:∀ j,Q.column j=H (index j)) (signed:Q.Signed)
    (b m:ℝ) (target:StrongDual ℝ Fibre) :
    let v := fun t=>frame (N.projectMean x hx (H t))
    let u := frame (N.projectMean x hx target)
    (∀ j,Q.intensity b m target j=b*Real.exp (inner ℝ (v (index j)) (matrixExponentialMomentInverse v 0)) +
      m^2*inner ℝ (v (index j)) ((matrixExponentialHessian v 0).inverse u)) ∧
    ∀ q∈(N.row x).ker,Q.fullMean (Q.intensity b m target) q=m^2*target q := by
  subst dim
  have coord : Q.coordinates=frame := eq_of_heq coordsEq
  intro v u
  have vectors : Q.vector=fun j=>v (index j) := by
    funext j
    change Q.coordinates (N.projectMean x hx (Q.column j))=_
    rw [coord,columns]
  have signs (p:CriticalEmbedding.E Q.dim) (nz:p≠0) : ∃ t,0< inner ℝ (v t) p := by
    obtain ⟨j,hit⟩ := signed p nz
    exact ⟨index j,by simpa only [vectors] using hit⟩
  letI : Nonempty (Fin Q.count) := ⟨⟨0,Q.count_pos⟩⟩
  refine ⟨?_,?_⟩
  · intro j
    have w : Q.positiveWeight j=Real.exp (inner ℝ (v (index j)) (matrixExponentialMomentInverse v 0)) := by
      rw [PhysicalMeanMenu.positiveWeight,vectors]
      exact mean_positive_weight_isometric_reindex v (LinearIsometryEquiv.refl ℝ _) index signs j
    have g : Q.gramCoefficient u j=inner ℝ (v (index j)) ((matrixExponentialHessian v 0).inverse u) := by
      rw [PhysicalMeanMenu.gramCoefficient,vectors]
      exact mean_gram_coefficient_isometric_reindex v (LinearIsometryEquiv.refl ℝ _) index signs u j
    rw [PhysicalMeanMenu.intensity,coord,w,g]
  · have zero : N.projectMean x hx (Q.fullMean (Q.intensity b m target)-m^2 • target)=0 := by
      rw [map_sub,Q.projected_intensity signed,map_smul,sub_self]
    intro q hq
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sub_eq_zero] using
      N.annihilates_of_projectMean_zero x hx _ zero q hq

/-- Match every intensity on the tagged union to its original label and evaluate
its full angular integral on the actual comparison kernel. -/
theorem NativeTaggedMeanMenu.intensity_and_reading {T : Type*} [Fintype T] [Nonempty T]
    {B:T→Type*} [∀ t,MeasurableSpace (B t)] {x:Model} {hx:x∈N.domain}
    {dim:ℕ} {frame:(N.row x).ker≃L[ℝ]CriticalEmbedding.E dim}
    {menu:∀ t,PhysicalMeanMenu N x hx (B t)} {slot:∀ t,Fin (menu t).count}
    (tagged:NativeTaggedMeanMenu N hx frame menu slot) (b m:ℝ) (target:StrongDual ℝ Fibre) :
    let Q := tagged.choose
    let index := tagged.choose_spec.2.2.2.choose
    let v := fun t=>frame (N.projectMean x hx ((menu t).column (slot t)))
    let u := frame (N.projectMean x hx target)
    (∀ j,Q.intensity b m target j=b*Real.exp (inner ℝ (v (index j)) (matrixExponentialMomentInverse v 0)) +
      m^2*inner ℝ (v (index j)) ((matrixExponentialHessian v 0).inverse u)) ∧
    ∀ q∈(N.row x).ker,Q.fullMean (Q.intensity b m target) q=m^2*target q := by
  obtain ⟨_,_,_,columns,signed,_,_⟩ := tagged.choose_spec.2.2.2.choose_spec
  exact native_named_intensity N hx tagged.choose frame tagged.choose_spec.2.2.2.choose
    tagged.choose_spec.2.1 tagged.choose_spec.2.2.1 _ columns signed b m target

#print axioms NativeTaggedMeanMenu.intensity_and_reading

open scoped ENNReal in
private theorem native_angular_columns_positive_span {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} {y : Model} (hy : y∈N.domain)
    {dim : ℕ} (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T→ℕ) (body : ∀ t,Set (NativeMarkSource 96 (d t)))
    (law : ∀ t,Measure (NativeMarkSource 96 (d t))) [∀ t,(law t).IsAddHaarMeasure]
    (compact : ∀ t,IsCompact (body t)) (positive : ∀ t,0<law t (body t))
    {ξ : ∀ t,Model×NativeMarkSource 96 (d t)→StrongDual ℝ Model}
    {anchor : ∀ t,Model×NativeMarkSource 96 (d t)}
    («G» : ∀ t,NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t,NativeMarkSource 96 (d t)) (a : ℝ)
    (maps : ∀ t,MapsTo (fun θ => (y,offset t+a • θ)) (body t) («G» t).guard)
    (signed : ∀ v : (N.row y).ker,(v:Fibre)≠0 → ∃ t,∀ θ∈body t,
      let p := (y,offset t+a • θ)
      0<mixedStressCovector N.stress (ξ t p) (ξ t p) v) :
    let menu := fun t => («G» t).fiberMenu (μ:=law t) (body t) (compact t) y hy (offset t) a
      (maps t) (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
      (EuclideanSpace.equiv (Fin n) ℝ) coords 1
    let z := fun t => (⟨0,one_pos⟩ : Fin (menu t).count)
    let column := fun t => coords (N.projectMean y hy ((menu t).column (z t)))
    (∀ t,(menu t).law (z t)=compactMaterialHaar (body t) (law t)) ∧
    (∀ t (θ : body t),let p := (y,offset t+a • θ.val)
      (menu t).mark (z t) θ=N.complexColumnMark y (ξ t p) ((«G» t).right p 0) ((«G» t).right p 1)
        (nativeGaussianMass (markHessianForm ((«G» t).hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
    (∃ ε r : ℝ,0<ε ∧ 0<r ∧ ∀ V : T→CriticalEmbedding.E dim,(∀ t,‖V t-column t‖≤ε) →
      (∀ x : CriticalEmbedding.E dim,‖x‖=1 → ∃ t,r≤ inner ℝ x (V t)) ∧
      closedBall (0 : CriticalEmbedding.E dim) r⊆convexHull ℝ (range V)) ∧ NativeTaggedMeanMenu N hy coords menu z := by
  classical
  intro menu z column
  have reading (t:T) := («G» t).fiberMenu_column (μ:=law t) (body t) (compact t) y hy (offset t) a
    (maps t) (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
    (EuclideanSpace.equiv (Fin n) ℝ) coords 1
  have sameLaw (t:T) : (menu t).law (z t)=compactMaterialHaar (body t) (law t) := by
    simpa using (reading t).1
  have sameMark (t:T) (θ:body t) := (reading t).2.1 θ
  simp only [one_mul,mul_one] at sameMark
  refine ⟨sameLaw,sameMark,?_⟩
  have signs (x:CriticalEmbedding.E dim) (nx:x≠0) : ∃ t,0< inner ℝ x (column t) := by
    obtain ⟨v,nv,eval⟩ := native_kernel_metric_test N hy coords x nx
    obtain ⟨t,observed⟩ := signed v nv
    let P := menu t
    let H := P.column (z t)
    let f := fun θ : body t => N.primaryIntegrand y (P.mark (z t) θ) v
    have strict (θ : body t) : 0<f θ := by
      let p := (y,offset t+a • θ.val)
      have inside := maps t θ.property
      have energy := native_angular_ground_energy_pos N («G» t) p inside
      have mass := nativeGaussianMass_pos _ ((«G» t).damping_definite (EuclideanSpace.equiv (Fin n) ℝ) inside)
      change 0<N.primaryIntegrand y ((menu t).mark (z t) θ) v
      rw [sameMark t θ,N.complexColumnMark_value,ContinuousLinearMap.smul_apply,smul_eq_mul]
      exact (mul_pos (mul_pos (mul_pos mass (by norm_num : 0<(1/2:ℝ))) energy)
        (observed θ.val θ.property)).trans_eq (by ring)
    have lawPos : 0<P.law (z t) univ := by
      rw [sameLaw]
      have m := congrArg (fun ν : Measure (NativeMarkSource 96 (d t)) => ν univ)
        (compactMaterialHaar_spec (body t) (law t) (compact t)).2
      have e : (compactMaterialHaar (body t) (law t)) univ=law t (body t) := by
        simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
          Measure.restrict_apply_univ] using m
      rw [e]
      exact positive t
    have full : Function.support f=univ := by
      ext θ
      simp [Function.mem_support,(strict θ).ne']
    have fi : Integrable f (P.law (z t)) :=
      (ContinuousLinearMap.apply ℝ ℝ (v:Fibre)).integrable_comp (P.integrable (z t))
    have actual : 0<H v := by
      change 0<((∫ θ,N.primaryIntegrand y (P.mark (z t) θ) ∂P.law (z t)) v)
      rw [ContinuousLinearMap.integral_apply (P.integrable (z t))]
      exact (integral_pos_iff_support_of_nonneg (fun θ => (strict θ).le) fi).mpr (by rw [full]; exact lawPos)
    have orth := metricKernelProjection_orthogonal (N.metric y) (N.row y) ((N.metric y).symm H) v.val v.property
    change N.metric y ((N.metric y).symm H-(N.projectMean y hy H : Fibre)) v=0 at orth
    rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at orth
    refine ⟨t,?_⟩
    change 0< inner ℝ x (coords (N.projectMean y hy H))
    rw [←eval,←sub_eq_zero.mp orth]
    exact actual
  exact ⟨finite_positive_span_stable column signs,native_tagged_menu_of_signed_columns N hy coords menu z signs⟩

private theorem native_fixed_body_spatial_column {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {basis : Module.Basis (Fin n) ℝ Model} {ξ : Model×Z→StrongDual ℝ Model} {anchor : Model×Z}
    («G» : NativeAngularField N basis (fderiv ℝ N.row) ξ anchor)
    (body : Set Z) (compact : IsCompact body) (law : Measure Z) [law.IsAddHaarMeasure]
    (O : Set Model) (op : IsOpen O) (onD : O⊆N.domain) (offset : Model→Z) (a:ℝ)
    (smooth : ContDiffOn ℝ ∞ offset O)
    (inside : ∀ x∈O,MapsTo (fun θ=>(x,offset x+a • θ)) body «G».guard) :
    let H := fun x:Model => ∫ θ:body,«G».unitColumn (x,offset x+a • θ.val) ∂compactMaterialHaar body law
    ContDiffOn ℝ ∞ H O ∧ (∀ x (hx:x∈O) {dim:ℕ} (frame:(N.row x).ker≃L[ℝ]CriticalEmbedding.E dim),
      let menu := «G».fiberMenu (μ:=law) body compact x (onD hx) (offset x) a (inside x hx)
        (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
        (EuclideanSpace.equiv (Fin n) ℝ) frame 1
      H x=menu.column ⟨0,one_pos⟩) ∧ ∀ K:Set Model,IsCompact K → K⊆O → ∀ J:ℕ,∃ C≥0,
        ∀ k≤J,∀ x∈K,‖iteratedFDeriv ℝ k H x‖≤C*(compactMaterialHaar body law).real univ := by
  intro H
  letI : CompactSpace body := isCompact_iff_compactSpace.mp compact
  let ν := compactMaterialHaar body law
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec body law compact).1
  let domain : Set (Z×Model) := Prod.snd ⁻¹' O
  let p := fun q:Z×Model => (q.2,offset q.2+a • q.1)
  let support := domain∩p ⁻¹' «G».guard
  have pSmooth : ContDiffOn ℝ ∞ p domain :=
    contDiffOn_snd.prodMk ((smooth.comp contDiffOn_snd (fun _ h=>h)).add
      (contDiffOn_const.smul contDiffOn_fst))
  have opened : IsOpen support :=
    pSmooth.continuousOn.isOpen_inter_preimage (op.preimage continuous_snd) «G».isOpen_guard
  refine ⟨compact_parameter_integral_smoothOn ν support opened O op (fun q=>«G».unitColumn (p q))
    («G».unitColumn_smooth.comp (pSmooth.mono inter_subset_left) (fun _ h=>h.2))
    ((↑):body→Z) continuous_subtype_val (fun x hx θ=>⟨hx,inside x hx θ.property⟩),?_,?_⟩
  · intro x hx dim frame
    have reading := «G».affineColumnMean_original body compact law (x,offset x,a) (onD hx) (inside x hx)
      (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const frame
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>rfl) (fun _=>rfl)
    simpa only [NativeAngularField.affineColumnMean,NativeAngularField.affineColumnRaw,
      nativeAffineGroundPoint,one_mul,one_smul] using reading
  · exact exists_compact_parameter_integral_price ν support opened O op (fun q=>«G».unitColumn (p q))
      («G».unitColumn_smooth.comp (pSmooth.mono inter_subset_left) (fun _ h=>h.2))
      ((↑):body→Z) continuous_subtype_val (fun x hx θ=>⟨hx,inside x hx θ.property⟩)

private theorem native_radial_column_quadrature {X Z B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (F:X×Z→B) (guard:Set (X×Z)) (opened:IsOpen guard) (regular:ContDiffOn ℝ ∞ F guard)
    (K:Set X) (compact:IsCompact K) (body:Set Z) (cb:IsCompact body)
    (law:Measure Z) [law.IsAddHaarMeasure] (shift:X→Z) (continuous:ContinuousOn shift K) (rad:ℝ)
    (maps:∀ x∈K,∀ a∈Icc (0:ℝ) rad,∀ θ∈body,(x,shift x+a • θ)∈guard) :
    let ν := compactMaterialHaar body law
    ∃ L>0,∀ x∈K,∀ a∈Icc (0:ℝ) rad,∀ θ:body,
      let mark := fun η:body=>F (x,shift x+a • η.val)
      ‖ν.real univ • mark θ-∫ η,mark η ∂ν‖≤(2*L*a)*ν.real univ := by
  intro ν
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec body law cb).1
  letI : CompactSpace body := isCompact_iff_compactSpace.mp cb
  let parameterSet := K ×ˢ (Icc (0:ℝ) rad ×ˢ body)
  let track := fun p:X×(ℝ×Z)=>(p.1,shift p.1+p.2.1 • p.2.2)
  let core := track '' parameterSet
  have joint : ContinuousOn track parameterSet := continuousOn_fst.prodMk ((continuous.comp continuousOn_fst
    (fun _ hp=>hp.1)).add (((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd)).continuousOn))
  have cc : IsCompact core := (compact.prod (isCompact_Icc.prod cb)).image_of_continuousOn joint
  have inside : core⊆guard := by
    rintro _ ⟨p,hp,rfl⟩
    exact maps p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  obtain ⟨D₁,bound⟩ := cc.exists_bound_of_continuousOn
    ((regular.fderiv_of_isOpen opened (m:=0) (by simp)).continuousOn.mono inside)
  obtain ⟨R,size⟩ := cb.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (id:Z→Z) body)
  let L := (1+max 0 D₁)*(1+max 0 R)
  have dpos : 0<1+max 0 D₁ := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  have rpos : 0<1+max 0 R := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  refine ⟨L,mul_pos dpos rpos,?_⟩
  intro x hx a ha θ mark
  let p := (x,shift x)
  let q := fun η:body=>(x,shift x+a • η.val)
  have segment_inside (η:body) : segment ℝ p (q η)⊆core := by
    rw [segment_eq_image]
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(x,(u*a,η.val)),⟨hx,⟨⟨mul_nonneg hu.1 ha.1,
      (mul_le_of_le_one_left ha.1 hu.2).trans ha.2⟩,η.property⟩⟩,?_⟩
    apply Prod.ext
    · change x=(1-u) • x+u • x
      module
    · change shift x+(u*a) • η.val=(1-u) • shift x+u • (shift x+a • η.val)
      module
  have compare (η:body) : ‖mark η-F p‖≤L*a := by
    have convex : Convex ℝ (segment ℝ p (q η)) := by apply convex_segment
    have there (z) (hz:z∈segment ℝ p (q η)) := inside (segment_inside η hz)
    have delta := convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(regular.contDiffAt (opened.mem_nhds (there z hz))).differentiableAt (by simp))
      (fun z hz=>(bound z (segment_inside η hz)).trans ((le_max_right 0 D₁).trans (le_add_of_nonneg_left zero_le_one)))
      (left_mem_segment ℝ p (q η)) (right_mem_segment ℝ p (q η))
    have distance : ‖q η-p‖=a*‖η.val‖ := by
      change max ‖x-x‖ ‖(shift x+a • η.val)-shift x‖=_
      simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1,max_eq_right (mul_nonneg ha.1 (norm_nonneg η.val))]
    rw [distance] at delta
    have length : ‖η.val‖≤1+max 0 R :=
      (size η.val η.property).trans ((le_max_right 0 R).trans (le_add_of_nonneg_left zero_le_one))
    exact delta.trans (by calc
      _ ≤ (1+max 0 D₁)*(a*(1+max 0 R)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left length ha.1) dpos.le
      _ = L*a := by dsimp [L]; ring)
  have marking : Continuous q := continuous_const.prodMk (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have all : Continuous mark := continuous_iff_continuousOn_univ.mpr <|
    regular.continuousOn.comp marking.continuousOn (fun η _=>maps x hx a ha η.val η.property)
  have integrable : Integrable mark ν := by
    simpa only [integrableOn_univ] using all.continuousOn.integrableOn_compact (μ:=ν) isCompact_univ
  calc
    _ = ‖∫ η:body,mark θ-mark η ∂ν‖ := by rw [integral_sub (integrable_const _) integrable,integral_const]
    _ ≤ (2*L*a)*ν.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun η=>by
      calc
        _ ≤ ‖mark θ-F p‖+‖mark η-F p‖ := by
          simpa only [dist_eq_norm,norm_sub_rev (F p) (mark η)] using dist_triangle (mark θ) (F p) (mark η)
        _ ≤ L*a+L*a := add_le_add (compare θ) (compare η)
        _ = 2*L*a := by ring)

private theorem native_finite_ground_spectral_floor {Tag:Type*} [Fintype Tag] (mass fee:Tag→ℝ)
    (positive:∀ t,0<mass t) (nonnegative:∀ t,0≤fee t) :
    ∃ ε:ℝ,0<ε ∧ ε≤1 ∧ ∀ t,ε≤min 1 (mass t/(2*(fee t+1))) := by
  classical
  let cap := fun t=>min 1 (mass t/(2*(fee t+1)))
  let candidates := insert 1 (Finset.univ.image cap)
  let present : candidates.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := candidates.min' present
  refine ⟨ε,?_,candidates.min'_le _ (Finset.mem_insert_self _ _),?_⟩
  · rcases Finset.mem_insert.mp (candidates.min'_mem present) with h | h
    · change 0<candidates.min' present
      simpa only [h] using (zero_lt_one : (0:ℝ)<1)
    · obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h
      change 0<candidates.min' present
      rw [←ht]
      exact lt_min zero_lt_one (div_pos (positive t) (mul_pos (by norm_num) (by linarith [nonnegative t])))
  · intro t
    exact candidates.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))

open scoped ENNReal in
/-- An exceptional-set fee for the native ratio retains the original compact
Haar marginal and provides a good point in each positive-mass stratum. -/
private theorem native_original_spectral_marginal {Z X:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ:Measure Z) [μ.IsAddHaarMeasure] (K:Set Z) (compact:IsCompact K)
    {R:X×Z→ℝ} {x:X} {b:Z} {U:Set (X×Z)} {a₀ C:ℝ} {N:ℕ}
    (fee:NativeFiberSampling μ R x b U K a₀ C N) (hc:0≤C) (a:ℝ) (ha:0<a) (small:a≤a₀) :
    let law := compactMaterialHaar K μ
    let rate := fun θ:K=>R (x,b+a • θ.val)
    let price := C/a*(4*(2*(N:ℝ)+3))
    (∀ ε:ℝ,0≤ε → ε≤1 → law (spectralFailure rate ε)≤ENNReal.ofReal (price*ε)) ∧
      ∀ S:Set K,0<law S →
        let margin := min 1 ((law S).toReal/(2*(price+1)))
        0<margin ∧ margin≤1 ∧ ∀ ε:ℝ,0<ε → ε≤margin → ∃ θ∈S,SpectralSeparated (rate θ) ε := by
  intro law rate price
  letI : IsFiniteMeasure law := (compactMaterialHaar_spec K μ compact).1
  let f := fun θ:Z=>R (x,b+a • θ)
  let unitWeight : (fun _:Z=>(1:ℝ≥0∞)) ≤ᵐ[μ.restrict K] (fun _:Z=>(↑(1:ℝ≥0):ℝ≥0∞)) := by
    exact ae_of_all _ fun _=>le_rfl
  have paid := (fee a ha small).2 K compact.measurableSet Subset.rfl (fun _=>(1:ℝ≥0∞)) 1 unitWeight
  have scale : 0≤C/a := div_nonneg hc ha.le
  have pos : 0≤price := mul_nonneg scale (by positivity)
  have bound (ε:ℝ) (hε:0≤ε) (h1:ε≤1) : law (spectralFailure rate ε)≤ENNReal.ofReal (price*ε) := by
    have raw := paid.2.2 ε hε h1
    have unitLaw : (μ.restrict K).withDensity (fun _:Z=>(1:ℝ≥0∞))=μ.restrict K := by
      change (μ.restrict K).withDensity 1=μ.restrict K
      simp
    have ambient : μ.restrict K (spectralFailure f ε)≤
        ENNReal.ofReal (C/a)*ENNReal.ofReal (4*(2*(N:ℝ)+3)*ε) := by
      simpa only [unitLaw,ENNReal.coe_one,one_mul] using raw
    have priced : ENNReal.ofReal (C/a)*ENNReal.ofReal (4*(2*(N:ℝ)+3)*ε)=ENNReal.ofReal (price*ε) := by
      rw [←ENNReal.ofReal_mul scale]
      exact congrArg ENNReal.ofReal (mul_assoc _ _ _).symm
    exact spectral_failure_bound_of_source_law law (μ.restrict K) ((↑):K→Z) measurable_subtype_coe
      (compactMaterialHaar_spec K μ compact).2 f ε _ (ambient.trans_eq priced)
  refine ⟨bound,?_⟩
  intro S mass margin
  have finite := measure_ne_top law S
  have realPos := ENNReal.toReal_pos mass.ne' finite
  have denom : 0<price+1 := by positivity
  have smallPos : 0<margin := lt_min zero_lt_one (div_pos realPos (mul_pos (by norm_num) denom))
  refine ⟨smallPos,min_le_left _ _,?_⟩
  intro ε hε cap
  have low := (le_div_iff₀ (mul_pos (by norm_num : 0<(2:ℝ)) denom)).mp
    (cap.trans (min_le_right _ _))
  have strict : price*ε<(law S).toReal := by
    exact (show price*ε<ε*(2*(price+1)) by nlinarith only [hε,mul_nonneg pos hε.le]).trans_le low
  have less := (bound ε hε.le (cap.trans (min_le_left _ _))).trans_lt
    ((ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg pos hε.le) finite).mpr strict)
  by_contra none
  have sub : S⊆spectralFailure rate ε := by
    intro θ hθ
    by_contra no
    exact none ⟨θ,hθ,spectralSeparated_of_not_failure no⟩
  exact (not_lt_of_ge (measure_mono sub)) less

open CriticalEmbedding.Endpoint.GaussianPrimary in
private theorem native_single_ground_profile {c:ℕ} (size:c=1)
    {p:PolynomialMark (Fin c) n (criticalDim n)} {q:PolynomialMark (Fin 1) n (criticalDim n)}
    (coord coord':Fin n→Model→L[ℝ]ℝ) (g:Fin c→ℕ) (g':Fin 1→ℕ)
    (m:Fin c→Fin n→ℕ) (m':Fin 1→Fin n→ℕ) {χ otherCut:Model→ℝ} (cutoff:χ=otherCut)
    (old:∀ j,g j=0 ∧ ∀ l,m j l=0) (ground:∀ j,g' j=0 ∧ ∀ l,m' j l=0)
    (damp:p.damping=q.damping) (chirp:p.chirp=q.chirp)
    (slots:∀ j,p.realCoeff j=q.realCoeff 0 ∧ p.imagCoeff j=q.imagCoeff 0)
    (im:Bool) (ρ:ℝ) :
    growingPrimaryProfile p χ coord g m true im ρ=growingPrimaryProfile q otherCut coord' g' m' true im ρ := by
  subst c
  have re : p.realCoeff=q.realCoeff := by
    funext j
    have same : j=(0:Fin 1) := Subsingleton.elim _ _
    simpa only [same] using (slots j).1
  have imag : p.imagCoeff=q.imagCoeff := by
    funext j
    have same : j=(0:Fin 1) := Subsingleton.elim _ _
    simpa only [same] using (slots j).2
  funext y
  simp only [growingPrimaryProfile_eq,PolynomialMark.chirped,PolynomialMark.polynomial,damp,chirp,cutoff,
    fun j=>(old j).1,fun j=>(old j).2,fun j=>(ground j).1,fun j=>(ground j).2,
    pow_zero,Finset.prod_const_one,re,imag]

open scoped ENNReal in
private abbrev native_selected_ground_velocity {m:ℕ} («G»:GlobalSamplingPrimary (Fin m) n M)
    (sites:Fin m→FixedGaussianSite n M)
    (same:∀ i,«G».realPosition i=(sites i).realPosition ∧ «G».imagPosition i=(sites i).imagPosition)
    (Ω:Fin m→Type*) [∀ i,MeasurableSpace (Ω i)] (marginal:∀ i,Measure (Ω i))
    (mass intensity:Fin m→ℝ) (total:∀ i,marginal i univ=ENNReal.ofReal (mass i))
    (positive:∀ i,0<mass i) (bright:∀ i,0< intensity i) (J:ℕ)
    (raw:∀ i,SampledGaussianMaterial (sites i).chart (sites i).footprint (sites i).realPosition (sites i).imagPosition
      ((sites i).materialPhase ∘ ((sites i).chart.symm:Model→M)) (((sites i).width:ℝ)^2) J)
    (small:∀ i,((raw i).spatial:ℝ)≤1) (upper:Fin m→ℝ)
    (cap:∀ i,Real.sqrt (mass i)*Real.sqrt (intensity i)*((raw i).profile:ℝ)*(1+(2:ℝ)^J*‖(raw i).frequency‖)≤upper i) :=
  let law : Measure (Fin m) := Measure.sum (fun i=>(marginal i).map (fun _=>i))
  let tagged : law=Measure.sum (fun i=>ENNReal.ofReal (mass i) • Measure.dirac i) := by
    apply congrArg Measure.sum
    funext i
    rw [Measure.map_const,total i]
  letI : IsFiniteMeasure law := by
    constructor
    change law univ<⊤
    rw [tagged,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>(positive i).le)]
    exact ENNReal.ofReal_lt_top
  let cells := fixedLabelCells m
  let weight (i:Fin m) : cells.weight law i=mass i := by
    change (law {i}).toReal=mass i
    have atI : law {i}=ENNReal.ofReal (mass i) := by
      rw [tagged,Measure.sum_apply _ (measurableSet_singleton i),tsum_fintype]
      rw [Finset.sum_eq_single i]
      · simp [Measure.smul_apply,Measure.dirac_apply]
      · intro j _ ne
        simp [Measure.smul_apply,Measure.dirac_apply,ne]
      · simp
    rw [atI,ENNReal.toReal_ofReal (positive i).le]
  let register : (ℕ⊕ℕ)→M→ℝ := Sum.elim (fun j=>if h:j<m then (sites ⟨j,h⟩).materialPhase else 0) (fun _=>0)
  let wavelengths : (ℕ⊕ℕ)→ℝ := Sum.elim (fun j=>if h:j<m then ((sites ⟨j,h⟩).width:ℝ)^2 else 0) (fun _=>0)
  let wave := fun i:Fin m=>((sites i).width:ℝ)^2
  let W := cells.weightField law id («G».reweight intensity) wave
  let table := fun e:OpenPartialHomeomorph M Model=>WeightCarrierTable.integer W sampledPrimaryLabel
    (fun k y=>register k (e.symm y)) wavelengths
  let scalar := fun i:Fin m=>Real.sqrt (cells.weight law i)*Real.sqrt (intensity i)
  let fee := fun i:Fin m => |scalar i| * ((raw i).profile:ℝ)*(1+(2:ℝ)^J*‖(raw i).frequency‖)
  let receipts := fun i:Fin m=>
    let B := raw i
    let S := sites i
    let atoms : (scalar i)^2=mass i*intensity i := by
      rw [scalar,mul_pow,weight i,Real.sq_sqrt (positive i).le,Real.sq_sqrt (bright i).le]
    let re := show EqOn («G».realPosition i ∘ (S.chart.symm:Model→M))
        (GaussianPrimary.realPosition B.frequency B.realShape B.imagShape B.center B.spatial) B.native from by
      rw [(same i).1]
      exact B.realPosition
    let im := show EqOn («G».imagPosition i ∘ (S.chart.symm:Model→M))
        (GaussianPrimary.imagPosition B.frequency B.realShape B.imagShape B.center B.spatial) B.native from by
      rw [(same i).2]
      exact B.imagPosition
    let placed := sampledPrimary_positions_on_material cells law id «G» intensity wave i S.chart B.native _ _ re im
    let key : ℕ⊕ℕ := .inl i.val
    let letter := fun (k:ℕ⊕ℕ) (u:Model)=>register k (S.chart.symm u)
    let unit : wavelengths key=(B.spatial:ℝ)^2 := by simpa only [wavelengths,key,Sum.elim_inl,dif_pos i.isLt] using B.width
    let phase : EqOn (letter key) (GaussianPrimary.phase B.frequency B.center) B.native := by
      simpa only [letter,register,key,Sum.elim_inl,dif_pos i.isLt,Function.comp_def] using B.phase
    let jets := sampled_gaussian_native_velocity i key (table S.chart) letter wavelengths rfl S.chart S.maximal
      ((cells.positions law id («G».reweight intensity)).imagSmooth i) J B.spatial (small i) unit
      B.native B.normalized S.footprint B.openNative B.openNormalized B.marked B.target B.center B.frequency
      B.realShape B.imagShape (scalar i) B.profile B.maps phase placed.1 placed.2 B.realJets B.imagJets
    And.intro (weight i) (And.intro atoms jets)
  let nonnegative (i:Fin m) : 0≤fee i :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (raw i).profile.property) (by positivity)
  let individual (i:Fin m) : fee i≤upper i := by
    dsimp only [fee,scalar]
    rw [weight i,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact cap i
  let budget (i:Fin m) : fee i≤∑ j,upper j :=
    (individual i).trans (Finset.single_le_sum (fun j _=>(nonnegative j).trans (individual j)) (Finset.mem_univ i))
  And.intro budget (And.intro (Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>individual i)) (And.intro tagged receipts))

private theorem native_sampled_fixed_source (S:FixedGaussianSite n M) (J:ℕ) (price:ℝ≥0)
    (realJets:ForcingJet (J+1) (⟨1,one_pos⟩ : {b:ℝ // 0<b}) univ (GaussianPrimary.offset S.center S.width '' S.footprint)
      (fun y=>GaussianPrimary.envelope y • S.realProfile y) price)
    (imagJets:ForcingJet (J+1) (⟨1,one_pos⟩ : {b:ℝ // 0<b}) univ (GaussianPrimary.offset S.center S.width '' S.footprint)
      (fun y=>GaussianPrimary.envelope y • S.imagProfile y) price) :
    ∃ raw:SampledGaussianMaterial S.chart S.footprint S.realPosition S.imagPosition
        (S.materialPhase ∘ (S.chart.symm:Model→M)) ((S.width:ℝ)^2) J,
      raw.center=S.center ∧ raw.spatial=S.width ∧ raw.frequency=S.covector ∧ raw.profile=price ∧
        raw.realShape=S.realProfile ∧ raw.imagShape=S.imagProfile := by
  let phase := extendMaterialPhase S.localPhase
  let raw : SampledGaussianMaterial S.chart S.footprint S.realPosition S.imagPosition
      (S.materialPhase ∘ (S.chart.symm:Model→M)) ((S.width:ℝ)^2) J :=
    { center := S.center
      frequency := S.covector
      spatial := S.width
      width := rfl
      realShape := S.realProfile
      imagShape := S.imagProfile
      native := phase.buffer
      normalized := univ
      openNative := phase.openBuffer
      openNormalized := isOpen_univ
      marked := fun _ hx=>phase.bodyIn (Or.inl hx)
      target := phase.domainIn
      maps := fun _ _=>mem_univ _
      phase := phase.agrees
      realPosition := fun y hy=>(S.real_placement.2.2 y (phase.domainIn hy)).eq_of_nhds
      imagPosition := fun y hy=>(S.imag_placement.2.2 y (phase.domainIn hy)).eq_of_nhds
      profile := price
      realJets := realJets
      imagJets := imagJets }
  exact ⟨raw,rfl,rfl,rfl,rfl,rfl,rfl⟩

open CriticalEmbedding.Endpoint.GaussianPrimary in
private abbrev native_centered_ground_menu {Z:Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (body:Set Z)
    (T:GrowingPrimaryMenu (Fin 1) (ℝ×(Model×Z)) n) (offset:Model→Z)
    (smooth:ContDiff ℝ ∞ offset) (a:ℝ) (plateau:∀ u:Model,‖u‖<1 → T.cutoff u=1) :
    CenteredGaussianMenu body n :=
  let key := fun (θ:body) (p:ℝ×Model) => (p.1,(p.2,offset p.2+a • θ.val))
  let sk (θ:body) : ContDiff ℝ ∞ (key θ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk ((smooth.comp contDiff_snd).add contDiff_const))
  { size := 1
    coordinate := T.coordinate
    grade := T.grade
    multi := T.powers
    cutoff := T.cutoff
    regularCutoff := T.smoothCutoff
    compactCutoff := T.compactCutoff
    plateau := plateau
    data := fun θ p=>T.mark (key θ p)
    smooth := fun θ=>⟨T.smoothMark.width.comp (sk θ),T.smoothMark.weight.comp (sk θ),
      T.smoothMark.frequency.comp (sk θ),T.smoothMark.damping.comp (sk θ),T.smoothMark.chirp.comp (sk θ),
      fun i=>(T.smoothMark.realCoeff i).comp (sk θ),fun i=>(T.smoothMark.imagCoeff i).comp (sk θ)⟩ }

open CriticalEmbedding.Endpoint.GaussianPrimary in
private theorem native_fixed_ground_source {Θ:Type*} (A:CenteredGaussianMenu Θ n)
    (e:OpenPartialHomeomorph M Model) (maximal:e∈maximalAtlas IM ∞ M)
    (K U:Set Model) (compact:IsCompact K) (inside:U⊆e.target)
    {W:Set Model} (tube:GaussianSourceTube K W U) (support:tsupport A.cutoff⊆W)
    (x:Model) (hx:x∈K) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap) (θ:Θ) :
    let m := A.mark θ (d,x)
    let profile := m.chartAmplitude A.cutoff A.coordinate A.grade A.multi true
    ∃ S:FixedGaussianSite n M,S.chart=e ∧ S.center=x ∧ S.width=d ∧ S.covector=m.frequency ∧ S.observation=K ∧
      S.cutoff=(fun u=>A.cutoff (ρ • u)) ∧ S.realProfile=profile false ρ ∧ S.imagProfile=profile true ρ ∧
      S.footprint⊆U ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ S.realPosition ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ S.imagPosition ∧
      tsupport S.realPosition⊆e.symm '' U ∧ tsupport S.imagPosition⊆e.symm '' U ∧
      (∀ z∈e.target,
        S.realPosition ∘ (e.symm:Model→M) =ᶠ[𝓝 z] GaussianPrimary.realPosition m.frequency (profile false ρ) (profile true ρ) x d ∧
        S.imagPosition ∘ (e.symm:Model→M) =ᶠ[𝓝 z] GaussianPrimary.imagPosition m.frequency (profile false ρ) (profile true ρ) x d) ∧
      (∀ z∈S.footprint∪K,S.materialPhase ∘ (e.symm:Model→M) =ᶠ[𝓝 z] GaussianPrimary.phase m.frequency x) ∧
      ∀ (ob:OpenPartialHomeomorph M Model) (z:Model),z∈ob.target → ∀ k:ℕ,
        (ob.symm z∈S.physicalBody →
          iteratedFDeriv ℝ k (S.realPosition ∘ (ob.symm:Model→M)) z=
            iteratedFDeriv ℝ k (S.localReal ∘ ((e:M→Model) ∘ (ob.symm:Model→M))) z ∧
          iteratedFDeriv ℝ k (S.imagPosition ∘ (ob.symm:Model→M)) z=
            iteratedFDeriv ℝ k (S.localImag ∘ ((e:M→Model) ∘ (ob.symm:Model→M))) z) ∧
        (ob.symm z∉S.physicalBody →
          iteratedFDeriv ℝ k (S.realPosition ∘ (ob.symm:Model→M)) z=0 ∧
          iteratedFDeriv ℝ k (S.imagPosition ∘ (ob.symm:Model→M)) z=0) := by
  intro m profile
  have fit := tube.cutoff_body A.cutoff support x (tube.centers hx) d hr small
  let S:FixedGaussianSite n M :=
    { chart := e
      maximal := maximal
      center := x
      width := d
      covector := m.frequency
      cutoff := fun y=>A.cutoff (ρ • y)
      smoothCutoff := A.regularCutoff.comp (contDiff_id.const_smul ρ)
      compactCutoff := A.compactCutoff.comp_smul hr
      reAmplitude := A.amplitude θ (d,x) false
      imAmplitude := A.amplitude θ (d,x) true
      smoothReal := A.amplitude_regular θ (d,x) false
      smoothImag := A.amplitude_regular θ (d,x) true
      footprintIn := fit.trans inside
      observation := K
      compactObservation := compact
      observationIn := (tube.centers.trans tube.inside).trans inside }
  have qr : S.realProfile=profile false ρ := A.cut_amplitude θ (d,x) false ρ
  have qi : S.imagProfile=profile true ρ := A.cut_amplitude θ (d,x) true ρ
  refine ⟨S,rfl,rfl,rfl,rfl,rfl,rfl,qr,qi,fit,S.real_placement.1,S.imag_placement.1,
    S.real_placement.2.1.trans (image_mono fit),S.imag_placement.2.1.trans (image_mono fit),?_,
    fun _ hz=>S.material_phase_germ hz,fun ob z hz k=>S.transported_jets ob hz k⟩
  intro z hz
  have re := S.real_placement.2.2 z hz
  have im := S.imag_placement.2.2 z hz
  simpa only [FixedGaussianSite.localReal,FixedGaussianSite.localImag,qr,qi] using And.intro re im

open CriticalEmbedding.Endpoint.GaussianPrimary in
/-- Localize the real and imaginary ground fields on the image of the entire
selected angular body. All subsequent source widths use that same image. -/
private theorem native_compact_affine_ground_menu {Z:Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {basis:Module.Basis (Fin n) ℝ Model} {ξ:Model×Z→StrongDual ℝ Model} {o:Model×Z}
    («G»:NativeAngularField N basis (fderiv ℝ N.row) ξ o)
    (body:Set Z) (compact:IsCompact body) (law:Measure Z) [law.IsAddHaarMeasure]
    (O:Set Model) (offset:Model→Z) (a:ℝ) (smooth:ContDiffOn ℝ ∞ offset O)
    (maps:∀ x∈O,MapsTo (fun θ=>(x,offset x+a • θ)) body «G».guard)
    (K:Set Model) (ck:IsCompact K) (inK:K⊆O)
    (χ:Model→ℝ) (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) :
    let track := fun p:Model×Z => (p.1,offset p.1+a • p.2)
    let core := track '' (K ×ˢ body)
    ∃ B:PrimaryGaussianTransport.NativeMaterialBuffer core «G».guard,
    ∃ T:GrowingPrimaryMenu (Fin 1) (ℝ×(Model×Z)) n,
      T.parameters=Icc (0:ℝ) 1 ×ˢ core ∧ T.cutoff=χ ∧
      (∀ j,T.grade j=0 ∧ ∀ l,T.powers j l=0) ∧
      (∀ p∈B.body,∀ d:ℝ,T.mark (d,p)=
        ⟨d,1,ξ p,markHessianForm («G».hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM,
          markHessianForm («G».hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM,
          fun _=>«G».realGround 0 p,fun _=>«G».realGround 1 p⟩) ∧
      (∀ x∈K,∀ θ∈body,∀ d∈Icc (0:ℝ) 1,(d,track (x,θ))∈T.parameters) ∧
      ∀ x∈K,∀ d:ℝ,
        (∫ θ:body,let m := T.mark (d,track (x,θ.val))
          (nativeGaussianMass m.damping*(1/2:ℝ)*(‖m.realCoeff 0‖^2+‖m.imagCoeff 0‖^2)) •
            mixedStressCovector N.stress m.frequency m.frequency ∂compactMaterialHaar body law)=
          ∫ θ:body,«G».unitColumn (track (x,θ.val)) ∂compactMaterialHaar body law := by
  classical
  intro track core
  have continuous : ContinuousOn track (K ×ˢ body) := continuousOn_fst.prodMk
    ((smooth.continuousOn.comp continuousOn_fst (fun _ h=>inK h.1)).add (continuousOn_const.smul continuousOn_snd))
  have kc : IsCompact core := (ck.prod compact).image_of_continuousOn continuous
  have guard : core⊆«G».guard := by
    rintro _ ⟨p,hp,rfl⟩
    exact maps p.1 (inK hp.1) hp.2
  obtain ⟨B⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer core «G».guard kc «G».isOpen_guard guard
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  let damp := fun p=>markHessianForm («G».hessian p) coord Complex.imCLM
  let chirp := fun p=>markHessianForm («G».hessian p) coord Complex.reCLM
  let raw := fun t:ℝ×(Model×Z) =>
    (⟨t.1,B.extend (fun _=>1) t.2,B.extend ξ t.2,B.extend damp t.2,B.extend chirp t.2,
      fun _=>B.extend («G».realGround 0) t.2,fun _=>B.extend («G».realGround 1) t.2⟩ :
      PolynomialMark (Fin 1) n (criticalDim n))
  have extension {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f:Model×Z→V)
      (sf:ContDiffOn ℝ ∞ f «G».guard) : ContDiff ℝ ∞ (fun t:ℝ×(Model×Z)=>B.extend f t.2) :=
    (B.extend_smooth «G».isOpen_guard f sf).comp contDiff_snd
  have sm : PolynomialMarkSmooth raw := ⟨contDiff_fst,extension _ contDiffOn_const,extension _ «G».face,
    extension _ («G».hessianForm_smooth coord Complex.imCLM),extension _ («G».hessianForm_smooth coord Complex.reCLM),
    fun _=>extension _ («G».realGround_smooth 0),fun _=>extension _ («G».realGround_smooth 1)⟩
  have same (p:Model×Z) (hp:p∈B.body) (d:ℝ) : raw (d,p)=
      ⟨d,1,ξ p,damp p,chirp p,fun _=>«G».realGround 0 p,fun _=>«G».realGround 1 p⟩ := by
    simp only [raw,PrimaryGaussianTransport.NativeMaterialBuffer.extend,B.plateau hp,one_smul]
  let params := Icc (0:ℝ) 1 ×ˢ core
  have cParams : IsCompact params := isCompact_Icc.prod kc
  obtain ⟨λ₀,pos,floor⟩ := exists_spatialGaussian_floor raw sm params cParams (by
    intro t ht v hv
    change 0<(raw (t.1,t.2)).damping v v
    rw [same t.2 (B.includes ht.2) t.1]
    exact «G».damping_definite coord (guard ht.2) v hv)
  let T : GrowingPrimaryMenu (Fin 1) (ℝ×(Model×Z)) n :=
    ⟨raw,sm,χ,cc,sc,fun i=>(ContinuousLinearMap.proj i).comp coord.toContinuousLinearMap,
      fun _=>0,fun _ _=>0,params,cParams,λ₀,pos,floor⟩
  have member (x:Model) (hx:x∈K) (θ:Z) (hθ:θ∈body) : track (x,θ)∈core :=
    ⟨(x,θ),⟨hx,hθ⟩,rfl⟩
  refine ⟨B,T,rfl,rfl,fun _=>⟨rfl,fun _=>rfl⟩,same,fun x hx θ hθ d hd=>⟨hd,member x hx θ hθ⟩,?_⟩
  intro x hx d
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change (nativeGaussianMass (raw (d,track (x,θ.val))).damping*(1/2:ℝ)*
      (‖(raw (d,track (x,θ.val))).realCoeff 0‖^2+‖(raw (d,track (x,θ.val))).imagCoeff 0‖^2)) •
        mixedStressCovector N.stress (raw (d,track (x,θ.val))).frequency (raw (d,track (x,θ.val))).frequency=_
  rw [same _ (B.includes (member x hx θ.val θ.property)) d] <;> rfl

/-- A fixed positive baseline for every original label on one open neighborhood.
The same neighborhood works for larger baselines and keeps the original reading. -/
private theorem native_positive_spatial_intensity_near {T : Type*} [Fintype T]
    {U : Set Model} (opened : IsOpen U) {y : Model} (here : y ∈ U)
    {weight offset : T → Model → ℝ}
    (smooth : ∀ t : T, ∀ C : ℝ, ContDiffOn ℝ ∞ (fun x => C * weight t x + offset t x) U)
    (weightPos : ∀ (t : T) (x : Model), 0 < weight t x)
    {Reading : ∀ x : Model, x ∈ U → ℝ → Prop}
    (reading : ∀ x (hx : x ∈ U) C, Reading x hx C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ W : Set Model, IsOpen W ∧ y ∈ W ∧ ∃ sub : W ⊆ U,
      ∀ C : ℝ, C₀ ≤ C →
        (∀ x ∈ W, ∀ t : T, 1 < C * weight t x + offset t x) ∧
        (∀ x (hx : x ∈ W), Reading x (sub hx) C) ∧
        ∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ P : ℝ, 0 ≤ P ∧
          ∀ (t : T) (k : ℕ), k ≤ J → ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (fun z => C * weight t z + offset t z) x‖ ≤ P := by
  classical
  let threshold := fun t : T => (2 + |offset t y|) / weight t y
  have nonneg (t : T) : 0 ≤ threshold t :=
    div_nonneg (by positivity) (weightPos t y).le
  let C₀ : ℝ := 1 + ∑ t : T, threshold t
  have sumNonneg : 0 ≤ ∑ t : T, threshold t := Finset.sum_nonneg (fun t _ => nonneg t)
  have pos : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one sumNonneg
  have atCenter (t : T) : 1 < C₀ * weight t y + offset t y := by
    have below : threshold t ≤ C₀ :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=threshold) (fun i _ => nonneg i)
        (Finset.mem_univ t)).trans (by dsimp only [C₀]; linarith)
    have bound : 2 + |offset t y| ≤ C₀ * weight t y := (div_le_iff₀ (weightPos t y)).mp below
    linarith [neg_abs_le (offset t y)]
  let room := fun t : T => U ∩ (fun x => C₀ * weight t x + offset t x) ⁻¹' Ioi (1 : ℝ)
  have openRoom (t : T) : IsOpen (room t) :=
    (smooth t C₀).continuousOn.isOpen_inter_preimage opened isOpen_Ioi
  let W := U ∩ ⋂ t : T, room t
  have atW : y ∈ W := ⟨here, mem_iInter.mpr (fun t => ⟨here,atCenter t⟩)⟩
  have sub : W ⊆ U := inter_subset_left
  refine ⟨C₀,pos,W,opened.inter (isOpen_iInter_of_finite openRoom),atW,sub,?_⟩
  intro C hC
  refine ⟨?_,fun x hx => reading x (sub hx) C,?_⟩
  · intro x hx t
    have hit : x ∈ room t := mem_iInter.mp hx.2 t
    have first : 1 < C₀ * weight t x + offset t x := hit.2
    exact first.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hC (weightPos t x).le) _)
  · intro K compact inside J
    simpa only [Nat.add_zero] using CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
      (fun _ : T => K) (fun _ => compact) (fun (t : T) (z : Model) => C * weight t z + offset t z)
      (fun t x hx => (smooth t C).contDiffAt (opened.mem_nhds (sub (inside hx)))) 0 J


private abbrev native_angular_menu_on_room {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O:Set Model) (op:IsOpen O) (onD:O⊆N.domain)
    (y:Model) (hy:y∈O) {dim:ℕ} (frame:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (d : T→ℕ) (body : ∀ t,Set (NativeMarkSource 96 (d t)))
    (law : ∀ t,Measure (NativeMarkSource 96 (d t))) [∀ t,(law t).IsAddHaarMeasure]
    (compact : ∀ t,IsCompact (body t)) (positive : ∀ t,0<law t (body t))
    {ξ : ∀ t,Model×NativeMarkSource 96 (d t)→StrongDual ℝ Model}
    {anchor : ∀ t,Model×NativeMarkSource 96 (d t)}
    («G» : ∀ t,NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t,Model→NativeMarkSource 96 (d t)) (a:ℝ)
    (reg : ∀ t,ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x∈O → MapsTo (fun θ=>(x,offset t x+a • θ)) (body t) («G» t).guard)
    (mask:Model→ℝ) (maskReg:ContDiffOn ℝ ∞ mask O)
    (signed : ∀ v : (N.row y).ker,(v:Fibre)≠0 → ∃ t,∀ θ∈body t,
      let p := (y,offset t y+a • θ)
      0<mixedStressCovector N.stress (ξ t p) (ξ t p) v) :=
  let seed := native_angular_columns_positive_span N (onD hy) frame d body law compact positive «G»
    (fun t=>offset t y) a (fun t=>maps t y hy) signed
  let H := fun (x:Model) (t:T) =>
    ∫ θ:body t,(«G» t).unitColumn (x,offset t x+a • θ.val) ∂compactMaterialHaar (body t) (law t)
  let source := fun t:T => native_fixed_body_spatial_column N («G» t) (body t) (compact t) (law t)
    O op onD (offset t) a (reg t) (maps t)
  let book := PrimaryGaussianTransport.exists_native_kernel_graph N y (onD hy)
  let c := book.choose
  let model := (c.fiberEquiv y c.center_mem).trans frame
  let moving := fun x (hx:x∈c.domain) => (c.fiberEquiv x hx).symm.trans model
  let vector := fun (x:Model) (t:T) => nativeMeanGraphRead N c model x (H x t)
  let U := O∩c.domain
  let localMenu := fun x (hx:x∈U) (t:T) => («G» t).fiberMenu (μ:=law t) (body t) (compact t)
    x (onD hx.1) (offset t x) a (maps t x hx.1) (fun _=>(1:ℝ≥0)) continuous_const
    (fun _=>(1:ℝ)) continuous_const (EuclideanSpace.equiv (Fin n) ℝ) (moving x hx.2) 1
  let slot := fun x (hx:x∈U) (t:T) => (⟨0,one_pos⟩ : Fin (localMenu x hx t).count)
  let spatial : ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆U ∧ ∃ r>0,
      (∀ t,ContDiffOn ℝ ∞ (fun x=>H x t) W ∧ ContDiffOn ℝ ∞ (fun x=>vector x t) W) ∧
      (∀ x∈W,∀ v:CriticalEmbedding.E dim,‖v‖=1 → ∃ t,r≤ inner ℝ (vector x t) v) ∧
      (∀ x∈W,closedBall (0 : CriticalEmbedding.E dim) r⊆convexHull ℝ (range (vector x))) ∧
      (∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun p=>H p t) x‖≤C*(compactMaterialHaar (body t) (law t)).real univ) ∧
      ∀ x∈W,∃ hx:x∈U,
        (∀ t,H x t=(localMenu x hx t).column (slot x hx t)) ∧
        (∀ t,vector x t=moving x hx.2 (N.projectMean x (onD hx.1) (H x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1) (moving x hx.2) (localMenu x hx) (slot x hx) := by
    have smoothV := nativeMeanGraphColumns_smooth N c model O id contDiffOn_id onD H (fun t=>(source t).1)
    have cy := c.center_mem
    have center (t:T) : vector y t=frame (N.projectMean y (onD hy) (H y t)) := by
      rw [show vector y t=nativeMeanGraphRead N c model y (H y t) from rfl,
        nativeMeanGraphRead_same N c model y (onD hy) cy]
      exact congrArg frame ((c.fiberEquiv y cy).apply_symm_apply _)
    obtain ⟨ε,r₀,hε,hr₀,stable⟩ := seed.2.2.1
    have unitMargin := (stable (vector y) (fun t=>by
      rw [center t,(source t).2.1 y hy frame,sub_self,norm_zero]
      exact hε.le)).1
    have atCenter (v:CriticalEmbedding.E dim) (nv:v≠0) : ∃ t,0< inner ℝ (vector y t) v := by
      have normPos := norm_pos_iff.mpr nv
      let u := ‖v‖⁻¹ • v
      have unit : ‖u‖=1 := by
        simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr normPos),normPos.ne']
      obtain ⟨t,hit⟩ := unitMargin u unit
      refine ⟨t,?_⟩
      have pos : 0<‖v‖⁻¹*inner ℝ v (vector y t) := by
        simpa only [u,real_inner_smul_left] using hr₀.trans_le hit
      rw [real_inner_comm]
      by_contra! no
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) no)) pos
    obtain ⟨W,wOpen,here,sub,r,rpos,margin,hull,sign⟩ := exists_nativeMean_signed_window
      U (op.inter c.isOpen_domain) vector (fun t=>(smoothV t).mono inter_subset_left)
      y ⟨hy,cy⟩ atCenter
    have price (K:Set Model) (compactK:IsCompact K) (inK:K⊆W) (J:ℕ) :
        ∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
          ‖iteratedFDeriv ℝ k (fun p=>H p t) x‖≤C*(compactMaterialHaar (body t) (law t)).real univ := by
      choose C nonneg bound using fun t:T=>(source t).2.2 K compactK (inK.trans (sub.trans inter_subset_left)) J
      refine ⟨∑ t,C t,Finset.sum_nonneg (fun t _=>nonneg t),?_⟩
      intro t k hk x hx
      exact (bound t k hk x hx).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ t)) measureReal_nonneg)
    refine ⟨W,wOpen,here,sub,r,rpos,fun t=>⟨(source t).1.mono (sub.trans inter_subset_left),
      (smoothV t).mono (sub.trans inter_subset_left)⟩,margin,hull,price,?_⟩
    intro x hx
    have innerU := sub hx
    have same (t:T) := (source t).2.1 x innerU.1 (moving x innerU.2)
    have read (t:T) := nativeMeanGraphRead_same N c model x (onD innerU.1) innerU.2 (H x t)
    refine ⟨innerU,same,read,native_tagged_menu_of_signed_columns N (onD innerU.1)
      (moving x innerU.2) (localMenu x innerU) (slot x innerU) ?_⟩
    intro v nv
    obtain ⟨t,hit⟩ := sign x hx v nv
    refine ⟨t,?_⟩
    rw [real_inner_comm,←same t,←read t]
    exact hit
  let patch := spatial.choose
  let subPatch := spatial.choose_spec.2.2.1
  let radius := spatial.choose_spec.2.2.2
  let covered := radius.choose_spec.2
  let menus := covered.2.2.2.2
  let read := nativeMeanGraphRead N c model
  let weight := nativeMeanOffset vector (fun _=>1)
  let response := nativeMeanResponse vector mask read
  let intensity := fun (C:ℝ) (x:Model) (t:T) => C*weight t x+response t x (N.forcing x)
  let forcing :
      (∀ t,ContDiffOn ℝ ∞ (weight t) patch ∧ ContDiffOn ℝ ∞ (response t) patch ∧
        ∀ C,ContDiffOn ℝ ∞ (fun x=>intensity C x t) patch) ∧
      ∀ x (hx:x∈patch) (C:ℝ),
        let ticket := menus x hx
        let tagged := ticket.choose_spec.2.2
        let Q := tagged.choose
        let index := tagged.choose_spec.2.2.2.choose
        (∀ j,Q.intensity C (mask x) (N.forcing x) j=intensity C x (index j)) ∧
        ∀ v∈(N.row x).ker,(∑ t,intensity C x t • H x t) v=(mask x)^2*N.forcing x v := by
    have subO : patch⊆O := subPatch.trans inter_subset_left
    have sign (x:Model) (hx:x∈patch) (u:CriticalEmbedding.E dim) (nu:u≠0) : ∃ t,0< inner ℝ (vector x t) u := by
      have hn := norm_pos_iff.mpr nu
      let v := ‖u‖⁻¹ • u
      have unit : ‖v‖=1 := by simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']
      obtain ⟨t,hit⟩ := covered.2.1 x hx v unit
      refine ⟨t,?_⟩
      have pos : 0<‖u‖⁻¹*inner ℝ (vector x t) u := by
        simpa only [v,real_inner_smul_right] using radius.choose_spec.1.trans_le hit
      by_contra! no
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg u)) no)) pos
    refine ⟨?_,?_⟩
    · intro t
      have sw := nativeMeanOffset_smoothOn patch spatial.choose_spec.1 vector (fun _=>1)
        (fun j=>(covered.1 j).2) contDiffOn_const sign t
      have sr := nativeMeanResponse_smoothOn patch spatial.choose_spec.1 vector mask read
        (fun j=>(covered.1 j).2) (maskReg.mono subO)
        ((nativeMeanGraphRead_smooth N c model).mono (subO.trans onD)) sign t
      exact ⟨sw,sr,fun C=>(contDiffOn_const.mul sw).add
        (sr.clm_apply (N.forcingSmooth.mono (subO.trans onD)))⟩
    · intro x hx C ticket tagged Q index
      let hit := ticket.choose
      let original := fun t:T => moving x hit.2 (N.projectMean x (onD hit.1)
        ((localMenu x hit t).column (slot x hit t)))
      have values : original=vector x := by
        funext t
        change moving x hit.2 (N.projectMean x (onD hit.1) _) = _
        rw [←ticket.choose_spec.1 t]
        exact (ticket.choose_spec.2.1 t).symm
      have target := (nativeMeanGraphRead_same N c model x (onD hit.1) hit.2 (N.forcing x)).symm
      let applied := NativeTaggedMeanMenu.intensity_and_reading N tagged C (mask x) (N.forcing x)
      have eq (j:Fin Q.count) : Q.intensity C (mask x) (N.forcing x) j=intensity C x (index j) := by
        have value := applied.1 j
        change _=C*Real.exp (inner ℝ (original (index j)) (matrixExponentialMomentInverse original 0))+
          (mask x)^2*inner ℝ (original (index j)) ((matrixExponentialHessian original 0).inverse
            (moving x hit.2 (N.projectMean x (onD hit.1) (N.forcing x)))) at value
        rw [values,target] at value
        simpa only [intensity,weight,response,nativeMeanOffset,nativeMeanResponse_apply,one_pow,one_mul] using value
      refine ⟨eq,?_⟩
      have sumRead : Q.fullMean (Q.intensity C (mask x) (N.forcing x))=∑ t,intensity C x t • H x t := by
        change (∑ j,Q.intensity C (mask x) (N.forcing x) j • Q.column j)=_
        calc
          _ = ∑ j,intensity C x (index j) • H x (index j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [eq j,tagged.choose_spec.2.2.2.choose_spec.2.2.2.1 j,←ticket.choose_spec.1 (index j)]
          _ = _ := index.sum_comp (fun t=>intensity C x t • H x t)
      intro v hv
      rw [←sumRead]
      exact applied.2 v hv
  let positiveAt := native_positive_spatial_intensity_near spatial.choose_spec.1 spatial.choose_spec.2.1
    (fun t C => (forcing.1 t).2.2 C) (fun t z => by
      change 0 < (1:ℝ)^2*Real.exp _
      simp only [one_pow,one_mul,Real.exp_pos]) forcing.2
  let rows : NativeSiteForcing N T y mask :=
    { window := patch
      opened := spatial.choose_spec.1
      center := spatial.choose_spec.2.1
      column := H
      intensity := intensity
      column_smooth := fun t=>(covered.1 t).1
      intensity_smooth := fun C t=>(forcing.1 t).2.2 C
      reading := fun x hx C=>(forcing.2 x hx C).2
      positive := by
        obtain ⟨C₀,pc,W,wOpen,here,sub,paid⟩ := positiveAt
        exact ⟨C₀,pc,W,wOpen,here,sub,fun C hc=>⟨(paid C hc).1,(paid C hc).2.2⟩⟩ }
  let original : ∃ R:NativeSiteForcing N T y mask,R.window=patch ∧ R.column=H ∧ R.intensity=intensity :=
    ⟨rows,rfl,rfl,rfl⟩
  And.intro seed (And.intro spatial (And.intro forcing original))

/-- The smooth position in the original normal frame realizes the part of the
forcing left by the funded angular columns. All derivatives are taken on the
same open window as those columns. -/
private theorem native_spatial_remainder_normal_position
    (W : Set Model) (opened : IsOpen W) (inside : W ⊆ N.domain)
    (H : Model → StrongDual ℝ Fibre) (smoothH : ContDiffOn ℝ ∞ H W)
    (recovered : ∀ x ∈ W, ∀ q : Fibre,
      metricRowCoefficient (N.metric x) (N.row x) (N.forcing x - H x) (N.row x q) +
        H x q = N.forcing x q) :
    let rem := fun x => N.forcing x - H x
    let coeff := fun x => (-1/2 : ℝ) • metricRowCoefficient (N.metric x) (N.row x) (rem x)
    let position := fun x => N.frame x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm (coeff x))
    let Fc := Fbar ∘ (ep.symm : Model → M)
    ContDiffOn ℝ ∞ coeff W ∧ ContDiffOn ℝ ∞ position W ∧
    (∀ x ∈ W, position x ∈ (LinearMap.range (fderiv ℝ Fc x).toLinearMap)ᗮ) ∧
    (∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ P ≥ (0 : ℝ),
      ∀ j ≤ J, ∀ x ∈ K, ‖iteratedFDeriv ℝ j position x‖ ≤ P ∧
        ‖iteratedFDeriv ℝ j (fderiv ℝ position) x‖ ≤ P) ∧
    ∀ x ∈ W, ContDiffAt ℝ 2 Fc x → ∀ u v : Model,
      let q := N.stress.symm (symmetricSquareProduct Model u v)
      scale⁻¹ * (inner ℝ (fderiv ℝ Fc x u) (fderiv ℝ position x v) +
        inner ℝ (fderiv ℝ position x u) (fderiv ℝ Fc x v)) + H x q = N.forcing x q := by
  intro rem coeff position Fc
  have smoothRem : ContDiffOn ℝ ∞ rem W := (N.forcingSmooth.mono inside).sub smoothH
  have right : ContDiffOn ℝ ∞ (fun x => metricRowRightInverse (N.metric x) (N.row x)) N.domain :=
    (contMDiffOn_metricRowRightInverse N.metric N.row N.metricSmooth.contMDiffOn N.rowSmooth.contMDiffOn
      N.positive N.onto).contDiffOn
  have sc : ContDiffOn ℝ ∞ coeff W := (smoothRem.clm_comp (right.mono inside)).const_smul (-1/2 : ℝ)
  let sharp := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have sp : ContDiffOn ℝ ∞ position W :=
    (N.frameSmooth.mono inside).clm_apply (sharp.contDiff.comp_contDiffOn sc)
  have normal (x : Model) (hx : x ∈ W) :
      position x ∈ (LinearMap.range (fderiv ℝ Fc x).toLinearMap)ᗮ := N.normal x (inside hx) _
  refine ⟨sc,sp,normal,?_,?_⟩
  · intro K compact sub J
    obtain ⟨P,hP,paid⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
      (fun _ : Unit => K) (fun _ => compact) (fun _ => position)
      (fun _ x hx => sp.contDiffAt (opened.mem_nhds (sub hx))) 0 (J+1)
    refine ⟨P,hP,?_⟩
    intro j hj x hx
    constructor
    · simpa only [Nat.add_zero] using paid () j (by omega) x hx
    · rw [norm_iteratedFDeriv_fderiv]
      simpa only [Nat.add_zero] using paid () (j+1) (by omega) x hx
  · intro x hx regular u v q
    let B2 := fderiv ℝ (fderiv ℝ Fc) x u v
    let II := (LinearMap.range (fderiv ℝ Fc x).toLinearMap)ᗮ.starProjection B2
    have nearNormal : ∀ᶠ z in 𝓝 x, position z ∈ (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ := by
      filter_upwards [opened.mem_nhds hx] with z hz
      exact normal z hz
    have mixed := CriticalEmbedding.Installation.NormalStrain.mixed_terms_hessian Fc position x u v
      regular ((sp.contDiffAt (opened.mem_nhds hx)).differentiableAt (by simp)) nearNormal
    have swap : inner ℝ B2 (position x) = inner ℝ II (position x) := by
      have eq := Submodule.starProjection_inner_eq_zero B2 (position x) (normal x hx)
      rwa [inner_sub_left,sub_eq_zero] at eq
    have pair : inner ℝ II (position x) = coeff x ((N.frame x).adjoint II) := by
      calc
        _ = inner ℝ ((N.frame x).adjoint II) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm (coeff x)) :=
          ((N.frame x).adjoint_inner_left _ II).symm
        _ = _ := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    have shape : N.row x q = scale⁻¹ • (N.frame x).adjoint II := N.shape x (inside hx) u v
    have scaled : scale⁻¹ * inner ℝ II (position x) = coeff x (N.row x q) := by
      rw [shape,map_smul,smul_eq_mul,pair]
    calc
      _ = (-2 : ℝ) * (scale⁻¹ * inner ℝ II (position x)) + H x q := by
        rw [mixed, show inner ℝ (fderiv ℝ (fderiv ℝ Fc) x u v) (position x) = _ from swap]
        ring
      _ = (-2 : ℝ) * coeff x (N.row x q) + H x q := by rw [scaled]
      _ = metricRowCoefficient (N.metric x) (N.row x) (rem x) (N.row x q) + H x q := by
        simp only [coeff,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      _ = _ := recovered x hx q

end PhysicalAngularEnergy

private abbrev native_prepaid_template_columns
    {Idx X : Type*} {S : Type} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v))
    (sameStress : upd.stress=jg)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d)) :=
  let templates := native_paired_templates_of_same_book Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.choose
  let labelAt := templates.choose_spec.choose
  let coverAt := templates.choose_spec.choose_spec.2
  let sites := coverAt.choose
  let tags := coverAt.choose_spec.choose
  let region := coverAt.choose_spec.choose_spec.choose
  let part := coverAt.choose_spec.choose_spec.choose_spec.choose
  let info := coverAt.choose_spec.choose_spec.choose_spec.choose_spec
  let centers := bought.choose_spec.choose
  let cells := bought.choose_spec.choose_spec.choose_spec.choose
  let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
  let facts := prices.choose_spec.2.choose_spec.2
  let tubes := facts.2.2.1
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought
  let pad := ray.choose
  let ζ := min prices.choose prices.choose_spec.2.choose/2
  let Par := X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))
  let graph := {q:Par×S | ∃ h:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,h⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
    ‖q.1.2.1-C i₀ q.1.1‖≤ζ ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤ζ}
  let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
  let earlyRaw := fun (site:↥sites) (tag:↥(tags site)) =>
    let index := addr false
    let lab := labelAt tag.val.val false
    let c := cells index lab
    let center := centers index lab.val
    let proto := (z tag.val.val false).val.2
    let b := L i₀ 1 lab.val.val c.d
    let μ₀ := μ i₀ 1 lab.val.val c.d
    letI : μ₀.IsAddHaarMeasure := haar _ _ _ _
    let input := fun w:Par=>((w.1,proto),w.2)
    let padSite := pad∩tsupport (part site)
    let compactSite : IsCompact padSite := ray.choose_spec.1.inter_right (isClosed_tsupport _)
    let buffer := exists_compact_between compactSite ((info.2.2 site).1) (fun _ hp=>info.1 site hp.2)
    let H := input '' buffer.choose
    let continuous : Continuous input := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    let cH : IsCompact H := buffer.choose_spec.1.image continuous
    let actual (v) (hv:v∈H) := show c.works jg gm coords center μ₀ b v from by
      obtain ⟨w,hw,rfl⟩ := hv
      exact ((info.2.2 site).2.2.2.2 tag false w (buffer.choose_spec.2.2 hw)).1
    let maps (v) (hv:v∈H) (a:ℝ) (ha:a∈Icc (0:ℝ) c.scale) (θ) (hθ:θ∈b) :
        (v,c.sectionPoint v+a • θ)∈c.guard := by
      rcases ha.1.eq_or_lt with eq | pos
      · subst a
        simpa only [zero_smul,add_zero] using (actual v hv).1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sampling⟩ := actual v hv
        exact (sampling a pos ha.2).1 hθ
    let face := fun p=>center.chart (1,c.angle p)
    let material := fun p=>((face p,(c.right p 0,c.right p 1)),((c.left p 0,c.left p 1),c.hessian p))
    let smooth := (facts.2.1 index lab).2.1
    let reg : ContDiffOn ℝ ∞ material c.guard :=
      (((center.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk smooth.2.2.2)).prodMk
        ((smooth.1 0).prodMk (smooth.1 1))).prodMk (((smooth.2.1 0).prodMk (smooth.2.1 1)).prodMk smooth.2.2.1))
    let priced := native_radial_column_quadrature material c.guard (facts.2.1 index lab).1 reg H cH b
      (compactBody _ _ _ _) μ₀ c.sectionPoint (fun v hv=>(actual v hv).2.1.continuousAt.continuousWithinAt) c.scale maps
    let raw := fun (w:Par) (hw:w∈buffer.choose) => priced.choose_spec.2 (input w) ⟨w,hw,rfl⟩
    And.intro buffer (And.intro priced.choose_spec.1 raw)
  fun (y:Model) (hy:y∈V) (base:par y∈Prod.fst '' graph)
      (a:ℝ) (ha:0<a) (har:a≤tubes.choose_spec.choose (addr false))
      {dim:ℕ} (frame:(upd.row y).ker≃L[ℝ]CriticalEmbedding.E dim) =>
  let selected := part.exists_pos_of_mem base
  let primary := selected.choose
  let positive := V∩par ⁻¹' {p:Par | 0<part primary p}
  let posOpen : IsOpen positive := rawOn.continuousOn.isOpen_inter_preimage openV
    (isOpen_lt continuous_const (part primary).contMDiff.continuous)
  let posCenter : y∈positive := ⟨hy,selected.choose_spec⟩
  let den := fun x:Model => ∑ s:↥sites,(part s (par x))^2
  let amps := fun (s:↥sites) (x:Model) => part s (par x)/Real.sqrt (den x)
  let denominator (x:Model) (hx:x∈positive) : 0<den x := (sq_pos_of_pos hx.2).trans_le
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun s:↥sites=>(part s (par x))^2)
      (fun s _=>sq_nonneg _) (Finset.mem_univ primary))
  let partition (x:Model) (hx:x∈positive) : (∑ s:↥sites,(amps s x)^2)=1 := by
    have hd := denominator x hx
    calc
      _ = (∑ s:↥sites,(part s (par x))^2)/den x := by
        simp only [amps,div_pow,Real.sq_sqrt hd.le,Finset.sum_div]
      _ = 1 := div_self hd.ne'
  let perSite := fun (site:↥sites) (atSite:par y∈tsupport (part site)) =>
    let obs := par ⁻¹' pad ∩ V
    let hyObs : y∈obs := ⟨interior_subset (ray.choose_spec.2.1 base),hy⟩
    let family := native_physical_signed_parameter_window Tile jg gm gmPos coords K C D₁ E₀ μ L
      i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
      obs inter_subset_right (fun _ h=>h.1) y hyObs site atSite
    let T := ↥(tags site)
    letI : Nonempty T := by
      obtain ⟨t,ht⟩ := (info.2.2 site).2.2.1
      exact ⟨⟨t,ht⟩⟩
    let index := addr false
    let lab := fun t:T => labelAt t.val.val false
    let cell := fun t:T => cells index (lab t)
    let center := fun t:T => centers index (lab t).val
    let deg := fun t:T => (cell t).d
    let Z := fun t:T => NativeMarkSource 96 (deg t)
    let prototype := fun t:T => (z t.val.val false).val.2
    let rawAt := fun (t:T) (p:Model) => ((liftY p,prototype t),(test p,fderiv ℝ test p))
    let inc := fun (t:T) (p:Model×Z t) => (rawAt t p.1,p.2)
    let O := V∩par ⁻¹' region site
    let guard := fun t:T => (Prod.fst ⁻¹' O)∩(inc t ⁻¹' (cell t).guard)
    let offset := fun t:T => (cell t).sectionPoint (rawAt t y)
    let ξ := fun (t:T) (p:Model×Z t) => (center t).chart (1,(cell t).angle (inc t p))
    let law := fun t:T => μ i₀ 1 (lab t).val.val (deg t)
    let body := fun t:T => L i₀ 1 (lab t).val.val (deg t)
    let «G» (t:T) : NativeAngularField upd coords (fderiv ℝ upd.row) (ξ t) (y,offset t) := by
      let source := family.1 t false
      have rawReg : ContDiffOn ℝ ∞ (rawAt t) V :=
        (rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd
      have track : ContDiffOn ℝ ∞ (inc t) (guard t) :=
        (rawReg.comp contDiffOn_fst (fun _ hp => hp.1.1)).prodMk contDiffOn_snd
      have inside : MapsTo (inc t) (guard t) (cell t).guard := fun _ hp=>hp.2
      have smooth := (facts.2.1 index (lab t)).2.1
      exact
        { guard := guard t
          isOpen_guard := source.2.2.2.1
          anchor := source.2.2.2.2.1
          inDomain := fun _ hp=>onD hp.1.1
          right := fun p=>(cell t).right (inc t p)
          left := fun p=>(cell t).left (inc t p)
          hessian := fun p=>(cell t).hessian (inc t p)
          face := (center t).chart.contDiff.comp_contDiffOn
            (contDiffOn_const.prodMk (smooth.2.2.2.comp track inside))
          smoothRight := fun j=>(smooth.1 j).comp track inside
          smoothLeft := fun j=>(smooth.2.1 j).comp track inside
          smoothHessian := smooth.2.2.1.comp track inside
          physical := fun p hp=>by rw [sameStress]; exact (source.2.2.2.2.2.1 p hp).2 }
    let signed (v:(upd.row y).ker) (nv:(v:S)≠0) := show ∃ t:T,∀ θ∈body t,
        let p := (y,offset t+a • θ)
        0<mixedStressCovector upd.stress (ξ t p) (ξ t p) v from by
      obtain ⟨t,hit⟩ := family.2 v.val nv v.property
      refine ⟨t,?_⟩
      intro θ hθ
      let p := (y,offset t+a • θ)
      have good := hit false a ha.le har θ hθ
      change 0<(1:ℝ)*mixedStressCovector jg (ξ t p) (ξ t p) v at good
      rw [sameStress]
      simpa only [one_mul] using good
    letI : ∀ t:T,(law t).IsAddHaarMeasure := fun _ => haar _ _ _ _
    let active := O∩par ⁻¹' {p:Par | 0<part primary p}
    let openO : IsOpen O := rawOn.continuousOn.isOpen_inter_preimage openV (info.2.2 site).1
    let openActive : IsOpen active := (rawOn.continuousOn.mono (show O⊆V from inter_subset_left)).isOpen_inter_preimage
      openO (isOpen_lt continuous_const (part primary).contMDiff.continuous)
    let atActive : y∈active := ⟨⟨hy,info.1 site atSite⟩,selected.choose_spec⟩
    let normalized := fun x (hx:x∈active) => partition x ⟨hx.1.1,hx.2⟩
    let maskReg : ContDiffOn ℝ ∞ (amps site) active := by
      have inV : active⊆V := fun _ h=>h.1.1
      have each (s:↥sites) : ContDiffOn ℝ ∞ (fun z=>part s (par z)) active :=
        (part s).contMDiff.contDiff.comp_contDiffOn (rawOn.mono inV)
      have regDen : ContDiffOn ℝ ∞ den active := by
        apply ContDiffOn.sum (s := Finset.univ)
        intro s _
        exact (each s).pow 2
      intro x hx
      have hd := denominator x ⟨hx.1.1,hx.2⟩
      exact (((each site).contDiffAt (openActive.mem_nhds hx)).div
        ((Real.contDiffAt_sqrt hd.ne').comp x (regDen.contDiffAt (openActive.mem_nhds hx)))
        (Real.sqrt_pos.mpr hd).ne').contDiffWithinAt
    let shift := fun (t:T) (x:Model) => (cell t).sectionPoint (rawAt t x)
    let smooth (t:T) : ContDiffOn ℝ ∞ (shift t) active := by
      obtain ⟨_,_,_,_,_,_,_,regular,_,_⟩ := family.1 t false
      exact regular.mono inter_subset_left
    let maps (t:T) (x:Model) (hx:x∈active) :
        MapsTo (fun θ => (x,shift t x+a • θ)) (body t) («G» t).guard := by
      obtain ⟨_,_,_,_,_,_,_,_,window,_⟩ := family.1 t false
      exact window x hx.1 a ha har
    let count : Fintype.card T ≤ ∑ q : ↥sites,(tags q).card := by
      simpa only [Fintype.card_coe] using Finset.single_le_sum
        (s:=Finset.univ) (f:=fun q:↥sites=>(tags q).card) (fun q _ => Nat.zero_le _) (Finset.mem_univ site)
    let reached := native_angular_menu_on_room upd active openActive (fun _ hx=>onD hx.1.1) y atActive
      frame deg body law (fun _ => compactBody _ _ _ _) (fun _ => mass _ _ _ _) «G» shift a smooth maps
      (amps site) maskReg signed
    let rows := reached.2.2.2.choose
    let inActive : rows.window⊆active := fun _ hx=>
      (reached.2.1.choose_spec.2.2.1 (reached.2.2.2.choose_spec.1 ▸ hx)).1
    let materials := fun (K:Set Model) (ck:IsCompact K) (inK:K⊆rows.window)
        (χ:Model→ℝ) (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (t:T) =>
      let made := native_compact_affine_ground_menu upd («G» t) (body t) (compactBody _ _ _ _) (law t)
        active (shift t) a (smooth t) (maps t) K ck (inK.trans inActive) χ sc cc
      let T₀ := made.choose_spec.choose
      let paid := made.choose_spec.choose_spec
      let track := fun (x:Model) (θ:Z t)=>(x,shift t x+a • θ)
      let read (x:Model) (hx:x∈K) (d:ℝ) :
          (∫ θ:body t,let m := T₀.mark (d,track x θ.val)
            (nativeGaussianMass m.damping*(1/2:ℝ)*(‖m.realCoeff 0‖^2+‖m.imagCoeff 0‖^2)) •
              mixedStressCovector upd.stress m.frequency m.frequency ∂compactMaterialHaar (body t) (law t))=
            rows.column x t := by
        rw [reached.2.2.2.choose_spec.2.1]
        exact paid.2.2.2.2.2 x hx d
      let lower (x:Model) (hx:x∈K) (θ:Z t) (ht:θ∈body t) (d:ℝ) (hd:d∈Icc (0:ℝ) 1) (v:Model) :
          T₀.dampingFloor*‖v‖^2≤
            markHessianForm ((«G» t).hessian (track x θ)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v := by
        have coercive := T₀.coercive (d,track x θ) (paid.2.2.2.2.1 x hx θ ht d hd) v
        have onBody := made.choose.includes (show track x θ ∈ _ from ⟨(x,θ),⟨hx,ht⟩,rfl⟩)
        simpa only [paid.2.2.2.1 _ onBody d] using coercive
      let jets := fun (x:Model) (hx:x∈K) (θ:Z t) (ht:θ∈body t) (d:ℝ) (hd:d∈Icc (0:ℝ) 1)
          (J:ℕ) (ρ:ℝ) (small:ρ∈Icc (0:ℝ) 1) (Y:Set Model) =>
        T₀.paid J small (paid.2.2.2.2.1 x hx θ ht d hd) Y
      And.intro made (And.intro read (And.intro lower jets))
    let centered := fun (K:Set Model) (ck:IsCompact K) (inK:K⊆rows.window)
        (χ:Model→ℝ) (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (one:∀ u:Model,‖u‖<1 → χ u=1) (t:T) =>
      let made := (materials K ck inK χ sc cc t).1
      let T₀ := made.choose_spec.choose
      let data := made.choose_spec.choose_spec
      let collar := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer K active ck openActive (inK.trans inActive))
      let A := native_centered_ground_menu (body t) T₀ (collar.extend (shift t))
        (collar.extend_smooth openActive _ (smooth t)) a (fun u hu=>by rw [data.2.1]; exact one u hu)
      let track := fun (x:Model) (θ:body t)=>(x,shift t x+a • θ.val)
      let menu : ∃ P:CenteredGaussianMenu (body t) n,P.size=1 ∧ P.cutoff=χ ∧
          (∀ j,P.grade j=0 ∧ ∀ l,P.multi j l=0) ∧
          ∀ x∈K,∀ (θ:body t) (d:ℝ),
            let m := P.mark θ (d,x)
            let ground := T₀.mark (d,track x θ)
            m.width=d ∧ m.weight=ground.weight ∧ m.frequency=ground.frequency ∧
              m.damping=ground.damping ∧ m.chirp=ground.chirp ∧
              ∀ i,m.realCoeff i=ground.realCoeff 0 ∧ m.imagCoeff i=ground.imagCoeff 0 := by
        refine ⟨A,rfl,data.2.1,data.2.2.1,?_⟩
        intro x hx θ d m ground
        have offsetEq : collar.extend (shift t) x=shift t x := (collar.extend_germ (shift t) (collar.includes hx)).eq_of_nhds
        have onBody := made.choose.includes (show track x θ ∈ _ from ⟨(x,θ.val),⟨hx,θ.property⟩,rfl⟩)
        have original := data.2.2.2.1 _ onBody d
        have read : m=ground := by
          change { T₀.mark (d,(x,collar.extend (shift t) x+a • θ.val)) with width:=d }=T₀.mark (d,track x θ)
          rw [offsetEq]
          change { T₀.mark (d,track x θ) with width:=d }=T₀.mark (d,track x θ)
          rw [original]
        refine ⟨rfl,?_,?_,?_,?_,?_⟩
        · exact congrArg (fun m=>m.weight) read
        · exact congrArg (fun m=>m.frequency) read
        · exact congrArg (fun m=>m.damping) read
        · exact congrArg (fun m=>m.chirp) read
        · intro i
          have hi : i=(0:Fin 1) := Subsingleton.elim _ _
          subst i
          exact ⟨congrArg (fun m=>m.realCoeff 0) read,congrArg (fun m=>m.imagCoeff 0) read⟩
      let P := menu.choose
      let saved : tsupport P.cutoff⊆tsupport χ := by
        simpa only [menu.choose_spec.2.1] using (Subset.rfl : tsupport χ⊆tsupport χ)
      let placed := fun (U:Set Model) (inside:U⊆ep.target) (tube:GaussianSourceTube K (tsupport χ) U)
          (maximal:ep∈maximalAtlas IM ∞ M) (x:Model) (hx:x∈K) (d:{b:ℝ // 0<b})
          (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap) (θ:body t) =>
        native_fixed_ground_source P ep maximal K U ck inside tube saved x hx d ρ hr small θ
      And.intro menu placed
    let spectral := fun (x:Model) (hx:x∈rows.window) (t:T) =>
      let openAt := inActive hx
      let rad := tubes.choose_spec.choose index
      let below := (tubes.choose_spec.choose_spec.2.2.1 index (lab t)).2.2.1
      let original := native_original_physical_window_on_template upd jg gm gmPos coords (center t) (cell t)
        (facts.2.1 index (lab t)).1 (law t) (body t) (prototype t) 1 rad below
        (Metric.ball (prototype t) rad) (region site) (info.2.2 site).1 ((info.2.2 site).2.2.2.2 t false)
        V openV onD liftY test rawOn onto undo x openAt.1.1 openAt.1.2
      let ν := compactMaterialHaar (body t) (law t)
      let ratio := fun θ:body t=>
        let p := (x,shift t x+a • θ.val)
        nativePhysicalRatio upd.stress (upd.metric x) coords (upd.row x) (fderiv ℝ upd.row x)
          (ξ t p) ((«G» t).right p) ((«G» t).left p) ((«G» t).hessian p)
      let cost := (cell t).constant/a*(4*(2*((cell t).cutoff:ℝ)+3))
      let event := show (∀ ε:ℝ,0≤ε → ε≤1 → ν (spectralFailure ratio ε)≤ENNReal.ofReal (cost*ε)) ∧
          ∀ U:Set (body t),0<ν U →
            let margin := min 1 ((ν U).toReal/(2*(cost+1)))
            0<margin ∧ margin≤1 ∧ ∀ ε:ℝ,0<ε → ε≤margin → ∃ θ∈U,SpectralSeparated (ratio θ) ε from by
        dsimp only [ratio]
        rw [sameStress]
        exact native_original_spectral_marginal (law t) (body t) (compactBody _ _ _ _) original.2.2.2.2.2.2.1
          (facts.2.1 index (lab t)).2.2.2.le a ha (har.trans below)
      let physical := fun θ:body t => («G» t).physical (x,shift t x+a • θ.val) (maps t x openAt θ.property)
      And.intro event physical
    let radial := fun (K:Set Model) (ck:IsCompact K) (fits:K⊆rows.window) (t:T) =>
      let activeK := fits.trans inActive
      let rad := tubes.choose_spec.choose index
      let below := (tubes.choose_spec.choose_spec.2.2.1 index (lab t)).2.2.1
      let rawFit : IsCompact ((rawAt t) '' K) := ck.image_of_continuousOn
        (((rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd).continuousOn.mono (fun _ hx=>(activeK hx).1.1))
      let worksAt (v) (hv:v∈(rawAt t) '' K) := show (cell t).works jg gm coords (center t) (law t) (body t) v from by
        obtain ⟨x,hx,rfl⟩ := hv
        exact ((info.2.2 site).2.2.2.2 t false (par x) (activeK hx).1.2).1
      let ontoAt (v) (hv:v∈(rawAt t) '' K) := show Surjective v.2.1 from by
        obtain ⟨x,hx,rfl⟩ := hv
        exact onto x (activeK hx).1.1
      let inverse := (cell t).exists_uniform_mixedStressRangeSection_bound_on_tube jg gm coords (center t)
        rawFit (compactBody _ _ _ _) worksAt (facts.2.1 index (lab t)).2.1 ontoAt
        (show rad∈Icc (0:ℝ) (cell t).scale from ⟨ha.le.trans har,below⟩)
      let mapsAt (x:Model) (hx:x∈K) (r:ℝ) (hr:r∈Icc (0:ℝ) rad) (θ:Z t) (hθ:θ∈body t) :
          (x,shift t x+r • θ)∈(«G» t).guard := by
        let full := native_original_physical_window_on_template upd jg gm gmPos coords (center t) (cell t)
          (facts.2.1 index (lab t)).1 (law t) (body t) (prototype t) 1 rad below
          (Metric.ball (prototype t) rad) (region site) (info.2.2 site).1 ((info.2.2 site).2.2.2.2 t false)
          V openV onD liftY test rawOn onto undo x (activeK hx).1.1 (activeK hx).1.2
        rcases hr.1.eq_or_lt with eq | pos
        · subst r
          simpa only [zero_smul,add_zero] using full.2.2.2.2.1
        · exact full.2.2.2.2.2.2.2.2.1 x (activeK hx).1 r pos hr.2 hθ
      let ticket := native_radial_column_quadrature («G» t).unitColumn («G» t).guard («G» t).isOpen_guard
        («G» t).unitColumn_smooth K ck (body t) (compactBody _ _ _ _) (law t) (shift t)
        ((smooth t).continuousOn.mono activeK) rad mapsAt
      let ν := compactMaterialHaar (body t) (law t)
      let draw := fun x (θ:body t)=>(«G» t).unitColumn (x,shift t x+a • θ.val)
      let receipt := show ∃ F:Model→(body t)→StrongDual ℝ S,F=draw ∧ ∃ L>0,
          (∀ x∈K,∀ b∈Icc (0:ℝ) rad,∀ θ:body t,
            let sample := fun u:body t=>(«G» t).unitColumn (x,shift t x+b • u.val)
            ‖ν.real univ • sample θ-∫ u,sample u ∂ν‖≤(2*L*b)*ν.real univ) ∧
          ∀ x∈K,∀ θ:body t,‖ν.real univ • F x θ-rows.column x t‖≤(2*L*a)*ν.real univ from by
        refine ⟨draw,rfl,ticket.choose,ticket.choose_spec.1,ticket.choose_spec.2,?_⟩
        intro x hx θ
        rw [reached.2.2.2.choose_spec.2.1]
        exact ticket.choose_spec.2 x hx a ⟨ha.le,har⟩ θ
      And.intro receipt inverse
    let pointSigns := fun (x:Model) (hx:x∈rows.window) (inPad:par x∈pad)
        (onPart:par x∈tsupport (part site)) (v:(upd.row x).ker) (nv:(v:S)≠0) =>
      let located := native_physical_signed_parameter_window Tile jg gm gmPos coords K C D₁ E₀ μ L
        i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
        obs inter_subset_right (fun _ h=>h.1) x ⟨inPad,(inActive hx).1.1⟩ site onPart
      show ∃ t:T,∀ θ:body t,0<(«G» t).unitColumn (x,shift t x+a • θ.val) v from by
        obtain ⟨t,found⟩ := located.2 v.val nv v.property
        refine ⟨t,?_⟩
        intro θ
        let p := (x,shift t x+a • θ.val)
        have inside := maps t x (inActive hx) θ.property
        have sight := found false a ha.le har θ.val θ.property
        change 0<(1:ℝ)*mixedStressCovector jg (ξ t p) (ξ t p) v at sight
        have seen : 0<mixedStressCovector upd.stress (ξ t p) (ξ t p) v := by
          rw [sameStress]
          simpa only [one_mul] using sight
        have energy := native_angular_ground_energy_pos upd («G» t) p inside
        have mass0 := nativeGaussianMass_pos _ ((«G» t).damping_definite (EuclideanSpace.equiv (Fin n) ℝ) inside)
        change 0<((«G» t).gaussianMass p*(1/2:ℝ)*upd.groundEnergy x (ξ t p) ((«G» t).right p 0) ((«G» t).right p 1))*
          mixedStressCovector upd.stress (ξ t p) (ξ t p) v
        exact mul_pos (mul_pos (mul_pos mass0 (by norm_num)) energy) seen
    And.intro (And.intro (And.intro (And.intro count (And.intro reached.1 (And.intro reached.2.1 (And.intro normalized reached.2.2)))) materials) centered) (And.intro spectral (And.intro radial pointSigns))
  let initial := (perSite primary (subset_tsupport _ selected.choose_spec.ne')).1.1.1
  let participants := Finset.univ.filter (fun s:↥sites => par y∈tsupport (part s))
  let elected := fun s:↥participants => perSite s.val (Finset.mem_filter.mp s.property).2
  let fund := fun s:↥participants => (elected s).1.1.1
  let rows := fun s:↥participants => (fund s).2.2.2.2.2.choose
  let off := Finset.univ \ participants
  let outside := fun s:↥off => V∩par ⁻¹' (tsupport (part s.val))ᶜ
  let neighborhood := positive∩((⋂ s:↥participants,(rows s).window)∩(⋂ s:↥off,outside s))
  let subWindow (s:↥participants) : neighborhood⊆(rows s).window := fun _ hx => mem_iInter.mp hx.2.1 s
  let opened : IsOpen neighborhood := posOpen.inter ((isOpen_iInter_of_finite (fun s=>(rows s).opened)).inter
    (isOpen_iInter_of_finite (fun s=>rawOn.continuousOn.isOpen_inter_preimage openV (isClosed_tsupport _).isOpen_compl)))
  let centerIn : y∈neighborhood := ⟨posCenter,mem_iInter.mpr (fun s=>(rows s).center),mem_iInter.mpr fun s=>
    ⟨hy,fun active=>(Finset.mem_sdiff.mp s.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩)⟩⟩
  let activeSquares (x:Model) (hx:x∈neighborhood) : (∑ s:↥participants,(amps s.val x)^2)=1 := by
    rw [Finset.sum_coe_sort participants (fun s=>(amps s x)^2)]
    calc
      _ = ∑ s:↥sites,(amps s x)^2 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s hs no
        let j : ↥off := ⟨s,Finset.mem_sdiff.mpr ⟨hs,no⟩⟩
        have outsideAt := (mem_iInter.mp hx.2.2 j).2
        have zero : part s (par x)=0 := by
          by_contra h
          exact outsideAt (subset_tsupport _ h)
        simp only [amps,zero,zero_div,zero_pow (by decide : (2:ℕ)≠0)]
      _ = 1 := partition x hx.1
  let total := fun (C:↥participants→ℝ) (x:Model) =>
    ∑ s:↥participants,∑ t,(rows s).intensity (C s) x t • (rows s).column x t
  let full : ∀ C:↥participants→ℝ,ContDiffOn ℝ ∞ (total C) neighborhood ∧
      ∀ x∈neighborhood,∀ v∈(upd.row x).ker,total C x v=upd.forcing x v := by
    intro C
    refine ⟨?_,?_⟩
    · apply ContDiffOn.sum (s := Finset.univ)
      intro s _
      apply ContDiffOn.sum (s := Finset.univ)
      intro t _
      exact (((rows s).intensity_smooth (C s) t).mono (subWindow s)).smul
        (((rows s).column_smooth t).mono (subWindow s))
    · intro x hx v hv
      calc
        total C x v = ∑ s:↥participants,(∑ t,(rows s).intensity (C s) x t • (rows s).column x t) v := by
          rw [total,ContinuousLinearMap.sum_apply]
        _ = ∑ s:↥participants,(amps s.val x)^2*upd.forcing x v :=
          Finset.sum_congr rfl (fun s _=>(rows s).reading x (subWindow s hx) (C s) v hv)
        _ = upd.forcing x v := by rw [←Finset.sum_mul,activeSquares x hx,one_mul]
  let correction (C:↥participants→ℝ) (x:Model) (hx:x∈neighborhood) (q:S) :
      metricRowCoefficient (upd.metric x) (upd.row x) (upd.forcing x-total C x) (upd.row x q)+
        total C x q=upd.forcing x q := by
    let rem := upd.forcing x-total C x
    have zero (v:S) (hv:v∈(upd.row x).ker) : rem v=0 := by
      change upd.forcing x v-total C x v=0
      rw [(full C).2 x hx v hv,sub_self]
    have atX := onD hx.1.1
    have read := metricRowCoefficient_comp (upd.metric x) (upd.positive x atX) (upd.row x)
      (upd.onto x atX) rem zero
    have atQ := congrArg (fun F:StrongDual ℝ S=>F q) read
    change metricRowCoefficient (upd.metric x) (upd.row x) rem (upd.row x q)=upd.forcing x q-total C x q at atQ
    exact (eq_sub_iff_add_eq.mp atQ)
  let commonPositive : ∃ C₀>0,∃ B:Set Model,IsOpen B ∧ y∈B ∧ B⊆neighborhood ∧ ∀ C≥C₀,
      (∀ s:↥participants,∀ t,∀ x∈B,1<(rows s).intensity C x t) ∧
      (∀ s:↥participants,∀ t,ContDiffOn ℝ ∞ (fun x=>Real.sqrt ((rows s).intensity C x t)) B) ∧
      (∀ K:Set Model,IsCompact K → K⊆B → ∀ J:ℕ,∃ P≥0,∀ s:↥participants,∀ t k,k≤J →
        ∀ x∈K,‖iteratedFDeriv ℝ k (fun z=>(rows s).intensity C z t) x‖≤P) ∧
      ∀ x∈B,∀ v∈(upd.row x).ker,
        (∑ s:↥participants,∑ t,(Real.sqrt ((rows s).intensity C x t))^2 • (rows s).column x t) v=upd.forcing x v := by
    let threshold := fun s:↥participants => (rows s).positive.choose
    let localRoom := fun s:↥participants => (rows s).positive.choose_spec.2
    let C₀ := 1+∑ s:↥participants,threshold s
    have pc (s:↥participants) : 0<threshold s := (rows s).positive.choose_spec.1
    have nn : 0≤∑ s:↥participants,threshold s := Finset.sum_nonneg (fun s _=>(pc s).le)
    have below (s:↥participants) : threshold s≤C₀ :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=threshold) (fun i _=>(pc i).le) (Finset.mem_univ s)).trans
        (le_add_of_nonneg_left zero_le_one)
    let B := neighborhood∩(⋂ s:↥participants,(localRoom s).choose)
    have sub (s:↥participants) : B⊆(localRoom s).choose := fun _ h=>mem_iInter.mp h.2 s
    have opB : IsOpen B := opened.inter (isOpen_iInter_of_finite fun s=>(localRoom s).choose_spec.1)
    refine ⟨C₀,add_pos_of_pos_of_nonneg zero_lt_one nn,B,opB,
      ⟨centerIn,mem_iInter.mpr fun s=>(localRoom s).choose_spec.2.1⟩,inter_subset_left,?_⟩
    intro C hC
    let spent := fun s:↥participants => (localRoom s).choose_spec.2.2.2 C ((below s).trans hC)
    have pos (s:↥participants) (t:↥(tags s.val)) (x:Model) (hx:x∈B) :
        1<(rows s).intensity C x t := (spent s).1 x (sub s hx) t
    refine ⟨pos,?_,?_,?_⟩
    · intro s t x hx
      have base := (rows s).intensity_smooth C t
      exact ((Real.contDiffAt_sqrt (zero_lt_one.trans (pos s t x hx)).ne').comp x
        (base.contDiffAt ((rows s).opened.mem_nhds (subWindow s hx.1)))).contDiffWithinAt
    · intro K compactK inK J
      choose P nonneg price using fun s:↥participants=>(spent s).2 K compactK (inK.trans (sub s)) J
      exact ⟨∑ s,P s,Finset.sum_nonneg (fun s _=>nonneg s),fun s t k hk x hx=>
        (price s t k hk x hx).trans (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ s))⟩
    · intro x hx v hv
      have sq (s:↥participants) (t:↥(tags s.val)) :
          (Real.sqrt ((rows s).intensity C x t))^2=(rows s).intensity C x t :=
        Real.sq_sqrt (zero_lt_one.trans (pos s t x hx)).le
      simp_rw [sq]
      exact (full (fun _=>C)).2 x hx.1 v hv
  let amount : (∑ s:↥participants,(tags s.val).card)≤∑ s:↥sites,(tags s).card := by
    rw [Finset.sum_coe_sort participants (fun s=>(tags s).card)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  let original := And.intro initial.2.1 (And.intro initial.2.2.1
    (And.intro initial.2.2.2.1 initial.2.2.2.2.1))
  let supported := And.intro fund (And.intro opened (And.intro centerIn (And.intro subWindow
    (And.intro activeSquares (And.intro full correction)))))
  let aggregate := And.intro initial.1 (And.intro original (And.intro amount (And.intro supported commonPositive)))
  let positions := fun (regular : ∀ z ∈ V, ContDiffAt ℝ 2 (F₀ ∘ (ep.symm : Model → M)) z)
      (C : ↥participants → ℝ) =>
    let pos := native_spatial_remainder_normal_position upd neighborhood opened
      (fun _ hx => onD hx.1.1) (total C) (full C).1 (correction C)
    And.intro pos.1 (And.intro pos.2.1 (And.intro pos.2.2.1 (And.intro pos.2.2.2.1
      (fun x (hx : x ∈ neighborhood) => pos.2.2.2.2 x hx (regular x hx.1.1)))))
  let srcBody (s:↥participants) (t:↥(tags s.val)) :=
    let lab := labelAt t.val.val false
    L i₀ 1 lab.val.val (cells (addr false) lab).d
  let Source := fun s:↥participants => Σ t:↥(tags s.val),↥(srcBody s t)
  let covers := fun (x:Model) (hx:x∈neighborhood) =>
    let atSite (s:↥participants) :=
      let spatial := (fund s).2.2.1
      let same := (fund s).2.2.2.2.2.choose_spec.1
      let here : x∈spatial.choose := same ▸ subWindow s hx
      spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2 x here
    let tagged := fun s:↥participants => (atSite s).choose_spec.2.2
    let Q (s:↥participants) : PhysicalMeanMenu upd x (onD hx.1.1) (Source s) := (tagged s).choose
    let label := fun s:↥participants => (tagged s).choose_spec.2.2.2.choose
    let signed (s:↥participants) : (Q s).Signed := (tagged s).choose_spec.2.2.2.choose_spec.2.2.2.2.1
    let col (s:↥participants) (j:Fin (Q s).count) : (Q s).column j=(rows s).column x (label s j) := by
      rw [(fund s).2.2.2.2.2.choose_spec.2.1]
      exact ((tagged s).choose_spec.2.2.2.choose_spec.2.2.2.1 j).trans ((atSite s).choose_spec.1 _).symm
    let weight (s:↥participants) (b:ℝ) (j:Fin (Q s).count) :
        (Q s).intensity b (amps s.val x) (upd.forcing x) j=(rows s).intensity b x (label s j) := by
      rw [(fund s).2.2.2.2.2.choose_spec.2.2]
      let here : x∈(fund s).2.2.1.choose := (fund s).2.2.2.2.2.choose_spec.1 ▸ subWindow s hx
      exact ((fund s).2.2.2.2.1.2 x here b).1 j
    let count : (∑ s:↥participants,(Q s).count)=∑ s:↥participants,(tags s.val).card := by
      apply Finset.sum_congr rfl
      intro s _
      exact (tagged s).choose_spec.1.trans (Fintype.card_coe _)
    let labels : ∀ s:↥participants,∃ e:Fin (Q s).count ≃ ↥(tags s.val),
        (∀ j,(Q s).column j=(rows s).column x (e j)) ∧
        ∀ b j,(Q s).intensity b (amps s.val x) (upd.forcing x) j=(rows s).intensity b x (e j) :=
      fun s=>⟨label s,col s,weight s⟩
    let cover := fun gate:↥participants→ℝ => native_supported_mean_cover upd (onD hx.1.1) Q signed
      (fun s=>amps s.val x) gate (activeSquares x hx)
    let same := fun (gate:↥participants→ℝ) (order:ℕ) (C:ℝ) =>
      show (cover gate).choose.leading ((cover gate).choose.selected order C (upd.forcing x))=
        total (fun s=>if order=0 then C*(gate s)^2 else 0) x from by
        rw [((cover gate).choose_spec.2.choose_spec.2 order C (upd.forcing x)).1]
        apply Finset.sum_congr rfl
        intro s _
        let b := if order=0 then C*(gate s)^2 else 0
        calc
          (Q s).fullMean ((Q s).intensity b (amps s.val x) (upd.forcing x)) =
              ∑ j,(rows s).intensity b x (label s j) • (rows s).column x (label s j) := by
                change (∑ j:Fin (Q s).count,(Q s).intensity b (amps s.val x) (upd.forcing x) j • (Q s).column j)=_
                apply Finset.sum_congr rfl
                intro j _
                rw [weight s b j,col s j]
          _ = _ := (label s).sum_comp (fun t=>(rows s).intensity b x t • (rows s).column x t)
    let size (gate:↥participants→ℝ) :
        (∑ i,((cover gate).choose.menu i).count)=∑ s:↥participants,(tags s.val).card := by
      let index := (cover gate).choose_spec.2.choose
      calc
        _ = ∑ i,(Q (index i)).count := Finset.sum_congr rfl
          (fun i _=>((cover gate).choose_spec.2.choose_spec.1 i).2.2.2.2.choose)
        _ = _ := (index.sum_comp (fun s=>(Q s).count)).trans count
    let positive (inside:x∈commonPositive.choose_spec.2.choose) (C:ℝ) (paid:commonPositive.choose≤C) :
        ∀ i j,1<(cover (fun _=>1)).choose.selected 0 C (upd.forcing x) i j := by
      let A := (cover (fun _=>1)).choose
      let index := (cover (fun _=>1)).choose_spec.2.choose
      intro i j
      let site := (cover (fun _=>1)).choose_spec.2.choose_spec.1 i
      let slots := site.2.2.2.2
      let k := Fin.cast slots.choose j
      have hit := ((slots.choose_spec j).2.2.2.2 C (amps (index i).val x) (upd.forcing x)).trans
        (weight (index i) C k)
      change 1<(A.menu i).intensity (if (0:ℕ)=0 then C*(A.guard i)^2 else 0) (A.mask i) (upd.forcing x) j
      rw [if_pos rfl,site.2.1,one_pow,mul_one,site.1,hit]
      exact (commonPositive.choose_spec.2.choose_spec.2.2.2 C paid).1 (index i) (label (index i) k) x inside
    And.intro count (And.intro labels (And.intro (fun gate=>And.intro (cover gate)
      (And.intro (size gate) (same gate))) positive))
  let coreRoom := commonPositive.choose_spec.2
  let radial := Metric.isOpen_iff.mp coreRoom.choose_spec.1 y coreRoom.choose_spec.2.1
  let radius := radial.choose/2
  let positiveRadius : 0<radius := half_pos radial.choose_spec.1
  let K₀ := closedBall y radius
  let buffered : K₀⊆coreRoom.choose :=
    (closedBall_subset_ball (half_lt_self radial.choose_spec.1)).trans radial.choose_spec.2
  let inW : K₀⊆neighborhood := buffered.trans coreRoom.choose_spec.2.2.1
  let cutoff := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (closedBall (0:Model) 1) (ball (0:Model) 2) (isCompact_closedBall _ _) isOpen_ball
    (closedBall_subset_ball (by norm_num : (1:ℝ)<2)))
  let materials := fun (s:↥participants) (t:↥(tags s.val)) =>
    (elected s).1.1.2 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s))
      cutoff.cutoff cutoff.smooth cutoff.compact t
  let damping := fun (s:↥participants) (t:↥(tags s.val)) => (materials s t).1.choose_spec.choose.dampingFloor
  let positiveDamping (s:↥participants) (t:↥(tags s.val)) : 0<damping s t := (materials s t).1.choose_spec.choose.positive
  let cost := fun s:↥participants => ∑ t:↥(tags s.val),(damping s t)⁻¹
  let costNonneg (s:↥participants) : 0≤cost s := Finset.sum_nonneg (fun t _=>(inv_pos.mpr (positiveDamping s t)).le)
  let price := 1+∑ s:↥participants,cost s
  let floor := price⁻¹
  let floorPos : 0<floor := inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun s _=>costNonneg s)))
  let below (s:↥participants) (t:↥(tags s.val)) : floor≤damping s t := by
    have slotBound : (damping s t)⁻¹≤cost s := Finset.single_le_sum
      (s:=Finset.univ) (f:=fun t=>(damping s t)⁻¹) (fun t _=>(inv_pos.mpr (positiveDamping s t)).le) (Finset.mem_univ t)
    have budget : (damping s t)⁻¹≤price := (slotBound.trans (Finset.single_le_sum
      (s:=Finset.univ) (f:=cost) (fun s _=>costNonneg s) (Finset.mem_univ s))).trans (le_add_of_nonneg_left zero_le_one)
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (positiveDamping s t)) budget
  let common := fun (s:↥participants) (t:↥(tags s.val)) (x:Model) (hx:x∈K₀)
      (θ:NativeMarkSource 96 (cells (addr false) (labelAt t.val.val false)).d) (ht:θ∈srcBody s t) (d:ℝ) (hd:d∈Icc (0:ℝ) 1) (v:Model) =>
    (mul_le_mul_of_nonneg_right (below s t) (sq_nonneg ‖v‖)).trans ((materials s t).2.2.1 x hx θ ht d hd v)
  let buffer := And.intro positiveRadius (And.intro buffered (And.intro cutoff.compact
    (And.intro cutoff.smooth (fun x (hx:x∈closedBall (0:Model) 1)=>cutoff.plateau (cutoff.includes hx)))))
  let ground := And.intro buffer (And.intro materials (And.intro floorPos common))
  let tube := Classical.choice (exists_gaussianSourceTube K₀ (tsupport cutoff.cutoff) coreRoom.choose
    (isCompact_closedBall _ _) cutoff.compact coreRoom.choose_spec.1 buffered)
  let inside : coreRoom.choose⊆ep.target := fun _ hx=>upd.inside (onD (coreRoom.choose_spec.2.2.1 hx).1.1)
  let source := fun (s:↥participants) (t:↥(tags s.val)) =>
    (elected s).1.2 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s)) cutoff.cutoff cutoff.smooth
      cutoff.compact (fun u hu=>cutoff.plateau (cutoff.includes (by simpa only [mem_closedBall,dist_zero_right] using hu.le))) t
  let actual := fun (maximal:ep∈maximalAtlas IM ∞ M) =>
    let place := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap)
        (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) =>
      (source s t).2 coreRoom.choose inside tube maximal x hx d ρ hr small θ
    let sourceLaw (s:↥participants) (t:↥(tags s.val)) :=
      let lab := labelAt t.val.val false
      μ i₀ 1 lab.val.val (cells (addr false) lab).d
    let column := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap)
        (s:↥participants) (t:↥(tags s.val)) =>
      let raw := (source s t).1
      let P := raw.choose
      let j : Fin P.size := ⟨0,by simpa only [raw.choose_spec.1] using (one_pos : 0<(1:ℕ))⟩
      let sites := fun θ:↥(srcBody s t) => (place x hx d ρ hr small s t θ).choose
      show (∫ θ:↥(srcBody s t),let m := P.mark θ (d,x)
        (nativeGaussianMass m.damping*(1/2:ℝ)*(‖m.realCoeff j‖^2+‖m.imagCoeff j‖^2)) •
          mixedStressCovector upd.stress (sites θ).covector (sites θ).covector
            ∂compactMaterialHaar (srcBody s t) (sourceLaw s t))=(rows s).column x t from by
        apply Eq.trans ?_ ((materials s t).2.1 x hx (d:ℝ))
        apply integral_congr_ae
        apply ae_of_all
        intro θ
        let eq := raw.choose_spec.2.2.2 x hx θ (d:ℝ)
        have cov := (place x hx d ρ hr small s t θ).choose_spec.2.2.2.1
        rw [cov,eq.2.2.1,eq.2.2.2.1,(eq.2.2.2.2.2 j).1,(eq.2.2.2.2.2 j).2]
    let family := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap) =>
      let Ω := Σ s:↥participants,Σ t:↥(tags s.val),↥(srcBody s t)
      let sites := fun θ:Ω=>(place x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose
      show ∃ F:GlobalSamplingPrimary Ω n M,∀ θ,
          F.realPosition θ=(sites θ).realPosition ∧ F.imagPosition θ=(sites θ).imagPosition ∧
            tsupport (F.realPosition θ)⊆ep.symm '' coreRoom.choose ∧ tsupport (F.imagPosition θ)⊆ep.symm '' coreRoom.choose from by
        refine ⟨fixedGaussianPrimary sites,?_⟩
        intro θ
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,re,im,_,_⟩ :=
          (place x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose_spec
        exact ⟨rfl,rfl,re,im⟩
    let schedule := fun (ν:ℝ) (nonneg:0≤ν) (short:ν<1) =>
      let positive : ∀ᶠ d in 𝓝[>] (0:ℝ),d^ν≠0 := by
        filter_upwards [self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ)] with d hd
        exact (Real.rpow_pos_of_pos hd ν).ne'
      let available := exists_gaussian_radius_width tube.cap tube.positive (gaussian_power_effective_radius short) positive
      let cap := min 1 available.choose
      let uniform := fun (d:ℝ) (hd:d∈Ioc 0 cap) =>
        let p : {b:ℝ // 0<b} := ⟨d,hd.1⟩
        let scale := available.choose_spec.2 d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
        let bounded : d∈Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2.trans (min_le_left _ _)⟩
        let hρ : d^ν∈Icc (0:ℝ) 1 := ⟨(Real.rpow_pos_of_pos hd.1 ν).le,Real.rpow_le_one hd.1.le bounded.2 nonneg⟩
        let original := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) =>
          And.intro (place x hx p (d^ν) scale.1 scale.2 s t θ)
            (fun (J:ℕ) (Y:Set Model)=>(materials s t).2.2.2 x hx θ.val θ.property d bounded J (d^ν) hρ Y)
        And.intro hρ (And.intro scale.2 original)
      And.intro (lt_min zero_lt_one available.choose_spec.1) uniform
    let profileCost := fun (J:ℕ) (s:↥participants) (t:↥(tags s.val)) =>
      (materials s t).1.choose_spec.choose.positionPrice (J+1)
    let price := fun J:ℕ => ∑ s:↥participants,∑ t:↥(tags s.val),profileCost J s t
    let bound (J:ℕ) (s:↥participants) (t:↥(tags s.val)) : profileCost J s t≤price J :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=profileCost J s) (fun _ _=>zero_le _) (Finset.mem_univ t)).trans
        (Finset.single_le_sum (s:=Finset.univ) (f:=fun s=>∑ t:↥(tags s.val),profileCost J s t)
          (fun _ _=>zero_le _) (Finset.mem_univ s))
    let sampled := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1)
        (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1) (small:|(d:ℝ)/ρ|≤tube.cap)
        (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) (J:ℕ) =>
      let raw := (source s t).1
      let P := raw.choose
      let T₀ := (materials s t).1.choose_spec.choose
      let ground := (materials s t).1.choose_spec.choose_spec
      let m := P.mark θ (d,x)
      let paid := raw.choose_spec.2.2.2 x hx θ (d:ℝ)
      let receipt := place x hx d ρ positive.ne' small s t θ
      let S := (receipt).choose
      let real := (receipt).choose_spec.2.2.2.2.2.2.1
      let imag := (receipt).choose_spec.2.2.2.2.2.2.2.1
      let shape := fun im:Bool=>native_single_ground_profile (p:=m) raw.choose_spec.1 P.coordinate T₀.coordinate
        P.grade T₀.grade P.multi T₀.powers (raw.choose_spec.2.1.trans ground.2.1.symm)
        raw.choose_spec.2.2.1 ground.2.2.1 paid.2.2.2.1 paid.2.2.2.2.1 paid.2.2.2.2.2 im ρ
      let multiply := fun (f:Model→CriticalEmbedding.E (criticalDim n)) (u:Model)=>GaussianPrimary.envelope u • f u
      let re := (congrArg multiply real).trans (shape false)
      let im := (congrArg multiply imag).trans (shape true)
      let jets := (materials s t).2.2.2 x hx θ.val θ.property (d:ℝ) ⟨d.property.le,short⟩ (J+1) ρ ⟨positive.le,unit⟩
        (GaussianPrimary.offset S.center S.width '' S.footprint)
      let output := native_sampled_fixed_source S J (profileCost J s t)
        (by rw [re]; exact jets.2 true false) (by rw [im]; exact jets.2 true true)
      let cost : output.choose.profile≤price J := output.choose_spec.2.2.2.1.le.trans (bound J s t)
      And.intro output cost
    let power := fun (ν:ℝ) (hν:0≤ν) (short:ν<1) =>
      let original := schedule ν hν short
      let realized := fun (d:ℝ) hd =>
        let reached := original.2 d hd
        let p : {b:ℝ // 0<b} := ⟨d,hd.1⟩
        let small : d≤1 := hd.2.trans (min_le_left _ _)
        fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) (J:ℕ) =>
          sampled x hx p small (d^ν) (Real.rpow_pos_of_pos hd.1 ν) reached.1.2 reached.2.1 s t θ J
      And.intro original.1 realized
    let tables := And.intro bound (And.intro sampled power)
    let Tag := Σ s:↥sites,↥(tags s)
    let cellAt := fun k:Tag=>cells (addr false) (labelAt k.2.val.val false)
    let feeAt := fun k:Tag=>(cellAt k).constant/a*(4*(2*((cellAt k).cutoff:ℝ)+3))
    let bodyAt := fun k:Tag=>L i₀ 1 (labelAt k.2.val.val false).val.val (cellAt k).d
    let sourceAt := fun k:Tag=>μ i₀ 1 (labelAt k.2.val.val false).val.val (cellAt k).d
    let amountAt := fun k:Tag=>(sourceAt k (bodyAt k)).toReal
    let positiveMass (k:Tag) : 0<amountAt k := by
      letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
      exact ENNReal.toReal_pos (mass _ _ _ _).ne' ((compactBody _ _ _ _).measure_lt_top).ne
    let nonnegative (k:Tag) : 0≤feeAt k := mul_nonneg
      (div_nonneg (facts.2.1 (addr false) (labelAt k.2.val.val false)).2.2.2.le ha.le) (by positivity)
    let electedFloor := native_finite_ground_spectral_floor amountAt feeAt positiveMass nonnegative
    let ε := electedFloor.choose
    let event := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) =>
      (elected s).2.1 x (subWindow s (inW hx)) t
    let nodes := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) =>
      let k : Tag := ⟨s.val,t⟩
      let ν := compactMaterialHaar (bodyAt k) (sourceAt k)
      letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
      let marginal : ν univ=sourceAt k (bodyAt k) := by
        have h := congrArg (fun law:Measure (NativeMarkSource 96 (cellAt k).d)=>law univ)
          (compactMaterialHaar_spec (bodyAt k) (sourceAt k) (compactBody _ _ _ _)).2
        simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using h
      let pos : 0<ν univ := by rw [marginal]; exact mass _ _ _ _
      let data := event x hx s t
      let whole := data.1.2 univ pos
      let fits : ε≤min 1 ((ν univ).toReal/(2*(feeAt k+1))) := by
        rw [marginal]
        exact electedFloor.choose_spec.2.2 k
      let point := whole.2.2 ε electedFloor.choose_spec.1 fits
      let θ := point.choose
      let real := fun (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1) (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1)
          (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ) => sampled x hx d short ρ positive unit small s t θ J
      And.intro data.1 (And.intro point (And.intro (data.2 θ) real))
    let spectral := And.intro electedFloor.choose_spec.1 (And.intro electedFloor.choose_spec.2.1 nodes)
    let Active := Σ s:↥participants,↥(tags s.val)
    let m := Fintype.card Active
    let name : Fin m ≃ Active := (Fintype.equivFin Active).symm
    let count : m≤∑ s:↥sites,(tags s).card := by
      simpa only [m,Active,Fintype.card_sigma,Fintype.card_coe] using amount
    let magnitude := fun (C:ℝ) (k:Active)=> (isCompact_closedBall y radius).exists_bound_of_continuousOn
      (((rows k.1).intensity_smooth C k.2).continuousOn.mono (inW.trans (subWindow k.1)))
    let frequency := fun k:Active=>
      let T₀ := (materials k.1 k.2).1.choose_spec.choose
      T₀.compactParameters.exists_bound_of_continuousOn T₀.smoothMark.frequency.continuous.continuousOn
    let key := fun i:Fin m=>(⟨(name i).1.val,(name i).2⟩:Tag)
    let Ω₀ := fun i:Fin m=>↥(bodyAt (key i))
    let marginal := fun i:Fin m=>compactMaterialHaar (bodyAt (key i)) (sourceAt (key i))
    let massOf (i:Fin m) : marginal i univ=ENNReal.ofReal (amountAt (key i)) := by
      let k := key i
      letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
      have h := congrArg (fun μ₀:Measure (NativeMarkSource 96 (cellAt k).d)=>μ₀ univ)
        (compactMaterialHaar_spec (bodyAt k) (sourceAt k) (compactBody _ _ _ _)).2
      have hm : marginal i univ=sourceAt k (bodyAt k) := by
        simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using h
      exact hm.trans (ENNReal.ofReal_toReal ((compactBody _ _ _ _).measure_lt_top).ne).symm
    let rate := fun (upper:Fin m→ℝ) (J:ℕ) (i:Fin m)=>
      Real.sqrt (amountAt (key i))*Real.sqrt (upper i)*
        (profileCost J (name i).1 (name i).2:ℝ)*(1+(2:ℝ)^J*max 0 (frequency (name i)).choose)
    let withWeights := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1)
        (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1) (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ)
        (intensity upper:Fin m→ℝ) (bright:∀ i,0< intensity i) (capped:∀ i,intensity i≤upper i) =>
      let Ω := Σ s:↥participants,Σ t:↥(tags s.val),↥(srcBody s t)
      let atTag := fun i:Fin m => nodes x hx (name i).1 (name i).2
      let pick : Fin m→Ω := fun i=>⟨(name i).1,(name i).2,(atTag i).2.1.choose⟩
      let origin := family x hx d ρ positive.ne' small
      let «G» := origin.choose.select pick
      let made := fun i:Fin m => place x hx d ρ positive.ne' small (pick i).1 (pick i).2.1 (pick i).2.2
      let site := fun i:Fin m=>(made i).choose
      let original : ∀ i,«G».realPosition i=(site i).realPosition ∧ «G».imagPosition i=(site i).imagPosition :=
        fun i=>⟨(origin.choose_spec (pick i)).1,(origin.choose_spec (pick i)).2.1⟩
      let receipt := fun i:Fin m => (atTag i).2.2.2 d short ρ positive unit small J
      let raw := fun i:Fin m=>(receipt i).1.choose
      let thin (i:Fin m) : ((raw i).spatial:ℝ)≤1 := by
        rw [(receipt i).1.choose_spec.2.1,(made i).choose_spec.2.2.1]
        exact short
      let cap (i:Fin m) : Real.sqrt (amountAt (key i))*Real.sqrt (intensity i)*((raw i).profile:ℝ)*
          (1+(2:ℝ)^J*‖(raw i).frequency‖)≤rate upper J i := by
        let k := name i
        have freq : ‖(raw i).frequency‖≤max 0 (frequency k).choose := by
          let θ := (pick i).2.2
          have parameter := (materials k.1 k.2).1.choose_spec.choose_spec.2.2.2.2.1
            x hx θ.val θ.property (d:ℝ) (show (d:ℝ)∈Icc (0:ℝ) 1 from ⟨d.property.le,short⟩)
          rw [(receipt i).1.choose_spec.2.2.1,(made i).choose_spec.2.2.2.1,
            ((source k.1 k.2).1.choose_spec.2.2.2 x hx θ (d:ℝ)).2.2.1]
          exact ((frequency k).choose_spec _ parameter).trans (le_max_right _ _)
        have profile : (raw i).profile=profileCost J k.1 k.2 := (receipt i).1.choose_spec.2.2.2.1
        rw [profile]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (capped i)) (Real.sqrt_nonneg _)) (profileCost J k.1 k.2).property)
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left freq (by positivity)))
          (by positivity) (by positivity)
      let velocities := native_selected_ground_velocity «G» site original Ω₀ marginal (fun i=>amountAt (key i)) intensity massOf
        (fun i=>positiveMass (key i)) bright J raw thin (rate upper J) cap
      let physical := fun i:Fin m=>And.intro (atTag i).2.1.choose_spec.2 (atTag i).2.2.1
      And.intro physical velocities
    let integer := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1)
        (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1) (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ)
        (C:ℝ) (enough:commonPositive.choose≤C) =>
      let intensity := fun i:Fin m=>(rows (name i).1).intensity C x (name i).2
      let bright (i:Fin m) : 0< intensity i :=
        zero_lt_one.trans ((commonPositive.choose_spec.2.choose_spec.2.2.2 C enough).1
          (name i).1 (name i).2 x (buffered hx))
      let upper := fun i:Fin m=>max 0 (magnitude C (name i)).choose
      let capped (i:Fin m) : intensity i≤upper i :=
        ((le_abs_self (intensity i)).trans (by simpa only [Real.norm_eq_abs] using (magnitude C (name i)).choose_spec x hx)).trans (le_max_right _ _)
      withWeights x hx d short ρ positive unit small J intensity upper bright capped
    let native := And.intro count integer
    let funding := fun (s:↥participants) (t:↥(tags s.val)) =>
      (elected s).2.2.1 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s)) t
    let radial := fun (s:↥participants) (t:↥(tags s.val))=>(funding s t).1
    let sectionPrice := fun (s:↥participants) (t:↥(tags s.val))=>(funding s t).2
    let lawAt := fun (s:↥participants) (t:↥(tags s.val))=>compactMaterialHaar (srcBody s t) (sourceLaw s t)
    let magnitude0 := fun (C:ℝ) (s:↥participants) (t:↥(tags s.val))=>
      max 0 (magnitude C (⟨s,t⟩:Active)).choose
    let slotPrice := fun (C:ℝ) (s:↥participants) (t:↥(tags s.val))=>
      magnitude0 C s t*((2*(radial s t).choose_spec.2.choose)*(lawAt s t).real univ)
    let totalPrice := fun C=>∑ s:↥participants,∑ t:↥(tags s.val),slotPrice C s t
    let sampledMean := fun (C:ℝ) (x:Model) (hx:x∈K₀) =>
      let sample := fun (s:↥participants) (t:↥(tags s.val))=>
        (lawAt s t).real univ • (radial s t).choose x (nodes x hx s t).2.1.choose
      let selected := ∑ s:↥participants,∑ t:↥(tags s.val),(rows s).intensity C x t • sample s t
      let bounded (s:↥participants) (t:↥(tags s.val)) :
          ‖(rows s).intensity C x t • (sample s t-(rows s).column x t)‖≤a*slotPrice C s t := by
        have weight : |(rows s).intensity C x t|≤magnitude0 C s t := by
          apply le_trans _ (le_max_right _ _)
          simpa only [Real.norm_eq_abs] using (magnitude C (⟨s,t⟩:Active)).choose_spec x hx
        have margin := (radial s t).choose_spec.2.choose_spec.2.2 x hx (nodes x hx s t).2.1.choose
        rw [norm_smul,Real.norm_eq_abs]
        calc
          _ ≤ magnitude0 C s t*((2*(radial s t).choose_spec.2.choose*a)*(lawAt s t).real univ) :=
            mul_le_mul weight margin (norm_nonneg _) (le_max_left _ _)
          _ = _ := by dsimp only [slotPrice]; ring
      let error : ‖selected-total (fun _=>C) x‖≤a*totalPrice C := by
        have accord : selected-total (fun _=>C) x=
            ∑ s:↥participants,∑ t:↥(tags s.val),(rows s).intensity C x t • (sample s t-(rows s).column x t) := by
          simp only [smul_sub,Finset.sum_sub_distrib,selected,total]
        rw [accord]
        calc
          _ ≤ ∑ s:↥participants,‖∑ t:↥(tags s.val),(rows s).intensity C x t • (sample s t-(rows s).column x t)‖ := norm_sum_le _ _
          _ ≤ ∑ s:↥participants,∑ t:↥(tags s.val),a*slotPrice C s t := by
            apply Finset.sum_le_sum
            intro s _
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _=>bounded s t))
          _ = a*totalPrice C := by simp only [totalPrice,Finset.mul_sum]
      let kernel (v:S) (hv:v∈(upd.row x).ker) :
          |selected v-upd.forcing x v|≤(a*totalPrice C)*‖v‖ := by
        rw [←(full (fun _=>C)).2 x (inW hx) v hv]
        change ‖(selected-total (fun _=>C) x) v‖≤_
        exact ((selected-total (fun _=>C) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right error (norm_nonneg _))
      And.intro error kernel
    let centerRaw := fun (s:↥participants) (t:↥(tags s.val))=>
      let receipt := earlyRaw s.val t
      let member := (receipt).1.choose_spec.2.1
        (show par y∈pad∩tsupport (part s.val) from
          ⟨interior_subset (ray.choose_spec.2.1 base),(Finset.mem_filter.mp s.property).2⟩)
      let k : Tag := ⟨s.val,t⟩
      let small : a≤(cellAt k).scale := har.trans
        ((tubes.choose_spec.choose_spec.2.2.1 (addr false) (labelAt t.val.val false)).2.2.1)
      let pick := (nodes y (Metric.mem_closedBall_self positiveRadius.le) s t).2.1.choose
      (receipt).2.2 (par y) (interior_subset member) a ⟨ha.le,small⟩ pick
    let atSection := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val))=>
      let θ := (nodes x hx s t).2.1.choose
      let v := ((liftY x,(z t.val.val false).val.2),(test x,fderiv ℝ test x))
      (sectionPrice s t).choose_spec.2 v ⟨x,hx,rfl⟩ a ⟨ha.le,har⟩ θ.val θ.property
    let diagonal := And.intro (And.intro earlyRaw centerRaw)
      (And.intro (And.intro sectionPrice atSection) (And.intro radial sampledMean))
    let primarySlot : ↥participants := ⟨primary,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,subset_tsupport _ selected.choose_spec.ne'⟩⟩
    let pointRoom := ball y radius∩(V∩par ⁻¹' interior pad)
    let roomOpen : IsOpen pointRoom := isOpen_ball.inter (rawOn.continuousOn.isOpen_inter_preimage openV isOpen_interior)
    let atOrigin : y∈pointRoom := ⟨Metric.mem_ball_self positiveRadius,hy,ray.choose_spec.2.1 base⟩
    let exactNodes := fun (x:Model) (belongs:x∈pointRoom) =>
      let hx : x∈K₀ := ball_subset_closedBall belongs.1
      let hxD := onD belongs.2.1
      let fiber := (upd.row x).ker
      let coord := (stdOrthonormalBasis ℝ fiber).repr.toContinuousLinearEquiv
      let draw := fun (k:Active)=>(nodes x hx k.1 k.2).2.1.choose
      let pointColumn := fun (k:Active)=>(radial k.1 k.2).choose x (draw k)
      let H := fun (i:Fin m)=>amountAt (key i) • pointColumn (name i)
      let vector := fun (i:Fin m)=>coord (upd.projectMean x hxD (H i))
      let target := coord (upd.projectMean x hxD (upd.forcing x))
      let hit : par x∈tsupport (part primary) := subset_tsupport _ (inW hx).1.2.ne'
      let cover := (elected primarySlot).2.2.2 x (subWindow primarySlot (inW hx))
        (interior_subset belongs.2.2) hit
      let signs (u) (nu:u≠0) := show ∃ i,0< inner ℝ (vector i) u from by
        obtain ⟨v,nonzero,tested⟩ := native_kernel_metric_test upd hxD coord u nu
        obtain ⟨t,observed⟩ := cover v nonzero
        let k : Active := ⟨primarySlot,t⟩
        let i := name.symm k
        have mark : 0<pointColumn k v := by
          change 0<(radial primarySlot t).choose x (draw k) v
          rw [(radial primarySlot t).choose_spec.1]
          exact observed (draw k)
        have actual : 0<H i v := by
          change 0<amountAt (key i)*pointColumn (name (name.symm k)) v
          rw [name.apply_symm_apply]
          exact mul_pos (positiveMass (key i)) mark
        have orth := metricKernelProjection_orthogonal (upd.metric x) (upd.row x) ((upd.metric x).symm (H i)) v.val v.property
        change upd.metric x ((upd.metric x).symm (H i)-(upd.projectMean x hxD (H i) : S)) v=0 at orth
        rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at orth
        exact ⟨i,actual.trans_eq ((sub_eq_zero.mp orth).trans
          ((tested (upd.projectMean x hxD (H i))).trans (real_inner_comm _ _)))⟩
      let first := (info.2.2 primary).2.2.1
      letI : Nonempty (Fin m) := ⟨name.symm ⟨primarySlot,⟨first.choose,first.choose_spec⟩⟩⟩
      let aim := target-∑ i,vector i
      let z₀ := matrixExponentialMomentInverse vector aim
      let weight := fun i=>1+Real.exp (inner ℝ (vector i) z₀)
      let solved := native_exact_positive_node_weights vector signs target
      let baseline := ∑ i,weight i
      let diag := ∑ i,weight i • H i
      let recovery : upd.projectMean x hxD (diag-upd.forcing x)=0 := by
        rw [map_sub]
        apply sub_eq_zero.mpr
        apply coord.injective
        simpa only [diag,map_sum,map_smul] using solved.2.1
      let reading (v:S) (hv:v∈fiber) : diag v=upd.forcing x v :=
        sub_eq_zero.mp (upd.annihilates_of_projectMean_zero x hxD _ recovery v hv)
      let completion (v:S) : metricRowCoefficient (upd.metric x) (upd.row x) (upd.forcing x-diag) (upd.row x v)+
          diag v=upd.forcing x v := by
        have zero (q:S) (hq:q∈fiber) : (upd.forcing x-diag) q=0 :=
          sub_eq_zero.mpr (reading q hq).symm
        let identity := metricRowCoefficient_comp (upd.metric x) (upd.positive x hxD) (upd.row x) (upd.onto x hxD) _ zero
        exact eq_sub_iff_add_eq.mp (congrArg (fun f:StrongDual ℝ S=>f v) identity)
      let prices := fun (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1) (ρ:ℝ) (pos:0<ρ) (unit:ρ≤1)
          (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ) =>
        withWeights x hx d short ρ pos unit small J weight (fun _=>baseline)
          (fun i=>zero_lt_one.trans (solved.1 i)) solved.2.2
      And.intro signs (And.intro solved (And.intro reading (And.intro completion prices)))
    let exactTable := And.intro roomOpen (And.intro atOrigin exactNodes)
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (fun (s:↥participants) (t:↥(tags s.val))=>(source s t).1) (And.intro place (And.intro column (And.intro family schedule)))) tables) spectral) native) diagonal) exactTable
  And.intro (And.intro (And.intro (And.intro aggregate positions) covers) ground) actual

open scoped ENNReal in
/-- The elected owner supplies the angular field on its original guard, with the
two physical covectors and Gaussian Hessian used in its primary column. -/
theorem native_funded_room_angular_field
    (one : 1≤j) (bought : RoomBook) (spent : SpentRoom bought) :
    let history := spent.choose_spec.choose
    ∀ (mOrd NOrd : ℕ) (centers : Tg.ids→Model) (l : ↥(rg).centers),
    let i := (rg).chart l.val
    let w := (groupedWF l.val (centers i) (starts i (centers i))).1
    let V := w.observations
    let room := history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce : Model→StrongDual ℝ Fibre) (hr : ContDiffOn ℝ ∞ rawForce V),
    let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
    ∀ (x : Model) (hx : x∈V),
    let gi := picked.choose x hx
    let liftY := picked.choose_spec.choose_spec.choose x hx
    let ticket := spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
    ∀ (state : PhysicalIterationState (n:=n) (M:=M)) (low : ‖state.low ag centers terminalWidth‖≤r)
      (b₀ : ℝ) (hb : 0<b₀) (h1 : b₀≤1) (hs : 2*b₀≤ag.radius) (D₀ : SymmetricTensorSection (I:=IM) (M:=M)),
    let upd := (atUpdate state low b₀ hb h1 hs D₀).choose
    let named := fun y : Model => let foot := (ag.chart i).symm (w.point y)
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
    let test := fun y : Model => (named y).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row y)
    let cells := ticket.choose_spec.2 state low b₀ hb h1 hs D₀
    ∀ (bit : Bool) (u : Fibre) (ker : u∈(upd.row x).ker) (unit : upd.metric x u u=1),
    let sheet := cells.choose bit u ker unit
    let idx : HistIndex := ⟨gi,ticket.choose,bit⟩
    let label := sheet.choose_spec.choose
    let c := bought.choose_spec.choose_spec.choose_spec.choose idx label
    let center := bought.choose_spec.choose idx label.val
    let Z := NativeMarkSource 96 c.d
    let rawY := fun y : Model => ((liftY y,u),(test y,fderiv ℝ test y))
    let inc := fun p : Model×Z => (rawY p.1,p.2)
    let guard := (Prod.fst ⁻¹' V) ∩ (inc ⁻¹' c.guard)
    let ξ := fun p => center.chart (1,c.angle (inc p))
    let offset := fun y => c.sectionPoint (rawY y)
    let window := sheet.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let rad := prices.choose_spec.2.choose_spec.2.2.2.1.choose_spec.choose idx
    let body := HistSupport idx label.val.val c.d
    let law := HistMu idx label.val.val c.d
    ∃ «G» : NativeAngularField upd coords (fderiv ℝ upd.row) ξ (x,offset x),
      «G».guard=guard ∧ «G».right=(fun p => c.right (inc p)) ∧
      «G».left=(fun p => c.left (inc p)) ∧ «G».hessian=(fun p => c.hessian (inc p)) ∧
      ∀ y∈window.choose, ∃ hyD : y∈upd.domain, ∀ a : ℝ, 0<a → a≤rad →
        MapsTo (fun θ : Z => (y,offset y+a • θ)) body «G».guard ∧
        ∀ [law.IsAddHaarMeasure], IsCompact body →
        ∀ (weight : body→ℝ≥0), Continuous weight → ∀ (scalar : body→ℝ), Continuous scalar →
        ∀ {dim : ℕ} (frame : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim) (J : ℝ),
        ∃ P : PhysicalMeanMenu upd y hyD body, ∃ z : Fin P.count,
          P.dim=dim ∧ HEq P.coordinates frame ∧
          P.law z=(compactMaterialHaar body law).withDensity (fun θ => (weight θ : ℝ≥0∞)) ∧
          (∀ θ : body, let p := (y,offset y+a • θ.val)
            P.mark z θ=upd.complexColumnMark y (ξ p) (c.right (inc p) 0) (c.right (inc p) 1)
              (J*nativeGaussianMass (markHessianForm (c.hessian (inc p))
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)*scalar θ)) ∧
          ∀ v w : Model, P.column z (upd.stress.symm (symmetricSquareProduct Model v w)) =
            ∫ θ : body, let p := (y,offset y+a • θ.val)
              (J*nativeGaussianMass (markHessianForm (c.hessian (inc p))
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)*scalar θ)*
                (1/2:ℝ)*upd.groundEnergy y (ξ p) (c.right (inc p) 0) (c.right (inc p) 1)*(ξ p v*ξ p w)
              ∂((compactMaterialHaar body law).withDensity (fun θ => (weight θ : ℝ≥0∞))) := by
  classical
  intro history mOrd NOrd centers l i w V room rawForce hr oldData picked atUpdate x hx
    gi liftY ticket state low b₀ hb h1 hs D₀ upd named test cells bit u ker unit sheet idx label c center
    Z rawY inc guard ξ offset window prices rad body law
  obtain ⟨onD,_,_,stress,_,_,_,_,_,atX⟩ := (atUpdate state low b₀ hb h1 hs D₀).choose_spec
  have sameStress : upd.stress=jg := stress.trans oldData.2.2.2.2.2.1
  obtain ⟨si,ki,li,paid⟩ := ((atX x hx).2.2 one).2
  obtain ⟨es,ek,el,_,_,_,_,_,_,_,_,_,_,rawOn,_⟩ := paid
  subst si
  subst ki
  subst li
  have smoothRaw : ContDiffOn ℝ ∞ rawY V := (rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd
  have track : ContDiffOn ℝ ∞ inc guard :=
    (smoothRaw.comp contDiffOn_fst (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have inCell : MapsTo inc guard c.guard := fun _ hp => hp.2
  have smooth := (prices.choose_spec.2.choose_spec.2.2.1 idx label).2.1
  obtain ⟨_,_,_,_,_,_,_,_,opened,anchor,samples,_,_⟩ := sheet.choose_spec.choose_spec
  let «G» : NativeAngularField upd coords (fderiv ℝ upd.row) ξ (x,offset x) :=
    { guard := guard
      isOpen_guard := opened
      anchor := anchor
      inDomain := fun _ hp => onD hp.1
      right := fun p => c.right (inc p)
      left := fun p => c.left (inc p)
      hessian := fun p => c.hessian (inc p)
      face := center.chart.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk (smooth.2.2.2.comp track inCell))
      smoothRight := fun k => (smooth.1 k).comp track inCell
      smoothLeft := fun k => (smooth.2.1 k).comp track inCell
      smoothHessian := smooth.2.2.1.comp track inCell
      physical := fun p hp => by
        rw [sameStress]
        exact (samples p hp).2 }
  refine ⟨«G»,rfl,rfl,rfl,rfl,?_⟩
  intro y hy
  have hyD := onD (window.choose_spec.2.2.1 hy)
  refine ⟨hyD,?_⟩
  intro a ha har
  have maps : MapsTo (fun θ : Z => (y,offset y+a • θ)) body «G».guard :=
    window.choose_spec.2.2.2.2.2.1 y hy a ha har
  refine ⟨maps,?_⟩
  intro haar compact weight cw scalar cs dim frame J
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  let P := «G».fiberMenu (μ:=law) body compact y hyD (offset y) a maps weight cw scalar cs coord frame J
  let z : Fin P.count := ⟨0,one_pos⟩
  have column := «G».fiberMenu_column (μ:=law) body compact y hyD (offset y) a maps weight cw scalar cs coord frame J
  exact ⟨P,z,rfl,HEq.rfl,column.1,column.2.1,column.2.2⟩

#print axioms native_funded_room_angular_field

open scoped ENNReal in
/-- Integrate the sign purchased for this stress on the same Gaussian owner.
The physical column and its kernel projection retain that sign under the original Haar law. -/
theorem native_funded_room_signed_primary_column
    (one : 1≤j) (bought : RoomBook) (spent : SpentRoom bought) :
    let history := spent.choose_spec.choose
    ∀ (mOrd NOrd : ℕ) (centers : Tg.ids→Model) (l : ↥(rg).centers),
    let i := (rg).chart l.val
    let w := (groupedWF l.val (centers i) (starts i (centers i))).1
    let V := w.observations
    let room := history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce : Model→StrongDual ℝ Fibre) (hr : ContDiffOn ℝ ∞ rawForce V),
    let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
    ∀ (x : Model) (hx : x∈V),
    let gi := picked.choose x hx
    let liftY := picked.choose_spec.choose_spec.choose x hx
    let ticket := spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
    ∀ (state : PhysicalIterationState (n:=n) (M:=M)) (low : ‖state.low ag centers terminalWidth‖≤r)
      (b₀ : ℝ) (hb : 0<b₀) (h1 : b₀≤1) (hs : 2*b₀≤ag.radius) (D₀ : SymmetricTensorSection (I:=IM) (M:=M)),
    let upd := (atUpdate state low b₀ hb h1 hs D₀).choose
    let named := fun y : Model => let foot := (ag.chart i).symm (w.point y)
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
    let test := fun y : Model => (named y).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row y)
    let cells := ticket.choose_spec.2 state low b₀ hb h1 hs D₀
    ∀ (bit : Bool) (u : Fibre) (ker : u∈(upd.row x).ker) (unit : upd.metric x u u=1),
    let sheet := cells.choose bit u ker unit
    let idx : HistIndex := ⟨gi,ticket.choose,bit⟩
    let label := sheet.choose_spec.choose
    let c := bought.choose_spec.choose_spec.choose_spec.choose idx label
    let center := bought.choose_spec.choose idx label.val
    let Z := NativeMarkSource 96 c.d
    let rawY := fun y : Model => ((liftY y,u),(test y,fderiv ℝ test y))
    let inc := fun p : Model×Z => (rawY p.1,p.2)
    let guard := (Prod.fst ⁻¹' V) ∩ (inc ⁻¹' c.guard)
    let ξ := fun p => center.chart (1,c.angle (inc p))
    let offset := fun y => c.sectionPoint (rawY y)
    let window := sheet.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let rad := prices.choose_spec.2.choose_spec.2.2.2.1.choose_spec.choose idx
    let body := HistSupport idx label.val.val c.d
    let law := HistMu idx label.val.val c.d
    ∀ y∈window.choose, ∀ a : ℝ, 0<a → a≤rad →
    ∀ [law.IsAddHaarMeasure], IsCompact body → 0<law body →
    ∀ {dim : ℕ} (coordinates : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim),
    ∃ hyD : y∈upd.domain, ∃ P : PhysicalMeanMenu upd y hyD body, ∃ z : Fin P.count,
      P.dim=dim ∧ HEq P.coordinates coordinates ∧ P.law z=compactMaterialHaar body law ∧
      (∀ θ : body, let q := (y,offset y+a • θ.val)
        P.mark z θ=upd.complexColumnMark y (ξ q) (c.right (inc q) 0) (c.right (inc q) 1)
          (nativeGaussianMass (markHessianForm (c.hessian (inc q))
            (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      ∀ (v : Fibre), v∈(upd.row y).ker → ‖v-sheet.choose.val.2‖<rad →
        0<HistSign idx*P.column z v ∧ 0<HistSign idx*upd.metric y (upd.projectMean y hyD (P.column z)) v := by
  classical
  intro history mOrd NOrd centers l i w V room rawForce hr oldData picked atUpdate x hx
    gi liftY ticket state low b₀ hb h1 hs D₀ upd named test cells bit u ker unit sheet idx label c center
    Z rawY inc guard ξ offset window prices rad body law y hy a ha har haar compact positive dim coordinates
  have chosen := native_funded_room_angular_field
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    (one:=one) (bought:=bought) (spent:=spent)
    (mOrd:=mOrd) (NOrd:=NOrd) (centers:=centers) (l:=l) (rawForce:=rawForce) (hr:=hr)
    (x:=x) (hx:=hx) (state:=state) (low:=low) (b₀:=b₀) (hb:=hb) (h1:=h1) (hs:=hs)
    (D₀:=D₀) (bit:=bit) (u:=u) (ker:=ker) (unit:=unit)
  obtain ⟨«G»,gGuard,right,_,hessian,atOwner⟩ := chosen
  obtain ⟨hyD,atWidth⟩ := atOwner y hy
  obtain ⟨maps,menu⟩ := atWidth a ha har
  obtain ⟨P,z,hdim,hcoords,lawEq,markEq,_⟩ := menu compact (fun _ => (1:ℝ≥0)) continuous_const
    (fun _ => (1:ℝ)) continuous_const coordinates 1
  have sameLaw : P.law z=compactMaterialHaar body law := by simpa using lawEq
  simp only [one_mul,mul_one] at markEq
  refine ⟨hyD,P,z,hdim,hcoords,sameLaw,markEq,?_⟩
  intro v hv close
  let H := P.column z
  let sign := HistSign idx
  let f := fun θ : body => sign*upd.primaryIntegrand y (P.mark z θ) v
  have sameStress : upd.stress=jg :=
    (atUpdate state low b₀ hb h1 hs D₀).choose_spec.2.2.2.1.trans oldData.2.2.2.2.2.1
  have radiusPos : 0<rad := (prices.choose_spec.2.choose_spec.2.2.2.1.choose_spec.choose_spec.1 idx).1
  have strict (θ : body) : 0<f θ := by
    let q := (y,offset y+a • θ.val)
    have onGuard : q∈«G».guard := maps θ.property
    have energy := native_angular_ground_energy_pos upd «G» q onGuard
    rw [right] at energy
    have gaussian := nativeGaussianMass_pos _ («G».damping_definite (EuclideanSpace.equiv (Fin n) ℝ) onGuard)
    rw [hessian] at gaussian
    have observed : 0<sign*mixedStressCovector upd.stress (ξ q) (ξ q) v := by
      rw [sameStress]
      exact radiusPos.trans (window.choose_spec.2.2.2.2.2.2 y hy v close a ha.le har θ.val θ.property)
    dsimp only [f]
    rw [markEq θ,upd.complexColumnMark_value,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact (mul_pos (mul_pos (mul_pos gaussian (by norm_num : 0<(1/2:ℝ))) energy) observed).trans_eq (by ring)
  have mass : 0<P.law z univ := by
    rw [sameLaw]
    have m := congrArg (fun ν : Measure Z => ν univ) (compactMaterialHaar_spec body law compact).2
    have e : (compactMaterialHaar body law) univ=law body := by
      simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using m
    rw [e]
    exact positive
  have full : Function.support f=univ := by
    ext θ
    simp [Function.mem_support,(strict θ).ne']
  have fi : Integrable f (P.law z) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (P.integrable z)).const_mul sign
  have integrated := (integral_pos_iff_support_of_nonneg (fun θ => (strict θ).le) fi).mpr
    (by rw [full]; exact mass)
  have actual : 0<sign*H v := by
    change 0<sign*((∫ θ, upd.primaryIntegrand y (P.mark z θ) ∂P.law z) v)
    rw [ContinuousLinearMap.integral_apply (P.integrable z),←integral_const_mul]
    exact integrated
  have orthogonal := metricKernelProjection_orthogonal (upd.metric y) (upd.row y) ((upd.metric y).symm H) v hv
  change upd.metric y ((upd.metric y).symm H-(upd.projectMean y hyD H : Fibre)) v=0 at orthogonal
  rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at orthogonal
  exact ⟨actual,(sub_eq_zero.mp orthogonal) ▸ actual⟩

#print axioms native_funded_room_signed_primary_column

/-- Positive intensities for the same elected angular nodes recover the prescribed
kernel mean and price their genuine finite integer velocity table. -/
abbrev native_funded_room_exact_spectral_weights
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let Tile := fun i:Tg.ids => ↥(I i)
  let E₀ := fun (i:Tg.ids) (l:Tile i) => HistEnergy (⟨i,l,false⟩:HistIndex)
  let cn := fun i (l:Tile i) => (regNom i).continuousOn.mono ((subK i l).trans (Tg.K_subset_smoothDomain i))
  let cd := fun i (l:Tile i) => (regFast i).mono ((subK i l).trans (Tg.K_subset_smoothDomain i))
  let actualE (i:Tg.ids) (l:Tile i) :=
    let c := (Tg.center i:M)
    let foot := fun k:↥(W i l) => (extChartAt IM c).symm k.val.1
    let target (k:↥(W i l)) := Tg.K_target i k.val (subK i l k.property)
    let source (k:↥(W i l)) := (extChartAt IM c).map_target (target k)
    let cont : Continuous foot := continuous_iff_continuousAt.mpr fun k =>
      ((continuousOn_extChartAt_symm (I:=IM) c).continuousAt
        ((isOpen_extChartAt_target (I:=IM) c).mem_nhds (target k))).comp
        (continuous_fst.comp continuous_subtype_val).continuousAt
    native_original_chart_energy_on (b:=coords) (g:=g) (material:=jg) c foot cont source
  let templates := fun i (l:Tile i) => native_paired_templates_of_same_book Tile jg gm coords W nom HistFast E₀ μ L
    i l (cW i l) (cn i l) (cd i l) (actualE i l).1 (actualE i l).2.1 (actualE i l).2.2 bought
  let count := fun i (l:Tile i) =>
    let coverAt := (templates i l).choose_spec.choose_spec.2
    ∑ s : ↥coverAt.choose,(coverAt.choose_spec.choose s).card
  let total := ∑ i:Tg.ids,∑ l:Tile i,count i l
  let raw := native_spent_room_raw_parameters
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared one bought spent
  let history := spent.choose_spec.choose
  fun (mOrd requestedN:ℕ) =>
  let NOrd := max 2 (max requestedN total)
  fun (centers:Tg.ids→Model) (l:↥(rg).centers) =>
  let i := (rg).chart l.val
  let w := (groupedWF l.val (centers i) (starts i (centers i))).1
  let V := w.observations
  let room := history.choose_spec.2.2 mOrd NOrd centers l
  fun (rawForce:Model→StrongDual ℝ Fibre) (hr:ContDiffOn ℝ ∞ rawForce V) =>
  let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
  let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
  let reg := raw mOrd NOrd centers l rawForce hr 0 (le_max_left 2 _) ∅ isCompact_empty (empty_subset V)
  fun (x:Model) (hx:x∈V) =>
  let gi := picked.choose x hx
  let liftY := picked.choose_spec.choose_spec.choose x hx
  let ticket := spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
  let tile := ticket.choose
  let within : count gi tile ≤ NOrd := by
    have localBound := Finset.single_le_sum (s:=Finset.univ) (f:=count gi)
      (fun l _ => Nat.zero_le _) (Finset.mem_univ tile)
    have globalBound := Finset.single_le_sum (s:=Finset.univ) (f:=fun i:Tg.ids => ∑ l:Tile i,count i l)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ gi)
    exact ((localBound.trans globalBound).trans (le_max_right requestedN total)).trans (le_max_right 2 _)
  fun (state:PhysicalIterationState (n:=n) (M:=M)) (low:‖state.low ag centers terminalWidth‖≤r)
      (b₀:ℝ) (hb:0<b₀) (h1:b₀≤1) (hs:2*b₀≤ag.radius) (D₀:SymmetricTensorSection (I:=IM) (M:=M)) =>
  let atState := atUpdate state low b₀ hb h1 hs D₀
  let upd := atState.choose
  let named := fun y:Model => let foot := (ag.chart i).symm (w.point y)
    CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
      names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
  let test := fun y:Model => (named y).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row y)
  let recorded := reg.choose_spec.2 x hx state low b₀ hb h1 hs D₀
  let atPoint := ((atState.choose_spec.2.2.2.2.2.2.2.2.2 x hx).2.2 one).2
  let jet : ∀ y∈V,Surjective (test y) ∧
      (∀ v,upd.row y v=(named y).symm (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=(named y).symm (fderiv ℝ test y h v) := by
    obtain ⟨si,ki,li,es,ek,el,_,_,_,_,_,_,_,_,_,_,_,whole⟩ := atPoint
    subst si
    subst ki
    subst li
    exact whole
  let openV : IsOpen V := by
    have domEq : V=(room.choose_spec.2.2 rawForce hr).choose.domain :=
      Set.Subset.antisymm oldData.2.2.1 oldData.2.2.2.1
    rw [domEq]
    exact (room.choose_spec.2.2 rawForce hr).choose.openDomain
  let sameStress := atState.choose_spec.2.2.2.1.trans oldData.2.2.2.2.2.1
  let paid := native_prepaid_template_columns Tile jg gm gmPos coords W nom HistFast E₀ μ L
    gi tile (cW gi tile) (cn gi tile) (cd gi tile) (actualE gi tile).1 (actualE gi tile).2.1 (actualE gi tile).2.2
    bought upd V openV atState.choose_spec.1 liftY test recorded.1 (fun y hy=>(jet y hy).1)
    (fun y hy=>⟨(named y).symm.toContinuousLinearEquiv,(jet y hy).2.1,(jet y hy).2.2⟩)
    sameStress haar compactBody mass x hx recorded.2.1
  fun a ha har {dim} (coordinates:(upd.row x).ker≃L[ℝ]CriticalEmbedding.E dim) =>
    let fixed := paid a ha har coordinates
    let ground := fixed.1
    let data := ground.1
    let augmented := data.1
    let pickedColumns := augmented.1
    let supported := And.intro (pickedColumns.1.trans within) (And.intro pickedColumns.2.1
      (And.intro (pickedColumns.2.2.1.trans within) pickedColumns.2.2.2))
    let normal := fun (entry : ℝ)
        (stage : native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entry)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
          (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)) =>
      let smoothNow := physicalComparison_contMDiff ag terminalWidth αt mOrd b₀ Fout state.position
        stage.2.2.2.1 state.smooth D₀
      let chart := nativeChart_mem_maximalAtlas (ag.smoothChart i) (centers i) terminalWidth
      augmented.2 (fun z hz => ((smoothNow.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas chart
        (upd.inside (atState.choose_spec.1 hz)))).contDiffAt).of_le (by simp))
    let chart := nativeChart_mem_maximalAtlas (ag.smoothChart i) (centers i) terminalWidth
    let paidDraw := fixed.2 chart
    let received := paidDraw.1
    let ticket := received.1
    let purchased := ticket.1
    let actual := purchased.1
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro supported normal) data.2) ground.2) actual.1) actual.2) purchased.2) ticket.2) received.2) paidDraw.2

#print axioms native_funded_room_exact_spectral_weights

/-- The original separated nodes give a quantitative finite mean error on the
whole purchased angular tube, with the corresponding bound on the physical kernel. -/
abbrev native_funded_room_spectral_diagonal_error
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_exact_spectral_weights
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_spectral_diagonal_error

/-- The original spectrally chosen positions and the paid intensities form the two
integer velocity operators on the same early finite register. -/
abbrev native_funded_room_ground_velocity_table
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spectral_diagonal_error
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_ground_velocity_table

/-- Each funded label admits a spectrally separated point of the original
angular law. Its fixed position and sampled profiles use that same point. -/
abbrev native_funded_room_spectral_ground_material
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_ground_velocity_table
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_spectral_ground_material

/-- Each actual placed quadrature site carries its normalized sampled Gaussian
profiles at every finite order, with one price across the paid finite labels. -/
abbrev native_funded_room_sampled_ground_material
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spectral_ground_material
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_sampled_ground_material

/-- The real and imaginary fields of the selected ground material are global
smooth positions on the original manifold, with their source and observer jets. -/
abbrev native_funded_room_fixed_ground_positions
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_sampled_ground_material
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_fixed_ground_positions

/-- On one buffered ball, the growing real and imaginary ground menus integrate
to the original supported columns on their complete selected angular bodies. -/
abbrev native_funded_room_ground_primary
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_fixed_ground_positions
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_ground_primary

/-- Over the supported sites on the common spatial neighborhood, use the actual
pushed-forward laws and original columns in a physical mean cover. -/
abbrev native_funded_room_physical_mean_cover
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_ground_primary
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_physical_mean_cover

/-- The supported angular forcing and its normal-frame position share the original
update, the same neighborhood and the same complete covector decomposition. -/
abbrev native_funded_room_supported_normal_position
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_physical_mean_cover
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_supported_normal_position

/-- One baseline and one neighborhood realize every supported named intensity by
a smooth positive square root and recover the full forcing on the moving kernel. -/
abbrev native_funded_room_positive_supported_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_supported_normal_position
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_positive_supported_forcing

/-- Sum all original supported sites on one common neighborhood. -/
abbrev native_funded_room_supported_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_positive_supported_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 (And.intro data.2.1 (And.intro data.2.2.1 data.2.2.2.1))

#print axioms native_funded_room_supported_forcing

/-- The normalized mask of the elected site reads the forcing on the moving kernel. -/
abbrev native_funded_room_spatial_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_supported_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 data.2.1

#print axioms native_funded_room_spatial_forcing

/-- After fixing the update, a common baseline gives all original labelled intensities
on the spatial forcing window a uniform positive lower bound. -/
abbrev native_funded_room_positive_spatial_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spatial_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    let spatial := data.2.2.1
    let forcing := data.2.2.2.2
    let positive := native_positive_spatial_intensity_near spatial.choose_spec.1 spatial.choose_spec.2.1
      (fun t C => (forcing.1 t).2.2 C)
      (fun t z => by
        change 0 < (1 : ℝ)^2 * Real.exp _
        simp only [one_pow, one_mul, Real.exp_pos])
      forcing.2
    And.intro data positive

#print axioms native_funded_room_positive_spatial_forcing

/-- On an open neighborhood of the observation the same tags and measures give
smooth columns and a common positive radius in their moving kernel coordinates. -/
abbrev native_funded_room_spatial_physical_menu
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spatial_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 (And.intro data.2.1 data.2.2.1)

#print axioms native_funded_room_spatial_physical_menu

/-- Read the common-source menu and its perturbation bound at the selected observation. -/
abbrev native_funded_room_prepaid_physical_menu
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spatial_physical_menu
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 data.2.1

#print axioms native_funded_room_prepaid_physical_menu

/-- The perturbation margin and the original Haar columns of the same finite menu. -/
abbrev native_funded_room_prepaid_positive_span
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_prepaid_physical_menu
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 (And.intro data.2.1 (And.intro data.2.2.1 data.2.2.2.1))

#print axioms native_funded_room_prepaid_positive_span

end PhysicalRoomMenus

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (jg : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation:max "coreCols" Bg:arg =>
  (fun (l : OldLine n) (s₀ : M × ℝ) => energyColumnOperator (Bg s₀ l))

variable {GReg GLab GDon GCopy GS GF : Type*} [Fintype GLab] [Fintype GDon] [Fintype GCopy]
  [NormedAddCommGroup GS] [InnerProductSpace ℝ GS] [FiniteDimensional ℝ GS]
  [NormedAddCommGroup GF] [InnerProductSpace ℝ GF] [FiniteDimensional ℝ GF]
  {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}
local notation "GBChart" => Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ
local notation:max "GBaccepted" T:arg i:arg pr:arg G₀:arg a:arg =>
  nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i pr G₀ a
local notation:max "GBunits" B₁:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B₁
local notation:max "earlyRead" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) jg mk nm fr hx

include b rawSmooth hh in
/-- Elect the grouped cells and realize their funded history with the physical cutoff
estimate on its installed terminal map. -/
theorem native_grouped_cell_book_and_funded_history_with_entrance
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : sampleRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f Tg)
    (primal : Tg.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈Tg.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε Tg i a ha (primal i))
    (baseRows : Finset M) (centG : M → «D».atlas.centers)
    (anchors : ∀ i:Tg.ids, i.val.1∈baseRows ∧ Tg.center i=centG i.val.1 ∧ H₀.anchor i=i.val.1)
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name
        (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n)))
        (paidSiteColor (n:=n))) ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (debits : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm) (saveNormal : Bool := false) :
    let gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre := by
      letI : CompleteSpace Fibre := FiniteDimensional.complete ℝ Fibre
      exact (InnerProductSpace.toDual ℝ Fibre).toContinuousLinearEquiv
    let coords : Module.Basis (Fin n) ℝ Model := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let μ : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Measure (NativeMarkSource 96 d) :=
      fun _ _ _ d => volume
    let L : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Set (NativeMarkSource 96 d) :=
      fun _ _ _ d => Metric.closedBall (0 : NativeMarkSource 96 d) 1
    (∀ v:Fibre,v≠0 → 0<gm v v) ∧
      Module.finrank ℝ Fibre=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model ∧
      qFrame<Module.finrank ℝ Fibre ∧
      (∀ i s z d,0<(μ i s z d) (L i s z d)) ∧
    ∃ Lbook aBook rBase : ℝ, 0<Lbook ∧
    ∃ (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
      (lowBook : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase),
    (∀ i j:Tg.ids, i.val.1=j.val.1 → (Tg.center i:M)=(Tg.center j:M)) ∧
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (Equatorial.nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((SliceCoordinates.sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball (0 : GBChart) r ∧
          let groupRead := fun (i : Tg.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (Tg.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈Tg.K i → GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈Tg.K i ∧ Tg.decode i a=mk ∧
            GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          ∃ nom : Tg.ids → CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame,
          let fast := fun (i : Tg.ids) (key : CoreMark) =>
            let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘
              (extChartAt IM (Tg.center i:M)).symm) key.1
            (fderiv ℝ (nom i) key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
          ∃ (regOpen : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
            (ontoNom : ∀ i a,a∈Tg.K i → Surjective (nom i a)),
          (∀ i a (ha : a∈Tg.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
            nom i a = earlyRead B₁ sp p (Tg.decode i a) (ord i)
              (frame i (Tg.decode i a).1) ((extChartAt IM (Tg.center i:M)).map_target ha.2)) ∧
          (∀ i,ContinuousOn (fast i) (Tg.smoothDomain i)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ refImm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ refImm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ refImm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=refImm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              refImm q₀ p sign order r₁ κ cap ∧
            ∀ (i : Tg.ids) (key : CoreMark) (hk : key∈Tg.K i)
              (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
              (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre),nom i key σ=0 →
              let mk := Tg.decode i key
              let t := (originalChartTensorEquiv jg (Tg.K_point i key hk).1).symm σ
              stressMetricForm g mk.1 t t=1 →
              InstalledCubicSuccess jg gm coords (nom i key) (fast i key) σ sign) ∧
          ∃ (I : ∀ i,Finset (↥(Tg.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
            (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆Tg.K i),
            (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
              ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (Tg.center i:M)).symm) ∧
            (∀ i k,k∈Tg.K i → ∃ l,k∈W i l) ∧
            let P := Σ i : Tg.ids, (↥(I i)×Bool)
            let K := fun p : P => W p.1 p.2.1
            let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
            let energy := fun (p:P) (z:(↥(K p))×Fibre) =>
              let h := sub p.1 p.2.1 z.1.property
              let tensorAt := (originalChartTensorEquiv jg (Tg.K_point p.1 z.1.val h).1).symm z.2
              stressMetricForm g (Tg.decode p.1 z.1.val).1 tensorAt tensorAt
            ∃ bought : NativeSignedUnitCellBook jg gm coords K (fun p => nom p.1) (fun p => fast p.1) energy sg
              (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d),
            let radii := bought.choose_spec.choose_spec.choose_spec.choose_spec
            let ρCell := radii.choose
            let deltaTicket := radii.choose_spec.2
            let δCell := deltaTicket.choose
            let hρ := radii.choose_spec.1
            let hδ := deltaTicket.choose_spec.1
            let regNom := fun i => (regOpen i).mono (Tg.K_subset_smoothDomain i)
            let j := max 1 requestedJ
            let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
            let Kname := nomTicket.choose
            let ζ := min ρCell δCell
            let ηRow := ζ/16
            let limitE := ζ/(8*(Kname+1))
            let hηRow : 0<ηRow := div_pos (lt_min hρ hδ) (by norm_num)
            let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
              (M:=M) («ι»:=Tg.ids) (q:=qFrame) jg Tg.K Tg.compactK nom
              (fun i => (regNom i).continuousOn) ontoNom
            let αCore := purchased.choose
            let kp := purchased.choose_spec.2
            let κ := kp.choose
            let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne lowBook (by norm_num) hηRow
            let r := atLow.choose
            let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) jg‖))
            ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧ radius≤r ∧
            ∀ guard : ℝ,∀ hg : 0<guard,guard≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
            ∃ blocks : PhysicalTransferBlocks ag,
              (ObservedQuarticBlockPrices blocks comparison velocity ∧ ∀ r,
                CorrectionSourceObservation ag (blocks.block r)
                  (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
            ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g ag mc ∧
            ∀ request : ℕ→ℝ,∀ req : ∀ k,0<request k,
            let analytic := weightInitialAllowance request mc
            let hα := weightInitialAllowance_pos req mcPos
            let gradeHigh := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
            ∃ UG : PrefixChartCollars ag bCount,
            ∃ RG : FundedPolarChartCover ag UG (referencePolarPatch f),
            ∃ charge : ℝ,∃ posCharge : 0<charge,
            let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
            let roomTable := fun l : ↥RG.centers => terminalFourierChartData (Tread B₁ sp p zeroTime) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomDebit := fun l : ↥RG.centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomMaterialAt := fun l : ↥RG.centers => funded_original_room_material
              (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B₁) (spray:=sp) (q:=p)
              (atlas:=ag) (U:=UG) (rooms:=RG) (rawSmooth:=rawSmooth) (charge:=charge) l.val hn hz posCharge
            let shapePay := CriticalEmbedding.Installation.TerminalSampledShape.funded_dependent_room_shape_readings
              (Donor:=Fin bCount) (Copy:=Fin 2) roomTable roomDebit (fun l=>(roomMaterialAt l).choose)
              j qFrame tol gain gainTol (lt_min (half_pos kp.choose_spec.1) (div_pos hηRow (by positivity))) hGain
            ∃ minimum : ℝ,1≤minimum ∧ ∀ held : ℝ,minimum≤held →
            let radialTicket := native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) (max 1 j)
              padM compactPad inChartPad seenPad (innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight).pulsePhase
              ((contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)) weight fields.1 (fun k x => (fields.2.1 k x).2)
            let qRad := radialTicket.choose
            let rRad := radialTicket.choose_spec.2.choose
            let limitTau := limitE/(qRad+1)
            ∃ ax : ℝ,0<ax ∧ ∃ initialPrice : ℝ,2≤ initialPrice ∧ ∃ B₀ low : ℝ,∃ hl : 0<low,
            ∃ stages : ℝ,0<stages ∧ ∃ col : ℝ,0<col ∧ ∃ fund : ℝ,0<fund ∧
            ∃ hist : Tg.ids→HistoryPrices,∃ fees : Tg.ids→FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
            ∃ τ : ℝ,τ∈Ioc 0 1 ∧ τ≤limitTau ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
            ∃ maxA : ℝ,0<maxA ∧ ∃ price : ℝ,0<price ∧
            NativeFundedRoomJetPurchase (I:=↥RG.centers) saveNormal fun fullPrice =>
            ∀ A : ℝ,A∈Ioo 0 maxA → ∃ η : ℝ,η∈Ioc 0 (1/4) ∧ ∃ u : M→Amb,
            let rat := fun k : Fin bCount => prefixRatio t k.castSucc
            let rp₀ := prefixRatio t (Fin.last bCount)
            let rt₀ := totalRatio τ t
            let H := Hdebit ε rat rp₀ rt₀ held
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family (n:=n) A) A price η u,
            ∃ sg₀ : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
              pl.smooth hh pl.immersive pl.door RG names,
            let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG)
              (sg:=sg₀) (names:=names) chartDesc ord frame frameOn refSmooth refImm
            ∀ ceiling : ℝ,0<ceiling → ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤ceiling ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤rRad ∧
            ∃ (widths : Fin bCount→Installation.FiniteInstallationFamily.Scale) (pulse e : Installation.FiniteInstallationFamily.Scale),
            (pulse:ℝ)≤base ∧ (e:ℝ)≤capU.choose ∧ (e:ℝ)≤limitE ∧
            let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
            let cols₀ := actualGraphColumns data₀ f u physicalHeight s pl.immersive pl.door weak member₄
            let bank₀ := criticalHistoryColumns «D» h₇ cols₀
            let initial₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
            let entryD := installedQuarticAmplitude ag blocks analytic guard hg
            let run₀ := realize (n:=n) data₀ cols₀ (referenceGraph u physicalHeight s) widths
              (fun k => A*rat k) pulse (A*rp₀)
            NativePrefixPayment UG data₀ bank₀ initial₀ (blocks.block 0).grade t τ (entryD/4) A base widths pulse e ∧
            ∃ dsGap : ∀ k≤bCount,ProjectionDoor (n:=n) (run₀ k).F (run₀ (k+1)).F,
            ∃ oldCap : ℝ,oldCap≤τ^2*(entryD/4)/((bCount:ℝ)+2) ∧
            ∃ starts : Tg.ids→Model→Window (Register n) (Endpoint.InvoicePrimitives.physicalTerminalLabels H)
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entryD)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p)
              (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
              (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
            native_funded_room_history_spent
              (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG) (sg:=sg₀) (jg:=jg)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (ratios:=rat) (rp:=rp₀) (rt:=rt₀)
              (strength:=held) (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=oldCap) (τ:=τ)
              (subK:=sub) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
              (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
              (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad)
              (high:=fun m₀ N₀ => (atLow.choose_spec.2.2 m₀ N₀).choose) bought fullPrice) ∧
            NativeInstalledEndpointData (atlas:=ag) (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p)
              (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
              (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg
              gradeHigh L₀ α₀ := by
  classical
  intro gm coords μ L
  have gmPos (v : Fibre) (hv : v≠0) : 0<gm v v := by
    change 0< inner ℝ v v
    exact real_inner_self_pos.mpr hv
  have fiberCount : Module.finrank ℝ Fibre=qFrame+n :=
    (jg.trans (NativeStress.coordinateEquiv coords).toLinearEquiv).finrank_eq.trans
      (native_euclidean_packet_stress_dim («D»:=«D») names).2
  have dim : Module.finrank ℝ Fibre=
      Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model := by
    simpa only [finrank_euclideanSpace_fin] using fiberCount
  have strictDim : qFrame<Module.finrank ℝ Fibre := by
    rw [fiberCount]
    omega
  have haar : ∀ i s z d,(μ i s z d).IsAddHaarMeasure := fun _ _ _ _ => inferInstance
  have hL : ∀ i s z d,IsCompact (L i s z d) := fun _ _ _ _ => isCompact_closedBall _ _
  have mass : ∀ i s z d,0<(μ i s z d) (L i s z d) := by
    intro i sg z d
    change 0 < (volume : Measure (NativeMarkSource 96 d))
      (Metric.closedBall (0 : NativeMarkSource 96 d) 1)
    exact Metric.measure_closedBall_pos (volume : Measure (NativeMarkSource 96 d))
      (0 : NativeMarkSource 96 d) zero_lt_one
  refine ⟨gmPos,dim,strictDim,mass,?_⟩
  obtain ⟨Lbook,aBook,rBase,hLbook,haBook,hrBase,hrOne,lowBook⟩ :=
    CriticalEmbedding.Convergence.exists_prepaid_physicalComparison_low_jets g ag (1/2)
  have sharedCenter (i j : Tg.ids) (h : i.val.1=j.val.1) : (Tg.center i:M)=(Tg.center j:M) :=
    congrArg (fun c:«D».atlas.centers => (c:M)) (((anchors i).2.1).trans
      ((congrArg centG h).trans ((anchors j).2.1).symm))
  refine ⟨Lbook,aBook,rBase,hLbook,haBook,hrBase,hrOne,lowBook,sharedCenter,?_⟩
  have inAnchor (i : Tg.ids) (k : Rnormal) :
      ContMDiffOn IM 𝓘(ℝ,Amb) ∞
        (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
        (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)) := by
    rw [(anchors i).2.2]
    exact frameOn i k
  obtain ⟨ep₀,V₀,B₁,openV,slab,regB,normB,isIso₀,sp,Bg,O,openO,band,sameB,regBg,
      unitBg,normalBg,hΩ,equiv₀,dec,r₀,posR,pick⟩ :=
    native_grouped_nominal_with_frozen_success (GReg:=GReg) (GLab:=GLab) (GDon:=GDon)
      (GCopy:=GCopy) (GS:=GS) (GF:=GF) (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁)
      (d₁:=d₁) (p₁:=p₁) (jg:=jg) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      Tg H₀ primal terms ord frame inAnchor refSmooth refImm hsf hds solved program
  refine ⟨ep₀,V₀,B₁,openV,slab,regB,normB,isIso₀,sp,Bg,O,openO,band,sameB,regBg,
    unitBg,normalBg,hΩ,equiv₀,dec,r₀,posR,?_⟩
  intro extra ae Wp openWp origin
  obtain ⟨q₀,hq₀,p,hp,eligible,pSmall,accepted,covered,nom,regOpen,ontoNom,readOpen,
      fastCont,rotated,fourRot,energy₀,reads₀,pairReg,shelter,signed,orderAt⟩ :=
    pick extra ae Wp openWp origin
  refine ⟨q₀,hq₀,p,hp,eligible,pSmall,accepted,covered,nom,?_⟩
  intro fast
  refine ⟨regOpen,ontoNom,readOpen,fastCont,rotated,fourRot,energy₀,reads₀,
    pairReg,shelter,signed,?_⟩
  intro order
  obtain ⟨r₁,κ₁,cap₁,hr₁,hκ₁,hcap₁,bySign,menu⟩ := orderAt order
  refine ⟨r₁,κ₁,cap₁,hr₁,hκ₁,hcap₁,bySign,?_⟩
  obtain ⟨ids,patch,baseAt,subsetAt,geometry,cover,bought⟩ :=
    menu gm gmPos coords dim μ haar L hL
  refine ⟨ids,patch,baseAt,subsetAt,geometry,cover,?_⟩
  intro P K signAt energyAt
  refine ⟨bought,?_⟩
  intro radii ρCell deltaTicket δCell hρ hδ regNom
  have readK (i : Tg.ids) (key : CoreMark) (hk : key∈Tg.K i) :=
    readOpen i key (Tg.K_subset_smoothDomain i hk) (Tg.K_pulse i key hk)
  have hStrictE : Module.finrank ℝ (CriticalEmbedding.E qFrame)<Module.finrank ℝ Fibre := by
    simpa only [finrank_euclideanSpace_fin] using strictDim
  simp only [native_funded_room_history_spent_iff (Tg:=Tg) (jg:=jg) (nom:=nom)
    (I:=ids) (W:=patch) (subK:=subsetAt) (bought:=bought) (shared:=sharedCenter)
    (covered:=cover) (gmPos:=gmPos) (one:=le_max_left 1 requestedJ) (strict:=hStrictE)]
  exact native_funded_rooms_from_tight_history (Tg:=Tg) (ag:=ag) (material:=jg)
    (b:=b) (seed:=seed) (names:=names) (B:=B₁) (spray:=sp) (q:=p)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    chartDesc sectors ord frame frameOn refSmooth refImm nom regNom ontoNom readK regOpen readOpen
    padM compactPad inChartPad seenPad Lbook aBook rBase haBook hrBase hrOne lowBook
    ρCell δCell hρ hδ requestedJ gain gainTol hGain unitCut regular ranged hsf hds hd outer layer
    (@firsts) hn hz solved debits saveNormal

#print axioms native_grouped_cell_book_and_funded_history_with_entrance

include b rawSmooth hh in
/-- Purchase the first correction order before the transfer blocks and their installation
are selected. The resulting endpoint data use the grade of `first_quartic_at_preordered`. -/
abbrev native_grouped_cell_book_and_funded_history_for_quartic
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : sampleRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f Tg)
    (primal : Tg.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈Tg.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε Tg i a ha (primal i))
    (baseRows : Finset M) (centG : M → «D».atlas.centers)
    (anchors : ∀ i:Tg.ids, i.val.1∈baseRows ∧ Tg.center i=centG i.val.1 ∧ H₀.anchor i=i.val.1)
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name
        (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n)))
        (paidSiteColor (n:=n))) ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (debits : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm) (saveNormal : Bool := false) :=
  native_grouped_cell_book_and_funded_history_with_entrance
    (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm)
    (Tg:=Tg) (ag:=ag) (jg:=jg) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=primal) (terms:=terms) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=chartDesc) (sectors:=sectors) (ord:=ord) (frame:=frame) (frameOn:=frameOn)
    (padM:=padM) (compactPad:=compactPad) (inChartPad:=inChartPad) (seenPad:=seenPad)
    (requestedJ:=max requestedJ (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1))
    (gain:=gain) (gainTol:=gainTol) (hGain:=hGain) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd)
    (outer:=outer) (layer:=layer) (firsts:=(@firsts)) (hn:=hn) (hz:=hz) (solved:=solved)
    (debits:=debits) (program:=program) (saveNormal:=saveNormal)

#print axioms native_grouped_cell_book_and_funded_history_for_quartic


/-- Transport a pointwise projection through the original order of purchases. -/
private theorem native_project_funded_forall {α : Sort*} {P Q : α→Prop}
    (project : ∀ a, P a→Q a) : (∀ a, P a)→∀ a, Q a := fun old a => project a (old a)

/-- Carry an unchanged condition without comparing the two remaining
histories. The next projection acts only on their tails. -/
private theorem native_project_funded_tail {fixed P Q : Prop}
    (project : P → Q) : fixed ∧ P → fixed ∧ Q :=
  fun h => ⟨h.1,project h.2⟩

/-- Keep the prices from the observed block and continue with the
remaining purchases for that same block. -/
private theorem native_project_funded_prices {observed source price P Q : Prop}
    (read : observed → price) (project : P → Q) :
    (observed ∧ source) ∧ P → price ∧ Q :=
  fun h => ⟨read h.1.1,project h.2⟩

include b rawSmooth hh in
/-- Retain the original grouped history and stage data of the same elected installation. -/
theorem native_grouped_cell_book_and_funded_history
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : sampleRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f Tg)
    (primal : Tg.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈Tg.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε Tg i a ha (primal i))
    (baseRows : Finset M) (centG : M → «D».atlas.centers)
    (anchors : ∀ i:Tg.ids, i.val.1∈baseRows ∧ Tg.center i=centG i.val.1 ∧ H₀.anchor i=i.val.1)
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name
        (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n)))
        (paidSiteColor (n:=n))) ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (debits : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm) :
    let gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre := by
      letI : CompleteSpace Fibre := FiniteDimensional.complete ℝ Fibre
      exact (InnerProductSpace.toDual ℝ Fibre).toContinuousLinearEquiv
    let coords : Module.Basis (Fin n) ℝ Model := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let μ : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Measure (NativeMarkSource 96 d) :=
      fun _ _ _ d => volume
    let L : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Set (NativeMarkSource 96 d) :=
      fun _ _ _ d => Metric.closedBall (0 : NativeMarkSource 96 d) 1
    (∀ v:Fibre,v≠0 → 0<gm v v) ∧
      Module.finrank ℝ Fibre=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model ∧
      qFrame<Module.finrank ℝ Fibre ∧
      (∀ i s z d,0<(μ i s z d) (L i s z d)) ∧
    ∃ Lbook aBook rBase : ℝ, 0<Lbook ∧
    ∃ (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
      (lowBook : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase),
    (∀ i j:Tg.ids, i.val.1=j.val.1 → (Tg.center i:M)=(Tg.center j:M)) ∧
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (Equatorial.nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((SliceCoordinates.sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball (0 : GBChart) r ∧
          let groupRead := fun (i : Tg.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (Tg.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈Tg.K i → GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈Tg.K i ∧ Tg.decode i a=mk ∧
            GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          ∃ nom : Tg.ids → CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame,
          let fast := fun (i : Tg.ids) (key : CoreMark) =>
            let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘
              (extChartAt IM (Tg.center i:M)).symm) key.1
            (fderiv ℝ (nom i) key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
          ∃ (regOpen : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
            (ontoNom : ∀ i a,a∈Tg.K i → Surjective (nom i a)),
          (∀ i a (ha : a∈Tg.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
            nom i a = earlyRead B₁ sp p (Tg.decode i a) (ord i)
              (frame i (Tg.decode i a).1) ((extChartAt IM (Tg.center i:M)).map_target ha.2)) ∧
          (∀ i,ContinuousOn (fast i) (Tg.smoothDomain i)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ refImm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ refImm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ refImm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=refImm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              refImm q₀ p sign order r₁ κ cap ∧
            ∀ (i : Tg.ids) (key : CoreMark) (hk : key∈Tg.K i)
              (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
              (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre),nom i key σ=0 →
              let mk := Tg.decode i key
              let t := (originalChartTensorEquiv jg (Tg.K_point i key hk).1).symm σ
              stressMetricForm g mk.1 t t=1 →
              InstalledCubicSuccess jg gm coords (nom i key) (fast i key) σ sign) ∧
          ∃ (I : ∀ i,Finset (↥(Tg.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
            (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆Tg.K i),
            (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
              ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (Tg.center i:M)).symm) ∧
            (∀ i k,k∈Tg.K i → ∃ l,k∈W i l) ∧
            let P := Σ i : Tg.ids, (↥(I i)×Bool)
            let K := fun p : P => W p.1 p.2.1
            let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
            let energy := fun (p:P) (z:(↥(K p))×Fibre) =>
              let h := sub p.1 p.2.1 z.1.property
              let tensorAt := (originalChartTensorEquiv jg (Tg.K_point p.1 z.1.val h).1).symm z.2
              stressMetricForm g (Tg.decode p.1 z.1.val).1 tensorAt tensorAt
            ∃ bought : NativeSignedUnitCellBook jg gm coords K (fun p => nom p.1) (fun p => fast p.1) energy sg
              (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d),
            let radii := bought.choose_spec.choose_spec.choose_spec.choose_spec
            let ρCell := radii.choose
            let deltaTicket := radii.choose_spec.2
            let δCell := deltaTicket.choose
            let hρ := radii.choose_spec.1
            let hδ := deltaTicket.choose_spec.1
            let regNom := fun i => (regOpen i).mono (Tg.K_subset_smoothDomain i)
            let j := max 1 requestedJ
            let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
            let Kname := nomTicket.choose
            let ζ := min ρCell δCell
            let ηRow := ζ/16
            let limitE := ζ/(8*(Kname+1))
            let hηRow : 0<ηRow := div_pos (lt_min hρ hδ) (by norm_num)
            let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
              (M:=M) («ι»:=Tg.ids) (q:=qFrame) jg Tg.K Tg.compactK nom
              (fun i => (regNom i).continuousOn) ontoNom
            let αCore := purchased.choose
            let kp := purchased.choose_spec.2
            let κ := kp.choose
            let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne lowBook (by norm_num) hηRow
            let r := atLow.choose
            let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) jg‖))
            ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧ radius≤r ∧
            ∀ guard : ℝ,∀ hg : 0<guard,guard≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
            ∃ blocks : PhysicalTransferBlocks ag,QuarticBlockPrices blocks comparison velocity ∧
            ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g ag mc ∧
            ∀ request : ℕ→ℝ,∀ req : ∀ k,0<request k,
            let analytic := weightInitialAllowance request mc
            let hα := weightInitialAllowance_pos req mcPos
            let gradeHigh := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
            ∃ UG : PrefixChartCollars ag bCount,
            ∃ RG : FundedPolarChartCover ag UG (referencePolarPatch f),
            ∃ charge : ℝ,∃ posCharge : 0<charge,
            let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
            let roomTable := fun l : ↥RG.centers => terminalFourierChartData (Tread B₁ sp p zeroTime) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomDebit := fun l : ↥RG.centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomMaterialAt := fun l : ↥RG.centers => funded_original_room_material
              (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B₁) (spray:=sp) (q:=p)
              (atlas:=ag) (U:=UG) (rooms:=RG) (rawSmooth:=rawSmooth) (charge:=charge) l.val hn hz posCharge
            let shapePay := CriticalEmbedding.Installation.TerminalSampledShape.funded_dependent_room_shape_readings
              (Donor:=Fin bCount) (Copy:=Fin 2) roomTable roomDebit (fun l=>(roomMaterialAt l).choose)
              j qFrame tol gain gainTol (lt_min (half_pos kp.choose_spec.1) (div_pos hηRow (by positivity))) hGain
            ∃ minimum : ℝ,1≤minimum ∧ ∀ held : ℝ,minimum≤held →
            let radialTicket := native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) (max 1 j)
              padM compactPad inChartPad seenPad (innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight).pulsePhase
              ((contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)) weight fields.1 (fun k x => (fields.2.1 k x).2)
            let qRad := radialTicket.choose
            let rRad := radialTicket.choose_spec.2.choose
            let limitTau := limitE/(qRad+1)
            ∃ ax : ℝ,0<ax ∧ ∃ initialPrice : ℝ,2≤ initialPrice ∧ ∃ B₀ low : ℝ,∃ hl : 0<low,
            ∃ stages : ℝ,0<stages ∧ ∃ col : ℝ,0<col ∧ ∃ fund : ℝ,0<fund ∧
            ∃ hist : Tg.ids→HistoryPrices,∃ fees : Tg.ids→FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
            ∃ τ : ℝ,τ∈Ioc 0 1 ∧ τ≤limitTau ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
            ∃ maxA : ℝ,0<maxA ∧ ∃ price : ℝ,0<price ∧
            ∀ A : ℝ,A∈Ioo 0 maxA → ∃ η : ℝ,η∈Ioc 0 (1/4) ∧ ∃ u : M→Amb,
            let rat := fun k : Fin bCount => prefixRatio t k.castSucc
            let rp₀ := prefixRatio t (Fin.last bCount)
            let rt₀ := totalRatio τ t
            let H := Hdebit ε rat rp₀ rt₀ held
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family (n:=n) A) A price η u,
            ∃ sg₀ : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
              pl.smooth hh pl.immersive pl.door RG names,
            let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG)
              (sg:=sg₀) (names:=names) chartDesc ord frame frameOn refSmooth refImm
            ∀ ceiling : ℝ,0<ceiling → ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤ceiling ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤rRad ∧
            ∃ (widths : Fin bCount→Installation.FiniteInstallationFamily.Scale) (pulse e : Installation.FiniteInstallationFamily.Scale),
            (pulse:ℝ)≤base ∧ (e:ℝ)≤capU.choose ∧ (e:ℝ)≤limitE ∧
            let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
            let cols₀ := actualGraphColumns data₀ f u physicalHeight s pl.immersive pl.door weak member₄
            let bank₀ := criticalHistoryColumns «D» h₇ cols₀
            let initial₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
            let entryD := installedQuarticAmplitude ag blocks analytic guard hg
            let run₀ := realize (n:=n) data₀ cols₀ (referenceGraph u physicalHeight s) widths
              (fun k => A*rat k) pulse (A*rp₀)
            NativePrefixPayment UG data₀ bank₀ initial₀ (blocks.block 0).grade t τ (entryD/4) A base widths pulse e ∧
            ∃ dsGap : ∀ k≤bCount,ProjectionDoor (n:=n) (run₀ k).F (run₀ (k+1)).F,
            ∃ oldCap : ℝ,oldCap≤τ^2*(entryD/4)/((bCount:ℝ)+2) ∧
            ∃ starts : Tg.ids→Model→Window (Register n) (Endpoint.InvoicePrimitives.physicalTerminalLabels H)
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entryD)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p)
              (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
              (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
            native_funded_room_history_spent
              (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG) (sg:=sg₀) (jg:=jg)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (ratios:=rat) (rp:=rp₀) (rt:=rt₀)
              (strength:=held) (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=oldCap) (τ:=τ)
              (subK:=sub) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
              (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
              (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad)
              (high:=fun m₀ N₀ => (atLow.choose_spec.2.2 m₀ N₀).choose) bought := by
  have installed := native_grouped_cell_book_and_funded_history_with_entrance
    (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm)
    (Tg:=Tg) (ag:=ag) (jg:=jg) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=primal) (terms:=terms) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=chartDesc) (sectors:=sectors) (ord:=ord) (frame:=frame) (frameOn:=frameOn)
    (padM:=padM) (compactPad:=compactPad) (inChartPad:=inChartPad) (seenPad:=seenPad)
    (requestedJ:=requestedJ) (gain:=gain) (gainTol:=gainTol) (hGain:=hGain) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd)
    (outer:=outer) (layer:=layer) (firsts:=(@firsts)) (hn:=hn) (hz:=hz) (solved:=solved)
    (debits:=debits) (program:=program)
  revert installed
  repeat' first
    | apply native_project_funded_tail
    | apply Exists.imp; intro a
    | apply native_project_funded_forall; intro a
  apply native_project_funded_prices
  · exact fun observed => observed.prices
  repeat' first
    | apply native_project_funded_tail
    | apply Exists.imp; intro a
    | apply native_project_funded_forall; intro a
  exact And.left

#print axioms native_grouped_cell_book_and_funded_history
end FrozenFundedCells


end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

