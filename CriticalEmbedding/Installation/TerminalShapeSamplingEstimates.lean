import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import CriticalEmbedding.Endpoint.UniformWaveform

/-!
# Uniform prices for terminal shape sampling

The held reader recovers the original frame on its range. The comparison
of transported columns controls both values and first derivatives of
the physical rows with a common choice of sampling radius.
-/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false
universe modelU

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

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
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
    change inner ℝ (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) (f.frame y u) • (f.gain C i y • EuclideanSpace.basisFun (Fin q) ℝ i) =
      inner ℝ (EuclideanSpace.basisFun (Fin q) ℝ i) u • (f.gain C i y • EuclideanSpace.basisFun (Fin q) ℝ i)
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
theorem funded_dependent_room_shape_readings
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
      (κ := Donor) (G := Copy) (q := q) J (T l) (base l) (S0 l).initial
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
theorem native_terminal_carrier_frame_smooth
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

theorem native_common_polar_slope_cap {Idx : Type*} [Fintype Idx]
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

private theorem native_shape_reading_of_heq
    {Reg : Type*} {Lab : Type*} {Donor : Type*} {Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n q J : ℕ}
    {K Ω K' Ω' : Set (Eu n)} {I I' : MainPacket.Event Lab (criticalDim n) → ℝ}
    {p : ShapePrices} {w w' : Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)}
    {f f' : OldFrame n (criticalDim n) q}
    {h : ShapeInputs J K Ω I p w f} {h' : ShapeInputs J K' Ω' I' p w' f'}
    {C tol gain gainTol : ℝ}
    (hk : K' = K) (ho : Ω' = Ω) (hi : I' = I) (hw : w' = w) (hf : f' = f)
    (same : HEq h' h) (paid : TerminalShapeReadingAt f h C tol gain gainTol (modelLevel := PUnit.{modelU+1})) :
    TerminalShapeReadingAt f' h' C tol gain gainTol (modelLevel := PUnit.{modelU+1}) := by
  subst K'
  subst Ω'
  subst I'
  subst w'
  subst f'
  simpa only [eq_of_heq same] using paid

#print axioms native_shape_reading_of_heq


private abbrev sampleDualSemi (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] sampleDualSemi

private abbrev sampleFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sampleFormSemi (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] sampleFormNorm sampleFormSemi

private abbrev sampleFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] sampleFormSpace

private local instance sampleFirstNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance sampleFirstSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance sampleHessNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance sampleHessSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance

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
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      ‖fderiv ℝ u x‖≤ρ → ‖ShapeResponse.rawHessian u x‖≤ρ →
      ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖≤ρ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let moved := fun i => ShapeResponse.transportedColumn f u μ (ν i)
      let difference := fun y => normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y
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
  rw [update] at paid
  exact paid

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
    Finset.single_le_sum (f:=fun i=>‖ins i‖) (fun i _=>norm_nonneg (ins i)) (Finset.mem_univ i)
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
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left shrink (Finset.sum_nonneg (fun i _=>norm_nonneg (ins i)))

#print axioms native_material_row_shifted_price

theorem native_named_row_buffer_transport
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
    ∀ k≤J,∀ x∈K,b^k*‖iteratedFDeriv ℝ k (fderiv ℝ test) x‖≤C := by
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
  refine ⟨(∑i:Fin q,‖ins i‖)*R,mul_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg (ins i))) hR,?_⟩
  intro b hb hOne fbar u moved test rfb first hu k hk z hz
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

theorem native_translated_parameter_row_price
    {Mark T : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (J : ℕ) (O K : Set (Eu n)) (openO : IsOpen O) (compactK : IsCompact K)
    (inside : K ⊆ O) (common : Eu n → Mark) (smoothCommon : ContDiffOn ℝ ∞ common O) :
    ∃ Clift ≥ (0:ℝ), ∀ liftY : Eu n → Mark,
      (∃ offset : Mark, liftY=(fun _ : Eu n => offset)+common) →
      ∀ β : ℝ, 0<β → β≤1 → ∀ (test : Eu n → T →L[ℝ] Eu q) (Crow : ℝ),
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
  rw [normalRowSynthesis_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ h
    have off : EuclideanSpace.basisFun (Fin q) ℝ i k = 0 := by
      simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, h, Ne.symm h]
    rw [off]
    exact zero_smul ℝ (normalizedNormalShapeRow μ f (ν k) x)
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
    exact (congrArg₂ (· - ·) (native_normal_synthesis_basis μ fbar moved y i)
      (native_normal_synthesis_basis μ f ν y i)).symm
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
  funext i y
  unfold ShapeResponse.transportedColumn
  simp only [update]
  rfl

theorem native_comparison_row_sampling_radius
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
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      ‖fderiv ℝ u x‖≤δ → ‖ShapeResponse.rawHessian u x‖≤δ →
      ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖≤δ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      ‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η := by
  obtain ⟨K,hK,buy⟩ := native_comparison_synthesis_one_jet (n:=n) (q:=q) B a R ha
  let assembly := nativePhysicalRowAssembly (q:=q) j
  let cost := ‖assembly‖*K
  have cn : 0≤cost := mul_nonneg (norm_nonneg assembly) hK.le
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
    have overlap := whole.1.add oldReg
    rw [sub_add_cancel] at overlap
    exact overlap
  refine ⟨whole.2.1.trans_lt fee,?_⟩
  rw [← fderiv_sub updatedReg oldReg]
  exact whole.2.2.trans_lt fee

#print axioms nativeHeldReciprocal
#print axioms native_comparison_row_sampling_radius

end CriticalEmbedding.Installation.TerminalSampledShape
end
