import CriticalEmbedding.Coefficients.NativeFullPacketSlowPrice
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection
import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation

/-! The authentic angular cubic for the unique polar coefficient
of the full installed packet. The slow error uses one price for both
physical readings and both varying radii. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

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
open Installation.FiniteInstallationFamily
open scoped AtlasParameterInstances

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

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw

local notation "Free" => (M×ℝ)
local notation "IFree" => ((IM).prod 𝓘(ℝ,ℝ))
local notation "Host" => HeldChartMark Model (n/20)
local notation "Y" => StressCoordinateModel n
local notation "Paid" => EuclideanSpace ℝ (Fin («D».beforePulse+1))


variable (w : Fin 4 → M → ℝ) (hw : ∀ i x,|w i x|≤1)
  (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt width) radius B)
  (q : Fin (Module.finrank ℝ Raw) → ℝ) (c : M)

local notation "chart" => extChartAt IM c
local notation "decode" => frameRawDecode (n := n) q
local notation "Held" => nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
local notation "Res" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode
local notation "Rows" => (Fin («D».beforePulse+1) → ℝ)
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Vel" => (Fin (n/20) → ℝ)
local notation "Val" => ((Y →L[ℝ] Paid)×(Y →L[ℝ] Amb))

local notation "actual" => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "Col" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode

section Readings

variable {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem paired_read_bound (J : Z →L[ℝ] ℝ) (T : W →L[ℝ] ℝ)
    (d a : (X →L[ℝ] Z)×(X →L[ℝ] W)) (s L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (read : max ‖J‖ ‖T‖≤L) (gap : ‖s • d-a‖≤C) (Q : X) :
    |s*(J (d.1 Q)+T (d.2 Q))-(J (a.1 Q)+T (a.2 Q))| ≤ 2*L*C*‖Q‖ := by
  let v := s • d-a
  have vBound : max ‖v.1‖ ‖v.2‖≤C := gap
  have one := (J.le_opNorm (v.1 Q)).trans (mul_le_mul ((le_max_left _ _).trans read)
    ((v.1.le_opNorm Q).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans vBound) (norm_nonneg Q)))
    (norm_nonneg _) hL)
  have two := (T.le_opNorm (v.2 Q)).trans (mul_le_mul ((le_max_right _ _).trans read)
    ((v.2.le_opNorm Q).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans vBound) (norm_nonneg Q)))
    (norm_nonneg _) hL)
  have eq : s*(J (d.1 Q)+T (d.2 Q))-(J (a.1 Q)+T (a.2 Q))=J (v.1 Q)+T (v.2 Q) := by
    change _=J ((s • d.1-a.1) Q)+T ((s • d.2-a.2) Q)
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add one two).trans_eq (by ring))

end Readings

variable {N : ℕ} (data : Recipe M «D».beforePulse 4) (cols : InitialColumns M N «D».beforePulse 4)
  (initial : M → CriticalEmbedding.E N) (st : State M N) (valid : cols.Valid (n := n) data initial)
  (carry : Carries (n := n) initial st) (rp : Scale)

local notation "pulse" => incomingPulseMark data cols initial st valid carry rp
local notation "time" => (fun x : M => physicalPulseCoordinate width (pulse x))
local notation "Ω" => ((chart).target ×ˢ (univ : Set (Vel×ℝ)))

/-- Differentiating the actual paired packet in the angle variable only
gives the two physical angular readings at the same mark. -/
theorem originalHistoryPacket_angular (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol)
    (hw₀ : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (u : Model) (hu : u∈(chart).target) (a ω : Vel) :
    fderiv ℝ (actual data cols initial st valid carry rp u) a ω=
      (fderiv ℝ Held (u,a,(pulse ((chart).symm u)).val) (0,ω,0),
        fderiv ℝ (Res time b c) (u,a,0) (0,ω,0)) := by
  let p := (pulse ((chart).symm u)).val
  have ht := normalizedIncoming_smooth «D» data cols initial st valid carry rp hw₀ hψ
  have smH := nativeIntegerHeldChart_smooth b c «D» raw z m ρ θ d ds δ C code ε hf hd hs
  have smR := rotatedChartResidual_smooth «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray
    decode time b c hf hflag hsite ht
  have op : IsOpen Ω := (isOpen_extChartAt_target (I := IM) c).prod isOpen_univ
  have H' := ((smH.contDiffAt (op.mem_nhds (show (u,a,p)∈Ω from ⟨hu,mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have R' := ((smR.contDiffAt (op.mem_nhds (show (u,a,(0:ℝ))∈Ω from ⟨hu,mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have ins (t : ℝ) := (hasFDerivAt_const (𝕜 := ℝ) u a).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) t a))
  exact DFunLike.congr_fun ((H'.comp a (ins p)).prodMk (R'.comp a (ins 0))).fderiv ω

private theorem gaussianChartVelocity (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c x : M) (hx : x∈(extChartAt IM c).source) (v : Model) :
    fderiv ℝ (Φ ∘ (extChartAt IM c).symm) (extChartAt IM c x) v=
      mvfderiv IM Φ x ((chart_tangent_equiv hx).choose.symm v) := by
  let T := (chart_tangent_equiv hx).choose
  let e := extChartAt IM c
  have smooth := masterSlowMap_smooth axis raw hf
  have chartDiff :=  (((smooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
    ((isOpen_extChartAt_target (I := IM) c).mem_nhds (e.map_source hx))).differentiableAt (by simp)
  funext i
  let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n/20) => ℝ) i)
  let scalar := proj ∘ Φ
  have scalarSm : ContMDiff IM 𝓘(ℝ,ℝ) ∞ scalar := proj.contDiff.comp_contMDiff smooth
  have chartFirst := mvfderiv_eq_chart_first hx (scalarSm.mdifferentiableAt (by simp))
  have baseDiff : MDifferentiableAt IM 𝓘(ℝ,Fin (n/20) → ℝ) Φ x := smooth.mdifferentiableAt (by simp)
  have natural := mvfderiv_linear_postcomp proj baseDiff
  have chartRead := (proj.hasFDerivAt.comp (e x) chartDiff.hasFDerivAt).fderiv
  calc
    _ = fderiv ℝ (scalar ∘ e.symm) (e x) v := DFunLike.congr_fun chartRead.symm v
    _ = mvfderiv IM scalar x (T.symm v) := by
      rw [chartFirst,← (chart_tangent_equiv hx).choose_spec]
      change _ = fderiv ℝ (scalar ∘ e.symm) (e x) (T (T.symm v))
      rw [T.apply_symm_apply]
    _ = _ := DFunLike.congr_fun natural (T.symm v)

private theorem gaussianPacketFastRead
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (x : M) (hx : x∈(chart).source) (s : ℝ) {r h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (Q : StressCoordinateModel n) (v : Model) :
    let u := chart x
    let a := centeredMaterialAngle Φ s x
    let angle := physicalTorusPhase Φ s x
    let ω := fderiv ℝ (Φ ∘ (chart).symm) u v
    let tangent := (chart_tangent_equiv hx).choose.symm v
    let stress := originalStressFrame b c x hx Q
    let cg := fderiv ℝ Held (u,a,(pulse ((chart).symm u)).val) (0,ω,0)
    let cr := fderiv ℝ (Res time b c) (u,a,0) (0,ω,0)
    referencePaidReader names e (cg Q)+referenceWeakReader x names basis e (cr Q) =
      paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x stress angle ω) +
      ∑ l,installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) stress *
        terminalCovector «D» raw z x l tangent *
        weakNormalCovector names basis e (fastFourierColumn z (fun j => Col time j x) angle l) := by
  intro u a angle ω tangent stress cg cr
  have ht := normalizedIncoming_smooth «D» data cols initial st valid carry rp hw hp
  have lift : (fun j => (a j:Real.Angle))=angle := funext fun j => Real.Angle.coe_toReal _
  have rate : ω=mvfderiv IM Φ x tangent := gaussianChartVelocity «D» raw hf c x hx v
  have pmark : (pulse ((chart).symm u)).val=(pulse x).val := congrArg (fun y => (pulse y).val) ((chart).left_inv hx)
  have paid (i : Fin («D».beforePulse+1)) : (cg Q) i=fastHeldRows «D» raw z d δ C code x stress angle ω i := by
    change (fderiv ℝ Held (u,a,(pulse ((chart).symm u)).val) (0,ω,0)) Q i=_
    rw [pmark,←lift]
    exact held_chart_angular_read «D» raw z m ρ θ d ds ε δ C code b c hf hd hs (le_of_lt width) x hx (pulse x) a ω Q i
  have weak := rotatedResidual_angular_read «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray
    decode time b c hf hflag hsite ht x hx a tangent Q
  simp only [←rate,lift] at weak
  change paidNormalCovector names e (fun i => cg Q i)+referenceWeakReader x names basis e (cr Q)=_
  rw [funext paid]
  congr 1
  change referenceWeakReader x names basis e ((fderiv ℝ (Res time b c) (u,a,0) (0,ω,0)) Q)=_
  rw [weak,referenceWeakReader_on_normal,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul]

variable (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
  (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε (le_of_lt width) radius B imm q)
  (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g w rad)

include hw rot geom in
/-- The Gaussian price for the canonical normal coefficient of a
prescribed unit polar row. The complete physical kernel condition
specifies which polar rows have a transpose solution. -/
theorem prescribedGaussian_ratio_price (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (ψ : M → ℝ) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (hK : IsCompact K) (sub : K⊆(chart).source) :
    ∃ P : ℝ,0<P ∧ ∀ N (data : Recipe M «D».beforePulse 4),data.weight=w → data.pulsePhase=ψ →
      ∀ (cols : InitialColumns M N «D».beforePulse 4) (initial : M → CriticalEmbedding.E N) (st : State M N)
        (valid : cols.Valid (n := n) data initial) (carry : Carries (n := n) initial st) (rp : Scale)
        (s : ℝ),0<s → ∀ x (hx : x∈K) (r h : ℕ) (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
        (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (ξ η : TangentSpace IM x →L[ℝ] ℝ)
        (Q : Y) (v : Model),
      let p := incomingPulseMark data cols initial st valid carry rp
      let τ := fun y => physicalPulseCoordinate width (p y)
      let ang := physicalTorusPhase Φ s x
      let R := originalFourierResidual «D» raw z sf ds x (fun j => (Col τ j x).toLinearMap) ang
      let F := completePacketOperator names basis (Hold (x,ang,p x)) R
      let L := packetPolarRow x ξ η
      let e := NativeNormalCoefficients.coefficients F.toContinuousLinearMap L.toContinuousLinearMap
      let u := chart x
      let a := centeredMaterialAngle Φ s x
      let φ := Φ ∘ (chart).symm
      let ω := fderiv ℝ φ u v
      let U := (chart_tangent_equiv (sub hx)).choose.symm v
      let S := originalStressFrame b c x (sub hx) Q
      let O := actual data cols initial st valid carry rp
      let V := fderiv ℝ (fun y => O y (a+s⁻¹ • (φ y-φ u))) u v
      prescribedDualUnit g x ξ → prescribedDualUnit g x η → (∀ T : F.ker,L T.val=0) →
      (∀ T,∑ j,e j*F T j=L T) ∧
      |s*(referencePaidReader names e (V.1 Q)+referenceWeakReader x names basis e (V.2 Q))-
        (paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x S ang ω) +
          ∑ l,installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) S *
            terminalCovector «D» raw z x l U * weakNormalCovector names basis e
              (fastFourierColumn z (fun j => Col τ j x) ang l))| ≤ P*(s+s/(rp:ℝ))*‖v‖*‖Q‖ := by
  obtain ⟨J,pJ,packetPrice⟩ := originalHistoryPacket_ratio_price (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (radius := radius) (B := B) (spray := spray) (w := w)
    (q := q) (c := c) (hw := hw) smooth ψ hψ hf hd hflag hsite hs K hK sub
  obtain ⟨L₀,pL,polarPrice⟩ := prescribedPhysicalNormal_price (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (radius := radius) (B := B) (spray := spray)
    (seed := seed) (g := g) (imm := imm) (q := q) (weight := w) (rad := rad)
    (geom := geom) (rot := fun k => (rot.2.1 k).2) href hf hd hflag hsite hs
  refine ⟨2*L₀*J,mul_pos (mul_pos (by norm_num) pL) pJ,?_⟩
  intro N data weightEq phaseEq cols initial st valid carry rp s spos x hx r h names basis ξ η Q v
  intro p τ ang R F L e u a φ ω U S O V unit₁ unit₂ kernel
  let H₀ := Hold (x,ang,p x)
  have held : ExactHeldMap n H₀ := ((geom.choose_spec.2.2.1 (x,ang,p x)).1).1
  have agree : R.domRestrict H₀.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B decode (x,ang,p x)).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray decode p x ang
  have cover : Surjective (R.domRestrict H₀.ker) := by
    rw [agree]
    exact (rot.2.1 (x,ang,p x)).2
  have onto : Surjective F := packetStratumRows_onto names basis H₀ R held.1 cover
  obtain ⟨a₀,rep₀,_⟩ := (packetNormalCoefficient_iff F onto L).mpr kernel
  have he : e=a₀ := NativeNormalCoefficients.coefficients_unique F.toContinuousLinearMap onto
    L.toContinuousLinearMap a₀ rep₀
  have rep : ∀ T,∑ j,e j*F T j=L T := by
    rw [he]
    exact rep₀
  refine ⟨rep,?_⟩
  have ePrice := polarPrice p x ang r h names basis e ξ η unit₁ unit₂ rep
  have packetBound := packetPrice N data weightEq phaseEq cols initial st valid carry rp s spos x hx v
  let A := fderiv ℝ (O u) a ω
  have nonneg : 0≤J*(s+s/(rp:ℝ))*‖v‖ :=
    mul_nonneg (mul_nonneg pJ.le (add_nonneg spos.le (div_nonneg spos.le rp.property.le))) (norm_nonneg v)
  have error := paired_read_bound (referencePaidReader names e) (referenceWeakReader x names basis e)
    V A s L₀ _ pL.le nonneg ePrice packetBound Q
  have weightSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i) := by rw [weightEq]; exact smooth
  have phaseSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase := by rw [phaseEq]; exact hψ
  have eq := originalHistoryPacket_angular (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (radius := radius) (B := B) (spray := spray) (q := q) (c := c)
    (data := data) (cols := cols) (initial := initial) (st := st)
    (valid := valid) (carry := carry) (rp := rp) hf hd hflag hsite hs weightSmooth phaseSmooth
    u ((chart).map_source (sub hx)) a ω
  have fast := gaussianPacketFastRead (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (radius := radius) (B := B) (spray := spray) (q := q) (c := c)
    (data := data) (cols := cols) (initial := initial) (st := st)
    (valid := valid) (carry := carry) (rp := rp) weightSmooth phaseSmooth hf hd hflag hsite hs
    x (sub hx) s names basis e Q v
  change A = _ at eq
  rw [eq] at error
  simp only [Prod.fst,Prod.snd] at error
  rw [fast] at error
  exact error.trans_eq (by ring)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
