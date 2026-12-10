import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Endpoint.CompleteFramePrices
import CriticalEmbedding.Coefficients.NativeFundedRecipeShapeInputs
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows

/-! The two tubes in this file are in the product operator norm of the
entire stress operator and its spatial derivative. All paid and spare
rows occur in each tube. The material frame is continued by projection
when the actual installed map is smoothed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  CriticalEmbedding.Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket
open scoped Topology ContDiff BigOperators InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section FourPart

variable {n m q : ℕ} {Reg Ord Res Ax Mode Site Donor Copy S : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)]
  [∀ x, CompleteSpace (Fib x)]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)

/-- Buy the size of the old-frame gain first. After the history is
fixed, choose both permissible late errors. The window then uses its
own acceleration, firsts, receiving axes, old position and material
frame. A constant from centering the genuine terminal position has no
effect on either part of the measured first jet. -/
theorem exists_funded_realized_jet_room
    (J : ℕ) (hJ : 1≤J) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (init : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω)
    (hp : ∀ i,ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (he : ∀ i,ContDiffOn ℝ ∞ (materialEventPhase T base i) Ω) (hi : ∀ i,0≤init i)
    (radius : ℝ) (hr : 0<radius) :
    ∃ Cmin≥(1:ℝ), ∀ C≥Cmin, ∀ hist : ShapePrices, ∃ η>(0:ℝ), ∃ δ>(0:ℝ),
    ∀ (wt : Ord→X→ℝ) (amp energy : X→ℝ) (ro : Ord→ℝ) (rp rt : ℝ),
    let data := {base with ordinaryWeight:=wt,pulseAmplitude:=amp,pulseEnergy:=energy,
      ordinaryRatio:=ro,pulseRatio:=rp,terminalRatio:=rt}
    ∀ (a b : Res → (x : X) → Fin 2 → Fib x), T.PreservesEnergy a b →
    let Tact := {T with cosAccel:=a,sinAccel:=b}
    ∀ (start : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (L : ∀ x,WithLp 2 (Eu (m+1) × Fib x) →ₗᵢ[ℝ] Y) (recv : Ax→Fin (m+1))
      (pay : Donor→Fin m) (phase strength : Fin (m+1)→X→ℝ) (old : X→Y) (V obs : Set X),
    let w := workingShapeWindow (withNativeTangentLift
      (carriedTerminalWindow Tact data L recv pay phase strength old start)) V obs
    ∀ (frame : OldFrame n (criticalDim n) q) (A : ℝ),
      w.C=C → w.μ=A*rt → w.μ≤η → w.eOld+w.t+w.μ≤δ →
      ShapeInputs J K Ω init hist w frame →
    ∀ (F : X→Y) (offset : Y), EqOn F (fun x => (w.old+w.Z) x-offset) V →
      let oldShape := physicalMaterialShapeRow j w.μ F (terminalCarrierFrame w frame)
        (terminalHeldStrength frame w.C)
      let model := terminalModelShape j w frame
      ∀ y∈obs, DifferentiableAt ℝ oldShape y ∧ DifferentiableAt ℝ model y ∧
        dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) < radius/2 ∧
        ∀ target : (S →L[ℝ] Eu q) × (X →L[ℝ] (S →L[ℝ] Eu q)),
          dist (physicalShapeJetAt model y) target ≤ radius/4 →
          dist (physicalShapeJetAt oldShape y) target < 3*radius/4 := by
  obtain ⟨K₀,hK₀,fit⟩ := exists_fourPart_terminalPhysicalShape_budget
    (κ:=Donor) (G:=Copy) (q:=q) J hJ j T base init K Ω hK hΩ hKΩ hp he hi
  let gain := ‖terminalTensorStressRead (q:=q) j‖
  obtain ⟨c,hc,guard⟩ := exists_terminalShape_guard_prices (ρ:=radius/2) (gain:=gain)
    (K₀:=K₀) (half_pos hr) (norm_nonneg _) hK₀.le
  refine ⟨c,hc,?_⟩
  intro C hC hist
  obtain ⟨η,hη,k,hk,run⟩ := fit C (hc.trans hC) hist
  obtain ⟨δ,hδ,late⟩ := guard C hC k hk.le
  refine ⟨η,hη,δ,hδ,?_⟩
  intro wt amp energy ro rp rt data a b keep Tact start L recv pay phase strength old V obs w
    frame A sameC sameμ small wlate inputs F offset centered oldShape model y hy
  let axis := fun i x => terminalNamedAxis (L x) (recv i)
  have evaluated := run wt amp energy ro rp rt w frame A a b (fun x => terminalWeakReader (L x))
    axis (fun i => strength (recv i)) (fun i => phase (recv i)) keep rfl rfl rfl sameC sameμ
    small (fun x _ i => terminalNamedAxis_norm (L (w.point x)) (recv i.val)) inputs
  obtain ⟨realDiff,modelDiff,paid⟩ := evaluated.2.1 y hy
  have eqjet : EqOn (physicalShapeJetAt oldShape)
      (physicalShapeJetAt (terminalPhysicalShape j w frame)) V :=
    ReachedShape.translated_material_shape_jet j w.μ F (w.old+w.Z) offset V
      inputs.valid.openDomain centered (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
  have eqshape : EqOn oldShape (terminalPhysicalShape j w frame) V :=
    fun z hz => congrArg Prod.fst (eqjet hz)
  have hv : y∈V := inputs.valid.observed hy
  have oldDiff : DifferentiableAt ℝ oldShape y :=
    (realDiff.hasFDerivAt.congr_of_eventuallyEq
      (eqshape.eventuallyEq_of_mem (inputs.valid.openDomain.mem_nhds hv))).differentiableAt
  have nonneg : 0≤w.eOld+w.t+w.μ :=
    add_nonneg (add_nonneg inputs.valid.oldError_nonneg inputs.valid.t_nonneg) inputs.valid.μ_pos.le
  have guard₀ := late (w.eOld+w.t+w.μ) 0 nonneg wlate (by positivity)
  have close : dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y)<radius/2 := by
    rw [eqjet hv]
    exact paid.trans_lt (by simpa only [gain,add_zero] using guard₀)
  refine ⟨oldDiff,modelDiff,close,?_⟩
  intro target htarget
  exact (dist_triangle (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) target).trans_lt
    (by linarith only [close,htarget])

end FourPart

section Smooth

variable {n q : ℕ} {S M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Shape" => S →L[ℝ] Eu q
local notation "Table" => (Shape) × (X →L[ℝ] (Shape))

/-- The smoothing tolerance is chosen from the same radius before the
reached correction and the smoothing scale. The continued normal frame
and the spatial derivative are those of the actual smoothed immersion. -/
theorem exists_funded_smoothed_jet_room (g : CriticalEmbedding.Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (R radius : ℝ) (hr : 0<radius) :
    ∃ cap>(0:ℝ), cap≤1 ∧ ∀ (c : «ι»→X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ μ : ℝ,0<μ → μ≤1 → ∀ (F W : M→Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖atlas.lowPosition c s W hW‖≤cap → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤atlas.radius →
    ∀ «D» : SymmetricTensorSection (I:=IM) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) atlas.part atlas.chart atlas.cutoff W «D»
    let current := installedPosition F pair.1 ((s:ℝ)*μ)
    ∀ (i : «ι») (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
    let chart := atlas.chart i
    let f := nativePosition (F ∘ (chart.symm : X→M)) (c i) s
    let fbar := nativePosition (current ∘ (chart.symm : X→M)) (c i) s
    (∀ y∈O, ‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
    ∀ (frame : X→Eu q→L[ℝ] Y) (strength : X→Eu q→L[ℝ] Eu q),
    let ν := physicalShapeColumns frame strength
    (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
      ‖ν k y‖≤R ∧ ‖fderiv ℝ (ν k) y‖≤R) →
    let actual := physicalMaterialShapeRow j μ f frame strength
    let smoothed := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
    ∀ y∈O, DifferentiableAt ℝ actual y → ∀ target : Table,
      dist (physicalShapeJetAt actual y) target ≤ 3*radius/4 →
      dist (physicalShapeJetAt smoothed y) target < radius := by
  obtain ⟨cap,hcap,unit,pay⟩ := ReachedShape.smoothed_material_shape_jet_window g atlas q j R
    (radius/4) (by positivity)
  refine ⟨cap,hcap,unit,?_⟩
  intro c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» pair current i O ho sub chart f fbar jets
    frame strength ν columns actual smoothed y hy differentiable target old
  have nearby := pay c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» i O ho sub
    jets frame strength columns y hy differentiable
  exact (dist_triangle (physicalShapeJetAt smoothed y) (physicalShapeJetAt actual y) target).trans_lt
    (by linarith only [nearby,old])

end Smooth

open Installation.FiniteInstallationFamily

variable {n d p q : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "X" => Eu n
local notation "Y" => Eu p
local notation "Q" => Eu q
local notation "Win" => Window Reg Lab Donor Copy n d p
local notation "basis" => EuclideanSpace.basisFun (Fin q) ℝ

section Material

private theorem affine_pull_first {r : Installation.TerminalMetricBudget.Scale} {O S : Set X} {B : ℝ} {P : X→Y}
    (w : Win) (opened : IsOpen O) (sub : MapsTo w.point S O)
    (paid : JetBudget 1 r O (w.point '' S) P B) (ratio : w.t=(w.scale:ℝ)/(r:ℝ))
    {y : X} (hy : y∈S) :
    DifferentiableAt ℝ (P ∘ w.point) y ∧ ‖fderiv ℝ (P ∘ w.point) y‖≤w.t*B := by
  have atP := (paid.1.contDiffAt (opened.mem_nhds (sub hy))).differentiableAt_one
  have pt : HasFDerivAt w.point ((w.scale:ℝ) • ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id y).const_smul (w.scale:ℝ)).const_add w.center
  have comp := atP.hasFDerivAt.comp y pt
  have exactD : fderiv ℝ (P ∘ w.point) y = (w.scale:ℝ) • fderiv ℝ P (w.point y) := by
    rw [comp.fderiv]
    ext v : 1
    simp
  have mat : (r:ℝ)*‖fderiv ℝ P (w.point y)‖≤B := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using paid.2.2 1 le_rfl (w.point y) ⟨y,hy,rfl⟩
  have nonneg : 0≤w.t := by rw [ratio]; exact div_nonneg w.scale.property.le r.property.le
  refine ⟨comp.differentiableAt,?_⟩
  rw [exactD,norm_smul,Real.norm_eq_abs,abs_of_pos w.scale.property]
  calc
    _ = w.t*((r:ℝ)*‖fderiv ℝ P (w.point y)‖) := by rw [ratio]; field_simp [r.property.ne']
    _ ≤ w.t*B := mul_le_mul_of_nonneg_left mat nonneg

private theorem gain_material_price {r : Installation.TerminalMetricBudget.Scale} {O S : Set X} (opened : IsOpen O) (inside : S⊆O)
    {C B : ℝ} (large : 1≤C) {cut : X→ℝ} (paid : JetBudget 1 r O S cut B) :
    JetBudget 1 r O S (fun y => 1-cut y+cut y/C) (1+B) := by
  have one : JetBudget 1 r O S (fun _ : X => (1:ℝ)) 1 := by
    refine ⟨contDiffOn_const,zero_le_one,?_⟩
    intro l hl x hx
    interval_cases l <;> simp [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one]
  have cp := zero_lt_one.trans_le large
  have invbound : C⁻¹≤1 := (inv_le_one₀ cp).2 large
  have coeff : |C⁻¹-1|≤1 := by rw [abs_of_nonpos (by linarith)]; linarith [inv_pos.mpr cp]
  have eq : (fun y => 1-cut y+cut y/C)=(fun _ : X => (1:ℝ))+(C⁻¹-1) • cut := by
    funext y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [eq]
  exact (JetBudget.add opened inside one (JetBudget.const_smul opened inside _ paid)).le
    (add_le_add_left (mul_le_of_le_one_left paid.2.1 coeff) _)

variable {M Rest : Type*} {m k : ℕ} [Fintype Rest] [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold 𝓘(ℝ,X) ∞ M]

/-- The actual post-pulse trajectory and the actual ordinary cutoff pay
the derivative of the old gained axis with one full width ratio. The
spare and pulse rows have constant gain. -/
theorem funded_recipe_old_columns (w : Win) (names : Fin q≃Fin m⊕(Unit⊕Rest))
    (data : Recipe M m k) (χ : Fin m→M→ℝ) (accel : M→Y) (F : M→Y)
    (seed : ∀ x,Q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,X)) F x)
    (st : State M p) (carry : Carries (n:=n) F st) (loc : State X p)
    (e : OpenPartialHomeomorph M X) (U : Set X) (chart : st.InChart loc e U)
    (r : Installation.TerminalMetricBudget.Scale) (ratio : w.t=(w.scale:ℝ)/(r:ℝ)) (large : 1≤w.C)
    (ho : IsOpen U) (mapped : MapsTo w.point w.domain U)
    (op : IsOpen w.domain) (observed : w.observations⊆w.domain)
    (axes cut : ℝ) (cutNN : 0≤cut)
    (raw : ∀ i : Fin q,JetBudget 1 r U (w.point '' w.observations)
      (loc.read (fun z => (seed (e.symm z) (basis i)).val)) axes)
    (cuts : ∀ j : Fin m,JetBudget 1 r U (w.point '' w.observations) (χ j ∘ e.symm) cut)
    (small : w.t*(2*(1+cut)*axes)≤1) :
    let pa := fun y => recipeCarriedAxes F seed st carry (e.symm (w.point y))
    let frame := recipeTerminalFrame names data χ e.symm w.point pa accel
    ∀ i y,y∈w.observations → DifferentiableAt ℝ (gainedOldColumn frame w.C i) y ∧
      ‖fderiv ℝ (gainedOldColumn frame w.C i) y‖≤1 := by
  intro pa frame i y hy
  let axis := loc.read (fun z => (seed (e.symm z) (basis i)).val)
  let gain : X→ℝ := match names i with
    | .inl j => fun x => 1-χ j (e.symm x)+χ j (e.symm x)/w.C
    | .inr _ => fun _ => 1
  have sub : MapsTo w.point w.observations U := fun _ h => mapped (observed h)
  have obs : w.point '' w.observations ⊆ U := by rintro z ⟨x,hx,rfl⟩; exact sub hx
  have gPrice : JetBudget 1 r U (w.point '' w.observations) gain (1+cut) := by
    rcases tag : names i with j|j
    · simpa only [gain,tag,Function.comp_apply] using gain_material_price ho obs large (cuts j)
    · refine ⟨?_,by linarith,?_⟩
      · simp only [gain,tag]; exact contDiffOn_const
      · intro l hl x hx
        interval_cases l <;> simp [gain,tag,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one,cutNN]
  let mat := fun x => gain x • axis x
  have full : JetBudget 1 r U (w.point '' w.observations) mat (2*(1+cut)*axes) := by
    simpa only [mat,pow_one] using JetBudget.smul ho obs gPrice (raw i)
  have pull := affine_pull_first w ho sub full ratio hy
  have eq : EqOn (gainedOldColumn frame w.C i) (mat ∘ w.point) w.domain := by
    intro x hx
    have col : frame.frame x (basis i)=axis (w.point x) :=
      congrArg (fun T : Y→L[ℝ] Y => T ((seed (e.symm (w.point x)) (basis i)).val))
        (chart.operator_eq (mapped hx))
    have scalar : frame.gain w.C i x=gain (w.point x) := by
      rcases tag : names i with j|(a|b)
      · simp [frame,OldFrame.gain,recipeTerminalFrame,recipeKind,gain,tag]
      · simp [frame,OldFrame.gain,recipeTerminalFrame,recipeKind,gain,tag]
      · simp [frame,OldFrame.gain,recipeTerminalFrame,recipeKind,gain,tag]
    change frame.gain w.C i x • frame.frame x (basis i)=gain (w.point x) • axis (w.point x)
    rw [scalar,col]
  have germ := eq.eventuallyEq_of_mem (op.mem_nhds (observed hy))
  refine ⟨pull.1.congr_of_eventuallyEq germ,?_⟩
  rw [germ.fderiv_eq]
  exact pull.2.trans small

end Material

#print axioms funded_recipe_old_columns
#print axioms exists_funded_realized_jet_room
#print axioms exists_funded_smoothed_jet_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
