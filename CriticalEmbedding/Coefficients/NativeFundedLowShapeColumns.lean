import CriticalEmbedding.Coefficients.NativeFundedRecipeShapeInputs
import CriticalEmbedding.Coefficients.NativeFundedShapeJetWindow
import CriticalEmbedding.Endpoint.CompleteFramePrices

/-! The low comparison radius is fixed at two. The original column is
the gained transported unit axis of the old frame. The change to the
terminal column carries a factor of the actual terminal amplitude. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.FiniteInstallationFamily
open scoped ContDiff BigOperators Topology InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n d p q : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "X" => Eu n
local notation "Y" => Eu p
local notation "Q" => Eu q
local notation "Win" => Window Reg Lab Donor Copy n d p
local notation "basis" => EuclideanSpace.basisFun (Fin q) ℝ

def gainedOldColumn (f : OldFrame n p q) (C : ℝ) (i : Fin q) (y : X) : Y :=
  f.gain C i y • f.frame y (basis i)

private theorem old_column_norm {J : ℕ} {K Ω : Set X} {init : MainPacket.Event Lab d→ℝ}
    {hist : ShapePrices} {w : Win} {f : OldFrame n p q} (h : ShapeInputs J K Ω init hist w f)
    (i : Fin q) {y : X} (hy : y∈w.domain) : ‖gainedOldColumn f w.C i y‖≤1 := by
  have gain : |f.gain w.C i y|≤1 := by
    cases tag : f.kind i with
    | ordinary =>
      obtain ⟨hp,unit⟩ := h.cutoff_range i y hy tag
      have pos : 0<w.C := zero_lt_one.trans_le h.valid.C_ge
      have frac : f.cutoff i y/w.C ≤ f.cutoff i y :=
        div_le_self hp h.valid.C_ge
      have available : 0≤f.cutoff i y/w.C := div_nonneg hp pos.le
      rw [OldFrame.gain,tag,abs_of_nonneg (by linarith only [unit,available])]
      linarith only [frac]
    | pulse => simp [OldFrame.gain,tag]
    | spare => simp [OldFrame.gain,tag]
  simpa only [gainedOldColumn,norm_smul,Real.norm_eq_abs,(f.frame y).norm_map,
    (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one,mul_one] using gain

private def adjointColumn (i : Fin q) : (Y →L[ℝ] Q) →L[ℝ] Y :=
  let adj : (Y →L[ℝ] Q) ≃ₗᵢ[ℝ] (Q →L[ℝ] Y) := ContinuousLinearMap.adjoint
  (ContinuousLinearMap.apply ℝ Y (basis i)).comp adj.toContinuousLinearEquiv.toContinuousLinearMap

private theorem adjointColumn_bound (i : Fin q) : ‖adjointColumn (p:=p) i‖≤1 := by
  let adj : (Y →L[ℝ] Q) ≃ₗᵢ[ℝ] (Q →L[ℝ] Y) := ContinuousLinearMap.adjoint
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖adj A (basis i)‖≤1*‖A‖
  simpa only [one_mul,adj.norm_map,(EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one,mul_one]
    using (adj A).le_opNorm (basis i)

private theorem adjoint_old_column (f : OldFrame n p q) (C : ℝ) (i : Fin q) (y : X) :
    adjointColumn i (f.reader C y)=gainedOldColumn f C i y := by
  change (f.reader C y).adjoint (basis i)=_
  rw [terminal_old_reader_column,terminalHeldStrength_basis,map_smul]
  rfl

private theorem project_one_jet {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {O S : Set X} (opened : IsOpen O) (sub : S⊆O)
    {H : X→A} {cap : ℝ} (paid : JetBudget 1 nativeScale O S H cap) (L : A→L[ℝ] B)
    (unit : ‖L‖≤1) {x : X} (hx : x∈S) :
    DifferentiableAt ℝ (L ∘ H) x ∧ ‖L (H x)‖≤cap ∧ ‖fderiv ℝ (L ∘ H) x‖≤cap := by
  have dh : DifferentiableAt ℝ H x := (paid.1.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt_one
  have z : ‖H x‖≤cap := by
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_zero] using (paid.2.2 0 (Nat.zero_le _) x hx)
  have d : ‖fderiv ℝ H x‖≤cap := by
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using (paid.2.2 1 le_rfl x hx)
  have comp := L.hasFDerivAt.comp x dh.hasFDerivAt
  refine ⟨comp.differentiableAt,
    (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) unit).trans z),?_⟩
  rw [comp.fderiv]
  exact (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) unit).trans d)

/-- The scaled first derivative of the actual old column and the late
reader increment pay the absolute comparison bound. The two numerical
prices are selected after the held history and before the amplitude.
The first jet of the old frame is accounted for separately. -/
theorem exists_funded_low_shape_columns (hist : ShapePrices) :
    ∃ η>(0:ℝ), ∃ D_C>(0:ℝ), ∀ {J : ℕ}, 1≤J → ∀ {K Ω : Set X}
      {init : MainPacket.Event Lab d→ℝ} {w : Win} {frame : OldFrame n p q},
    ShapeInputs J K Ω init hist w frame → w.μ≤η → w.μ*D_C≤1 →
    (∀ i y,y∈w.observations → DifferentiableAt ℝ (gainedOldColumn frame w.C i) y ∧
      ‖fderiv ℝ (gainedOldColumn frame w.C i) y‖≤1) →
    ∀ (F : X→Y) (offset : Y), EqOn F (fun y => (w.old+w.Z) y-offset) w.domain →
    ∀ i y,y∈w.observations →
      let ν := physicalShapeColumns (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C) i
      DifferentiableAt ℝ ν y ∧ ν y∈firstJetNormal (fderiv ℝ F y) ∧
        ‖ν y‖≤2 ∧ ‖fderiv ℝ ν y‖≤2 := by
  obtain ⟨η,hη,D_C,hD,chooseRead⟩ := exists_reader_price (n:=n) (N:=p) (q:=q) 1
    hist.elliptic hist.firsts hist.reader hist.elliptic_pos hist.firsts.coe_nonneg hist.reader.coe_nonneg
  refine ⟨η,hη,D_C,hD,?_⟩
  intro J order K Ω init w frame H small tiny prev F shift centered i y hy ν
  let v := H.valid
  have h2 : 2≤J+1 := by omega
  have oldFirst : WeightedJetBound 2 nativeScale w.domain (fderiv ℝ w.old) hist.firsts :=
    ⟨H.firstOld.1,fun l hl x hx => H.firstOld.2 l (hl.trans h2) x hx⟩
  have newFirst : WeightedJetBound 2 nativeScale w.domain (fderiv ℝ (w.μ⁻¹ • w.Z)) hist.firsts :=
    ⟨H.firstDisplacement.1,fun l hl x hx => H.firstDisplacement.2 l (hl.trans h2) x hx⟩
  have before : JetBudget 1 nativeScale w.domain w.observations (frame.reader w.C) hist.reader :=
    ⟨H.oldReading.1.of_le (by exact_mod_cast order),H.oldReading.2.1,
      fun l hl x hx => H.oldReading.2.2 l (hl.trans order) x hx⟩
  obtain ⟨inc,_,absorbs⟩ := chooseRead w.μ v.μ_pos small w.domain w.observations v.openDomain v.observed
    w.old (w.μ⁻¹ • w.Z) (frame.reader w.C) H.nativeOldSmooth H.displacementSmooth H.lower
    oldFirst newFirst before H.normalReading
  let A := adjointColumn (p:=p) i
  let E := fun x => w.μ⁻¹ • (terminalCarrierReader w frame x-frame.reader w.C x)
  have paid : JetBudget 1 nativeScale w.domain w.observations E D_C := inc
  obtain ⟨smooth,z,one⟩ := project_one_jet v.openDomain v.observed paid A (adjointColumn_bound i) hy
  have eq : ν=fun x => gainedOldColumn frame w.C i x + w.μ • (A ∘ E) x := by
    funext x
    change terminalCarrierColumn w frame i x=_
    rw [← terminalCarrier_reader_column w frame v.μ_pos,← EuclideanSpace.basisFun_apply]
    rw [← adjoint_old_column frame w.C i x]
    change A (terminalCarrierReader w frame x) = A (frame.reader w.C x) +
      w.μ • A (w.μ⁻¹ • (terminalCarrierReader w frame x-frame.reader w.C x))
    rw [map_smul,smul_smul,mul_inv_cancel₀ v.μ_pos.ne',one_smul,map_sub]
    abel
  obtain ⟨smold,limit⟩ := prev i y hy
  have hd := smold.hasFDerivAt.add (smooth.hasFDerivAt.const_smul w.μ)
  have actual : HasFDerivAt ν
      (fderiv ℝ (gainedOldColumn frame w.C i) y + w.μ • fderiv ℝ (A ∘ E) y) y := by
    rw [eq]
    exact hd
  have normOld := old_column_norm H i (v.observed hy)
  have value : ‖ν y‖≤2 := by
    rw [eq]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos v.μ_pos]
      exact (add_le_add normOld ((mul_le_mul_of_nonneg_left z v.μ_pos.le).trans tiny)).trans
        (by norm_num))
  have derivative : ‖fderiv ℝ ν y‖≤2 := by
    rw [actual.fderiv]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos v.μ_pos]
      exact (add_le_add limit ((mul_le_mul_of_nonneg_left one v.μ_pos.le).trans tiny)).trans
        (by norm_num))
  have update : w.old+w.μ • (w.μ⁻¹ • w.Z)=w.old+w.Z := by
    rw [smul_smul,mul_inv_cancel₀ v.μ_pos.ne',one_smul]
  have absorb := absorbs y (v.observed hy)
  rw [update] at absorb
  have same : fderiv ℝ F y = fderiv ℝ (w.old+w.Z) y :=
    (centered.eventuallyEq_of_mem (v.openDomain.mem_nhds (v.observed hy))).fderiv_eq.trans
      (fderiv_sub_const shift)
  refine ⟨actual.differentiableAt,?_,value,derivative⟩
  rw [same]
  exact terminal_carrier_column_normal w frame v.μ_pos y absorb i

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
  have coeff : |C⁻¹-1|≤1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr invbound)]
    linarith [inv_pos.mpr cp]
  have eq : (fun y => 1-cut y+cut y/C)=(fun _ : X => (1:ℝ))+(C⁻¹-1) • cut := by
    funext y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [eq]
  exact (JetBudget.add opened inside one (JetBudget.const_smul opened inside _ paid)).le
    (add_le_add (le_refl (1:ℝ)) (mul_le_of_le_one_left paid.2.1 coeff))

/-- Pulling a gained axis into the observation window costs exactly one
width ratio. The two nonordinary kinds retain their unit gain. -/
theorem funded_material_column_price {m : ℕ} {Rest : Type*}
    (w : Win) (label : Fin m ⊕ (Unit ⊕ Rest)) (axis : X → Y) (χ : Fin m → X → ℝ)
    {r : Installation.TerminalMetricBudget.Scale} {U : Set X}
    (ratio : w.t = (w.scale:ℝ)/(r:ℝ)) (large : 1 ≤ w.C) (ho : IsOpen U)
    (sub : MapsTo w.point w.observations U) {axes cut : ℝ} (cutNN : 0 ≤ cut)
    (raw : JetBudget 1 r U (w.point '' w.observations) axis axes)
    (cuts : ∀ j, JetBudget 1 r U (w.point '' w.observations) (χ j) cut)
    (small : w.t * (2 * (1+cut) * axes) ≤ 1) :
    let gain : X → ℝ := match label with
      | .inl j => fun x => 1 - χ j x + χ j x / w.C
      | .inr _ => fun _ => 1
    let mat := fun x => gain x • axis x
    ∀ y ∈ w.observations, DifferentiableAt ℝ (mat ∘ w.point) y ∧
      ‖fderiv ℝ (mat ∘ w.point) y‖ ≤ 1 := by
  intro gain mat y hy
  have obs : w.point '' w.observations ⊆ U := by
    rintro z ⟨x,hx,rfl⟩
    exact sub hx
  have gPrice : JetBudget 1 r U (w.point '' w.observations) gain (1+cut) := by
    cases tag : label with
    | inl j => simpa only [gain, tag] using gain_material_price ho obs large (cuts j)
    | inr j =>
      have one : JetBudget 1 r U (w.point '' w.observations) (fun _ : X => (1:ℝ)) 1 := by
        refine ⟨contDiffOn_const,zero_le_one,?_⟩
        intro l hl x hx
        interval_cases l <;> simp [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one]
      simpa only [gain, tag] using one.le (show (1:ℝ) ≤ 1+cut by linarith)
  have full : JetBudget 1 r U (w.point '' w.observations) mat (2*(1+cut)*axes) := by
    simpa only [mat,pow_one] using JetBudget.smul ho obs gPrice raw
  have pull := affine_pull_first w ho sub full ratio hy
  exact ⟨pull.1,pull.2.trans small⟩

variable {M Rest : Type*} {m k : ℕ} [Fintype Rest] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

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
  let mat := fun x => gain x • axis x
  have pull : DifferentiableAt ℝ (mat ∘ w.point) y ∧ ‖fderiv ℝ (mat ∘ w.point) y‖ ≤ 1 :=
    funded_material_column_price w (names i) axis (fun j => χ j ∘ e.symm)
      ratio large ho sub cutNN (raw i) cuts small y hy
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
  exact pull.2

end Material

#print axioms exists_funded_low_shape_columns
#print axioms funded_recipe_old_columns
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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
    (he : ∀ i,ContDiffOn ℝ ∞ (materialEventPhase T base i) Ω) (hi : ∀ i,0 ≤ init i)
    (radius : ℝ) (hr : 0<radius) :
    ∃ Cmin≥(1:ℝ), ∀ C≥Cmin, ∀ hist : ShapePrices, ∃ η>(0:ℝ), ∃ δ>(0:ℝ),
    ∀ (wt : Ord→X→ℝ) (amp energy : X→ℝ) (ro : Ord→ℝ) (rp rt : ℝ),
    let data := { base with
      ordinaryWeight := wt, pulseAmplitude := amp, pulseEnergy := energy,
      ordinaryRatio := ro, pulseRatio := rp, terminalRatio := rt }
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
  obtain ⟨c,hc,buy⟩ := exists_funded_packet_jet_room (Donor:=Donor) (Copy:=Copy) (q:=q)
    J hJ j T base init K Ω hK hΩ hKΩ hp he hi radius hr
  refine ⟨c,hc,?_⟩
  intro C hC hist
  obtain ⟨η,hη,δ,hδ,run⟩ := buy C hC hist
  refine ⟨η,hη,δ,hδ,?_⟩
  intro wt amp energy ro rp rt data a b keep Tact start L recv pay phase strength old V obs w
  exact run wt amp energy ro rp rt a b keep w (fun x => terminalWeakReader (L x))
    (fun i x => terminalNamedAxis (L x) (recv i))
    (fun i => strength (recv i)) (fun i => phase (recv i)) rfl rfl rfl
    (fun x _ i => terminalNamedAxis_norm (L (w.point x)) (recv i.val))

end FourPart
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
