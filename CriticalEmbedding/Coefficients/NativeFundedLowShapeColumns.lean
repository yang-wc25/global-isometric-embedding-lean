import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse

/-! The low comparison radius is fixed at two. The original column is
the gained transported unit axis of the old frame. The change to the
terminal column carries a factor of the actual terminal amplitude. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open scoped ContDiff BigOperators Topology InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section Smooth

open Endpoint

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

#print axioms exists_funded_smoothed_jet_room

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

end Material

#print axioms funded_material_column_price
#print axioms exists_funded_low_shape_columns
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
