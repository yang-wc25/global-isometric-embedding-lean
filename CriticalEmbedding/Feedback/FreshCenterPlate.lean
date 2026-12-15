import CriticalEmbedding.Feedback.FreshCenterPatch
import CriticalEmbedding.Feedback.FreshRadialSweptCutoff
import CriticalEmbedding.Feedback.FreshCenterBank

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

section Native
open Module (Basis)
open MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ



set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "T₀" => ((ℝ × V) × X₀) × X₀

section Aperture
variable {U L₀ F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : U} {a : ℝ}

private theorem fresh_center_dilate (P : U →L[ℝ] L₀) (normP : ‖P‖ ≤ 1)
    {f : L₀ → F} {Ω L : Set L₀} (x : L₀) (w : Pos₀)
    (op : IsOpen Ω) (sub : L ⊆ Ω) (ht : x + (w:ℝ) • P t ∈ L)
    (sm : ContDiffOn ℝ ∞ f Ω) (price : WeightedJetBound m w L f a) :
    WeightedJetBound m w₁ {t} (fun z => f (x + (w:ℝ) • P z)) a := by
  refine ⟨price.1,?_⟩
  intro k hk z hz
  have zz : z = t := hz
  subst z
  let tr := fun y : L₀ => x+y
  let B := (w:ℝ) • P
  have smooth : ContDiffOn ℝ ∞ (f ∘ tr) (tr ⁻¹' Ω) :=
    sm.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h)
  have op' : IsOpen (tr ⁻¹' Ω) := op.preimage (continuous_const.add continuous_id)
  have hit : B t ∈ tr ⁻¹' Ω := sub ht
  have eq := B.iteratedFDerivWithin_comp_right smooth op'.uniqueDiffOn
    (op'.preimage B.continuous).uniqueDiffOn hit (by simp : (k:ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen k (op'.preimage B.continuous) hit,
    iteratedFDerivWithin_of_isOpen k op' hit] at eq
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k ((f ∘ tr) ∘ B) t‖ ≤ a
  rw [one_pow,one_mul,eq]
  apply ((iteratedFDeriv ℝ k (f ∘ tr) (B t)).norm_compContinuousLinearMap_le (fun _ => B)).trans
  have bound : ‖B‖ ≤ (w:ℝ) := by
    rw [show B = (w:ℝ) • P from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos w.property]
    exact mul_le_of_le_one_right w.property.le normP
  change ‖iteratedFDeriv ℝ k (fun y => f (x+y)) (B t)‖*(∏ _ : Fin k, ‖B‖) ≤ _
  rw [iteratedFDeriv_comp_add_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound _) (norm_nonneg _)).trans
    (price.2 k hk _ ht)

private theorem fresh_center_entry {I : Type*} [Fintype I]
    (Ω K : Set Z) (opΩ : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω)
    (f : I → Z → ℂ) (sf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    (m : ℕ) (R : ℝ) (rn : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (addr : U → Z) (O : Set U) (q : U), IsOpen O →
      q ∈ O → MapsTo addr O Ω → addr q ∈ K → ContDiffOn ℝ ∞ addr O →
      WeightedJetBound m w₁ {q} addr R →
      ∀ i, JetBudget m w₁ O {q} (fun z => f i (addr z)) A := by
  obtain ⟨C,cn,prices⟩ := exists_compact_coefficient_jet_price
    (fun _:I => K) (fun _ => ck) f
    (fun i z hz => (sf i).contDiffAt (opΩ.mem_nhds (sub hz))) 0 m
  refine ⟨(m.factorial:ℝ)*C*(1+((m:ℝ)+1)*R)^m,by positivity,?_⟩
  intro addr O q op hit inside live sm fee i
  refine ⟨((sf i).comp sm inside).of_le (by simp),by positivity,?_⟩
  intro k hk z hz
  have eq : z = q := hz
  subst z
  exact weighted_spatial_operator_comp_price addr (f i) op opΩ sm (sf i) q hit
    (mem_singleton q) (sub live) w₁ m R C fee
    (fun l hl => by simpa only [Nat.add_zero] using prices i l hl (addr q) live) k hk

end Aperture

/-- One genuine material plate, priced before the actual clock,
the observer, the installation, and the supporting measure.  The
ambient graph is already paid by fresh_center_funded. Only its actual
state map and the supporting density need rescaled parameter jets. -/
theorem fresh_center_plate (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω K : Set Z) (opΩ : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B R M : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : 0 ≤ R) (mn : 0 ≤ M) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀)
      (strength : X₀ → N₀ →L[ℝ] N₀) (O : Set X₀), IsOpen O →
      PhysicalShapeRowSource μ α G frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ G x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) →
      (∀ a : A₀, ForcingJet (m+1) w O O (fun x => nativeAmbientRows basis j μ G frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+1) w O O ((w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength a i) B) →
    ∀ (ψ : V → Z) (weight : V → ℝ) (P : Set V), IsOpen P → tsupport weight ⊆ P →
      MapsTo ψ P Ω → MapsTo ψ (tsupport weight) K → ContDiffOn ℝ ∞ ψ P →
      WeightedJetBound (m+1) w (tsupport weight) ψ R →
      ContDiffOn ℝ ∞ weight P → WeightedJetBound m w (tsupport weight) weight M →
    ∀ i l : I₀,
      let E := ratioReceiverEnergy basis j μ G frame strength
        (H ∘ ψ) (ξ ∘ ψ) (fs.map (fun f => f ∘ ψ)) (fun _ => (w:ℝ)) weight «D» i l
      (∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : V, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
      (∀ x ∈ O, ∀ p : V, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : V, ∀ Y : X₀, ∀ t ≤ m,
        ‖iteratedFDeriv ℝ t (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤
          C * Real.exp (-c*‖Y‖^2)) := by
  obtain ⟨_,_,_,_,_,_,g,gp,damp⟩ := native_compact_coframe_prices Ω K sub ck H ξ hH hξ.continuousOn symm positive
  have xx (a : I₀) : ContDiffOn ℝ ∞ (fun z => (ξ z (e₀ a):ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hξ.clm_apply (contDiffOn_const (c:=e₀ a)))
  obtain ⟨H₀,hn,mat⟩ := fresh_center_entry (U:=T₀) Ω K opΩ ck sub
    (fun i : I₀ × I₀ => fun z => H z i.1 i.2) (fun i => hH i.1 i.2) m R rn
  obtain ⟨X,un,lin⟩ := fresh_center_entry (U:=T₀) Ω K opΩ ck sub
    (fun i z => (ξ z (e₀ i):ℂ)) xx m R rn
  have buy (r : Fin fs.length) :=
    fresh_center_graph_price (k:=k) (V:=V) basis j H ξ (fs.get r) Ω K opΩ ck sub
      hH symm positive hξ (sf _ (List.get_mem _ _)) «D» (m+1) A B R an bn rn
  dsimp only at buy
  choose fees valid charge using buy
  let total := ∑ j, fees j
  have tn : 0 ≤ total := Finset.sum_nonneg (fun j _ => valid j)
  let cap := n*(«D»+1)
  let C := max 0 (freshCenterReadPrice m n fs.length cap H₀ X M total (2*g))
  refine ⟨2*g/2,by positivity,C,le_max_left _ _,?_⟩
  intro w small μ α G frame strength O op phys imm hf ht normal raw ψ weight P opP support
    maps compact sm prepaid sw chargeW i l E
  let rows := fs.map (fun f => f ∘ ψ)
  have sr (f) (hf : f∈rows) : SmoothColumnOn P f := by
    rcases List.mem_map.mp hf with ⟨g,hg,rfl⟩
    exact fun a b => (sf g hg a b).comp sm maps
  have side := fresh_center_joint (m:=m) basis j μ α G frame strength (H ∘ ψ) (ξ ∘ ψ) rows
    w weight «D» P O opP op phys imm hf ht normal
    (fun a b => (hH a b).comp sm maps) (hξ.comp sm maps)
    (fun _ hz => symm _ (maps hz)) (fun _ hz => positive _ (maps hz)) sw sr i l
    small support H₀ X M total (2*g) hn un mn tn (by positivity)
  have len : rows.length = fs.length := List.length_map _
  unfold C
  rw [← len]
  apply side

  intro x hx p h hh v hp Y q φ T U
  let mark : T₀ →L[ℝ] V := (ContinuousLinearMap.snd ℝ ℝ V).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × V) X₀).comp (ContinuousLinearMap.fst ℝ ((ℝ × V) × X₀) X₀))
  have np : ‖mark‖ ≤ 1 := by
    apply mark.opNorm_le_bound zero_le_one
    intro z
    rw [one_mul]
    exact (norm_snd_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
  let pos := fun z:T₀ => p + (w:ℝ) • z.1.1.2
  let obs := fun z:T₀ => x + (w:ℝ) • z.1.2
  let addr := fun z:T₀ => ψ (pos z)
  have hl : obs q = x := by simp [obs,q]
  have live : obs q ∈ O := hl.symm ▸ hx
  have pu : pos q ∈ P := support hp
  have inP : MapsTo pos U P := fun _ hz => hz.1.1.2
  have inO : MapsTo obs U O := fun _ hz => hz.1.2
  have inΩ : MapsTo addr U Ω := maps.comp inP
  have hit : q ∈ U := ⟨⟨⟨mem_univ _,pu⟩,live⟩,mem_univ _⟩
  have opU : IsOpen U :=
    (((isOpen_univ.prod opP).prod op).prod isOpen_univ).preimage
      (show Continuous φ by unfold φ freshCenterShift; fun_prop)
  have smp : ContDiffOn ℝ ∞ pos U := by unfold pos; fun_prop
  have sma : ContDiffOn ℝ ∞ addr U := sm.comp smp inP
  have pc : addr q ∈ K := compact hp
  have pp : WeightedJetBound (m+1) w₁ {q} addr R :=
    fresh_center_dilate (t:=q) mark np p w opP support hp sm prepaid
  have pp₀ : WeightedJetBound m w₁ {q} addr R :=
    ⟨pp.1,fun t ht => pp.2 t (ht.trans (Nat.le_succ m))⟩
  refine ⟨fun a b => mat addr U q opU hit inΩ pc sma pp₀ (a,b),
    lin addr U q opU hit inΩ pc sma pp₀, ⟨((sw.comp smp inP).of_le (by simp)), ?_⟩,?_,?_⟩
  · exact fresh_center_dilate (t:=q) mark np p w opP support hp sw chargeW
  · intro a u b
    obtain ⟨f,hf',eq⟩ := List.mem_map.mp (List.get_mem rows u.1)
    obtain ⟨r,er⟩ := List.mem_iff_get.mp hf'
    have slot : rows.get u.1 = fs.get r ∘ ψ := by rw [er]; exact eq.symm
    have query := charge r w small μ G frame strength a O O op Subset.rfl (raw a).1 (raw a).2
      ψ p x U q opU hit inO live inΩ pc sma pp u.2 b
    have fee : fees r ≤ total := Finset.single_le_sum (f:=fees)
      (fun i _ => valid i) (Finset.mem_univ r)
    dsimp only [T]
    rw [slot]
    exact query.le fee
  · have floor := (damp (addr q) pc).2.2.2 Y
    rw [mul_assoc (2:ℝ) g]
    exact mul_le_mul_of_nonneg_left floor (by norm_num)


open Metric
/-- Sweep the *same* angular history over the real material aperture.
The cut is bought before the installation, its jets are paid on the
joint scale, and the uncut response agrees as a germ on every used ray. -/
theorem fresh_center_swept (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω K : Set Z) (opΩ : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B R : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : 0 ≤ R) 
    (P Q : Set V) (pc : IsCompact P) (qo : IsOpen Q) (pq : P ⊆ Q) :
    ∃ χ : X₀ × V → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀)
      (strength : X₀ → N₀ →L[ℝ] N₀) (O : Set X₀), IsOpen O →
      PhysicalShapeRowSource μ α G frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ G x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) →
      (∀ a : A₀, ForcingJet (m+1) w O O (fun x => nativeAmbientRows basis j μ G frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+1) w O O ((w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength a i) B) →
    ∀ (ψ : X₀ × V → Z) (o : X₀) (r t : ℝ), (w:ℝ) ≤ r → (w:ℝ) ≤ t →
    let U := ball o r ×ˢ ((fun u : V => t⁻¹ • u) ⁻¹' Q)
    let weight := fun p : X₀ × V => χ (r⁻¹ • (p.1-o),t⁻¹ • p.2)
    MapsTo ψ U K → ContDiffOn ℝ ∞ ψ U → WeightedJetBound (m+1) w U ψ R →
    ∀ i l : I₀,
      let eval₀ := ratioReceiverEnergy basis j μ G frame strength
        (H ∘ ψ) (ξ ∘ ψ) (fs.map (fun f => f ∘ ψ)) (fun _ => (w:ℝ))
      let E := eval₀ weight «D» i l
      (∀ z : X₀ × V, z.1 ∈ closedBall o (3*r/4) → t⁻¹ • z.2 ∈ P →
        ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] eval₀ (fun _ => 1) «D» i l) ∧
      (∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X₀ × V, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
      (∀ x ∈ O, ∀ p : X₀ × V, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X₀ × V, ∀ Y : X₀, ∀ t ≤ m,
        ‖iteratedFDeriv ℝ t (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤
          C * Real.exp (-c*‖Y‖^2)) := by
  obtain ⟨χ,sχ,range,buy⟩ := freshRadial_swept_cutoff (V:=X₀) P Q pc qo pq
  obtain ⟨M,mn,quote⟩ := buy m
  obtain ⟨c,cp,C,cn,pay⟩ := fresh_center_plate (V:=X₀ × V) (k:=k)
    basis j H ξ fs Ω K opΩ ck sub hH symm positive hξ sf «D» m A B R M an bn rn mn
  refine ⟨χ,sχ,range,c,cp,C,cn,?_⟩
  intro w small μ α G frame strength O op phys imm hf ht normal raw ψ o r t wr wt
    U weight hit smooth rate i l eval₀ E
  obtain ⟨reg,supp,core,bound⟩ := quote (w:ℝ) r t w.property wr wt o
  have inside : tsupport weight ⊆ U := fun z hz => supp z hz
  have opU : IsOpen U := isOpen_ball.prod (qo.preimage (continuous_const.smul continuous_id))
  have lifted : WeightedJetBound (m+1) w (tsupport weight) ψ R :=
    ⟨rate.1,fun i hi z hz => rate.2 i hi z (inside hz)⟩
  have fee : WeightedJetBound m w (tsupport weight) weight M :=
    ⟨mn,fun i hi z _ => bound i hi z⟩
  refine ⟨?_,pay w small μ α G frame strength O op phys imm hf ht normal raw ψ weight U opU inside
    (fun _ hz => sub (hit hz)) (fun _ hz => hit (inside hz)) smooth lifted reg.contDiffOn fee i l⟩
  intro z hz gz h x Y
  have germ : ∀ᶠ u : ((ℝ × (X₀ × V)) × X₀) × X₀ in 𝓝 (((h,z),x),Y), weight u.1.1.2 = 1 :=
    (show ContinuousAt (fun u:((ℝ × (X₀ × V)) × X₀) × X₀ => u.1.1.2)
      (((h,z),x),Y) by fun_prop).eventually (core z hz gz)
  filter_upwards [germ] with t ht
  simp only [E,eval₀,ratioReceiverEnergy,mixedSlowEnergy,ht]

end Native
#print axioms fresh_center_plate
#print axioms fresh_center_swept
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
