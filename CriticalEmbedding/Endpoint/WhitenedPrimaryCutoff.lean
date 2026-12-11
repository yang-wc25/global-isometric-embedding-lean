import CriticalEmbedding.Endpoint.PhysicalPrimaryStressBudget

/-!
# The original spatial cutoff on a primary in real coframe coordinates

The cutoff reads the physical offset about the marked site. Its derivative
acts on the two physical covector components before Riesz reconstruction.
The same original Gaussian controls the commutator. The polynomial reads
the whitened offset, and every slot of its spatial jet pays the forward
coframe norm. Angle, center, and central weights are fixed while taking
these observation derivatives.
-/
noncomputable section

open Set Filter Metric MvPolynomial Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology Matrix ComplexOrder
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance wpcChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance wpcChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Pos" => {r : ℝ // 0<r}
local notation "Col₀" => Fin n → MvPolynomial (Fin n) ℂ

/-- The truncation on the observation variable of one already selected
physical site. Its argument is in the original chart. -/
def observationCut (χ : X₀ → ℝ) (z : X₀) (d ρ : ℝ) (y : X₀) : ℝ :=
  χ (ρ • primaryOffset z d y)

theorem observationCut_smooth (χ : X₀ → ℝ) (smooth : ContDiff ℝ ∞ χ) (z : X₀) (d ρ : ℝ) :
    ContDiff ℝ ∞ (observationCut χ z d ρ) :=
  smooth.comp (((contDiff_id.sub contDiff_const).const_smul d⁻¹).const_smul ρ)

/-- Pulling the physical cutoff through the root transforms its argument
by the inverse root, even though the polynomial reads the forward root. -/
theorem observationCut_coframe (χ : X₀ → ℝ) (W : X₀ ≃L[ℝ] X₀) (z x : X₀) (d ρ : ℝ) :
    observationCut (χ ∘ W.symm) (W z) d ρ (W x)=observationCut χ z d ρ x := by
  simp only [observationCut,primaryOffset,Function.comp_apply,map_smul,map_sub,W.symm_apply_apply]

private theorem pointJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (v : Pos) (O : Set X₀) (x : X₀) (f : X₀ → V) (C : ℝ)
    (regular : ContDiffOn ℝ ∞ f O) (hC : 0≤C)
    (fee : ∀ i≤J,(v:ℝ)^i*‖iteratedFDeriv ℝ i f x‖≤C) : ForcingJet J v O {x} f C := by
  refine ⟨regular,regular.of_le (by simp),hC,?_⟩
  intro i hi y hy
  have h : y=x := mem_singleton_iff.mp hy
  subst y
  exact fee i hi

/-- Value and gradient prices of the very same compact truncation.
The gradient has cost ρ/d, including at ρ=0. -/
theorem exists_observation_cut_prices (χ : X₀ → ℝ) (compact : HasCompactSupport χ)
    (smooth : ContDiff ℝ ∞ χ) (J : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ z x : X₀,∀ v d : Pos,(v:ℝ)≤d → ∀ ρ∈Icc (0:ℝ) 1,
      ForcingJet J v univ {x} (observationCut χ z d ρ) A ∧
      ForcingJet J v univ {x} (fderiv ℝ (observationCut χ z d ρ)) ((ρ/(d:ℝ))*A) := by
  obtain ⟨«D»,hD,grad⟩ := exists_native_cutoff_first_price χ compact smooth J
  obtain ⟨B,base⟩ := growingPrimary_cutoff_price χ compact smooth 0
  let A := max «D» (B:ℝ)
  have dA : «D»≤A := le_max_left .. 
  have bA : (B:ℝ)≤A := le_max_right ..
  have pos : 0≤A := hD.trans dA
  refine ⟨A,pos,?_⟩
  intro z x v d vd ρ hρ
  have raw := grad z x v d vd ρ hρ
  have r : 0≤ρ/(d:ℝ) := div_nonneg hρ.1 d.property.le
  have r1 : (v:ℝ)*(ρ/(d:ℝ))≤1 := by
    calc
      _ ≤ (d:ℝ)*(ρ/(d:ℝ)) := mul_le_mul_of_nonneg_right vd r
      _ = ρ := by field_simp [d.property.ne']
      _ ≤ 1 := hρ.2
  refine ⟨pointJet J v univ x _ A (observationCut_smooth χ smooth z d ρ).contDiffOn pos ?_,
    raw.increase (mul_le_mul_of_nonneg_left dA r)⟩
  intro i hi
  cases i with
  | zero =>
    have price := (base 1 (by simp) univ).budget.2.2 0 le_rfl
      (ρ • primaryOffset z d x) (mem_univ _)
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,one_smul,observationCut] using price.trans bA
  | succ i =>
    have price := raw.budget.2.2 i (by omega) x (mem_singleton _)
    change (v:ℝ)^i*‖iteratedFDeriv ℝ i (fderiv ℝ (observationCut χ z d ρ)) x‖≤_ at price
    rw [norm_iteratedFDeriv_fderiv] at price
    calc
      _ = (v:ℝ)*((v:ℝ)^i*‖iteratedFDeriv ℝ (i+1) (observationCut χ z d ρ) x‖) := by rw [pow_succ]; ring
      _ ≤ (v:ℝ)*((ρ/(d:ℝ))*«D») := mul_le_mul_of_nonneg_left price v.property.le
      _ ≤ A := by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left hD r1).trans dA

/-- Leave enough moments of the original Gaussian to absorb the actual
growth of the whitened finite polynomial. This fee is chosen for the
whole compact material set before the transition or any late scale. -/
theorem exists_physical_annular_carrier {P : Type*} [TopologicalSpace P] (K : Set P) (compact : IsCompact K)
    (H : P → Matrix I₀ I₀ ℂ) (ξ : P → StrongDual ℝ X₀) (regH : ∀ i j,ContinuousOn (fun p => H p i j) K)
    (regξ : ContinuousOn ξ K) (symm : ∀ p∈K,(H p).transpose=H p)
    (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef) (J N «D» : ℕ) :
    ∃ c : ℝ,0<c ∧ ∃ B : ℝ,0<B ∧ ∀ p∈K,∀ z x : X₀,∀ v d : Pos,
      (d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 → ∀ ρ : ℝ,0≤ρ → 1≤‖ρ • primaryOffset z d x‖ →
      let Y := primaryOffset z d x
      ForcingJet J v univ {x} (primaryCarrier (H p) (ξ p) z d)
        (ρ^N*(B*Real.exp (-c*‖Y‖^2))/(1+‖Y‖)^«D») := by
  obtain ⟨c,hc,B,hB,all⟩ := exists_compact_primaryCarrier_moments K compact H ξ regH regξ symm pos J (N+«D»)
  refine ⟨c,hc,B,hB,?_⟩
  intro p hp z x v d d1 native ρ hr outside Y
  let r := 1+‖Y‖
  have positive : 0<r := by dsimp only [r]; positivity
  have one : 1≤ρ*r := by
    have h : 1≤ρ*‖Y‖ := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] using outside
    dsimp only [r]
    nlinarith
  apply pointJet J v univ x _ _ (primaryCarrier_smooth ..).contDiffOn (by positivity)
  intro i hi
  let V := (v:ℝ)^i*‖iteratedFDeriv ℝ i (primaryCarrier (H p) (ξ p) z d) x‖
  have nonneg : 0≤V := mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)
  have paid : r^(N+«D»)*V≤B*Real.exp (-c*‖Y‖^2) :=
    all p hp z x d v d.property d1 v.property native i hi
  apply (le_div_iff₀ (pow_pos positive «D»)).2
  calc
    V*r^«D» ≤ (ρ*r)^N*(V*r^«D») := le_mul_of_one_le_left (mul_nonneg nonneg (pow_nonneg positive.le _)) (one_le_pow₀ one)
    _ = ρ^N*(r^(N+«D»)*V) := by rw [mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left paid (pow_nonneg hr _)

def coframeGrowth (W : X₀ ≃L[ℝ] X₀) : ℝ := max 1 (Real.sqrt 2*‖W.toContinuousLinearMap‖)

theorem normalized_coframe_growth (W : X₀ ≃L[ℝ] X₀) (z x : X₀) (d : ℝ) :
    1+‖primaryNormalized 1 (W z) d (W x)‖≤coframeGrowth W*(1+‖primaryOffset z d x‖) := by
  have eq : primaryNormalized 1 (W z) d (W x)=Real.sqrt 2 • W (primaryOffset z d x) := by
    simp only [primaryNormalized,primaryOffset,mul_one,map_smul,map_sub]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have bound := mul_le_mul_of_nonneg_left (W.toContinuousLinearMap.le_opNorm (primaryOffset z d x)) (Real.sqrt_nonneg 2)
  have w : Real.sqrt 2*‖W.toContinuousLinearMap‖≤coframeGrowth W := le_max_right ..
  have rest := mul_le_mul_of_nonneg_right w (norm_nonneg (primaryOffset z d x))
  have one : 1≤coframeGrowth W := le_max_left ..
  change 1+Real.sqrt 2*‖W.toContinuousLinearMap (primaryOffset z d x)‖≤_
  linarith [show Real.sqrt 2*(‖W.toContinuousLinearMap‖*‖primaryOffset z d x‖)=
    (Real.sqrt 2*‖W.toContinuousLinearMap‖)*‖primaryOffset z d x‖ by ring,
    show coframeGrowth W*(1+‖primaryOffset z d x‖)=coframeGrowth W+
      coframeGrowth W*‖primaryOffset z d x‖ by ring]

def pulledPrimary (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z : X₀) (d : ℝ) (vs : List Col₀) (y : X₀) : Fin n → ℂ :=
  let W := physicalCoframe H symm pos
  finitePrimaryCovector 1 (whitenedHessian H) (ξ.comp W.symm.toContinuousLinearMap) (W z) d vs (W y)

theorem pulledPrimary_smooth (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z : X₀) (d : ℝ) (vs : List Col₀) (i : Fin n) :
    ContDiff ℝ ∞ (fun y => pulledPrimary H symm pos ξ z d vs y i) :=
  (finitePrimaryCovector_smooth_component 1 (whitenedHessian H)
    (ξ.comp (physicalCoframe H symm pos).symm.toContinuousLinearMap) ((physicalCoframe H symm pos) z) d vs i).comp
    (physicalCoframe H symm pos).toContinuousLinearMap.contDiff

/-- Separate the same original complex carrier from the same pulled
polynomial. This is an identity of functions of the physical observer. -/
theorem pulledPrimary_scalar (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z : X₀) (d : ℝ) (vs : List Col₀) (i : Fin n) (y : X₀) :
    let W := physicalCoframe H symm pos
    pulledPrimary H symm pos ξ z d vs y i =
      (d:ℂ)^4*primaryCarrier H ξ z d y*waveValue (d:ℂ)
        (fun f => primaryAmplitude 1 (W z) d (f i) (W y)) vs := by
  intro W
  rw [pulledPrimary,finitePrimaryCovector_apply,primaryCarrier_whitened H symm pos ξ z y d] <;> rfl

/-- Per-channel fee after cancelling the polynomial growth with the
reserved moments of the original anisotropic Gaussian. -/
def physicalAnnulusPrice (W : X₀ ≃L[ℝ] X₀) (J N «D» length : ℕ)
    (d ρ B c A : ℝ) (Y : X₀) : ℝ :=
  d^4*((2:ℝ)^J*(ρ^N*(B*Real.exp (-c*‖Y‖^2)))*
    ((max 1 ‖W.toContinuousLinearMap‖)^J*
      (length*((max 1 (Real.sqrt (2*(1:ℝ))))^J*(A*(coframeGrowth W)^«D»)))))

theorem pulledPrimary_annular_component (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H)
    (pos : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X₀) (z x : X₀) (v d b : Pos)
    (vd : (v:ℝ)≤d) (db : (d:ℝ)≤b) (J N «D» : ℕ) (ρ B c A : ℝ) (hr : 0≤ρ) (hB : 0≤B) (hA : 0≤A)
    (vs : List Col₀) :
    let W := physicalCoframe H symm pos
    let Y := primaryOffset z d x
    let u := primaryNormalized 1 (W z) d (W x)
    let F := A*(1+‖u‖)^«D»
    (∀ f∈normalizeHistory ((b:ℝ):ℂ) vs,∀ i,
      SpatialObserverJet J u (fun y => eval (fun l => (y l:ℂ)) (f i)) F) →
    ForcingJet J v univ {x} (primaryCarrier H ξ z d) (ρ^N*(B*Real.exp (-c*‖Y‖^2))/(1+‖Y‖)^«D») →
    ∀ i,ForcingJet J v univ {x} (fun y => pulledPrimary H symm pos ξ z d vs y i)
      (physicalAnnulusPrice W J N «D» vs.length d ρ B c A Y) := by
  intro W Y u F amp phase i
  let a := fun y => waveValue ((d:ℝ):ℂ) (fun f => primaryAmplitude 1 (W z) d (f i) y) vs
  let r := 1+‖Y‖
  have rpos : 0<r := by dsimp [r]; positivity
  have hF : 0≤F := mul_nonneg hA (pow_nonneg (by positivity) _)
  have east := finite_covector_amplitude_jet 1 (W z) (W x) v d b db vd J F hF vs i (fun f hf => amp f hf i)
  have pulled := coframe_forcing_jet W J v univ x a _ east
  simp only [preimage_univ] at pulled
  have both := ForcingJet.bilinear isOpen_univ (subset_univ _) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) phase pulled
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^4) both
  have power := pow_le_pow_left₀ (show 0≤1+‖u‖ by positivity) (normalized_coframe_growth W z x d) «D»
  have fg : F≤(A*(coframeGrowth W)^«D»)*r^«D» := by
    simpa only [F,mul_pow,mul_assoc,r] using mul_le_mul_of_nonneg_left power hA
  apply ForcingJet.congr isOpen_univ (subset_univ _) (scaled.increase ?_) ?_
  · rw [abs_of_nonneg (pow_nonneg d.property.le _)]
    unfold physicalAnnulusPrice
    calc
      _ ≤ (d:ℝ)^4*((2:ℝ)^J*(ρ^N*(B*Real.exp (-c*‖Y‖^2))/r^«D»)*
          ((max 1 ‖W.toContinuousLinearMap‖)^J*(vs.length*((max 1 (Real.sqrt (2*(1:ℝ))))^J*((A*(coframeGrowth W)^«D»)*r^«D»))))) := by
        gcongr <;> first | exact fg | positivity
      _ = _ := by field_simp [pow_ne_zero «D» rpos.ne'] <;> ring
  · intro y _
    change pulledPrimary H symm pos ξ z d vs y i = _
    rw [pulledPrimary_scalar]
    simp only [Function.comp_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,
      ContinuousLinearMap.mul_apply',a,W,mul_assoc]

def channelRead : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

def covectorChannel (i : Bool) (f : X₀ → Fin n → ℂ) : X₀ → X₀ :=
  primaryRealCovector (fun y a => channelRead i (f y a))

@[simp] theorem covectorChannel_false (f : X₀ → Fin n → ℂ) :
    covectorChannel false f=primaryRealPart f := rfl

@[simp] theorem covectorChannel_true (f : X₀ → Fin n → ℂ) :
    covectorChannel true f=primaryImagPart f := rfl

theorem covectorChannel_smooth (i : Bool) (f : X₀ → Fin n → ℂ) (reg : ∀ a,ContDiff ℝ ∞ (fun y => f y a)) :
    ContDiff ℝ ∞ (covectorChannel i f) := by
  cases i
  · exact primaryRealPart_smooth f reg
  · exact primaryImagPart_smooth f reg

def channelBasisPrice (n : ℕ) (i : Bool) : ℝ :=
  ∑ a : Fin n,‖((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ a)).comp (channelRead i)‖

private theorem channelBasisPrice_nonnegative (n : ℕ) (i : Bool) : 0≤channelBasisPrice n i :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem covectorChannel_jet (i : Bool) (f : X₀ → Fin n → ℂ) (J : ℕ) (v : Pos) (O : Set X₀)
    (op : IsOpen O) (x : X₀) (hx : x∈O) (C : ℝ)
    (entries : ∀ a,ForcingJet J v O {x} (fun y => f y a) C) :
    ForcingJet J v O {x} (covectorChannel i f) (channelBasisPrice n i*C) := by
  let L := fun a : Fin n => ((ContinuousLinearMap.id ℝ ℝ).smulRight (e₀ a)).comp (channelRead i)
  have sum := ForcingJet.sum op (singleton_subset_iff.mpr hx) Finset.univ
    (fun a y => L a (f y a)) (fun a => ‖L a‖*C)
    (fun a _ => ForcingJet.linear op (singleton_subset_iff.mpr hx) (L a) (entries a))
  rw [channelBasisPrice, Finset.sum_mul]
  exact sum

/-- Fee of the physical commutator as a functional on the original stress
space. Both channels obey this formula, using their own fixed synthesis
operators. The second derivative scale is implicit only in the native
width v≤d², while the cutoff gradient costs ρ/d. -/
def whitenedCutStressPrice {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (W : X₀ ≃L[ℝ] X₀) (J N «D» length : ℕ) (i : Bool)
    (d ρ B c A cut : ℝ) (Y : X₀) : ℝ :=
  ‖integerFeedbackStressRead j‖*((2:ℝ)^J*((ρ/d)*cut)*
    (channelBasisPrice n i*physicalAnnulusPrice W J N «D» length d ρ B c A Y))

private theorem physicalAnnulusPrice_nonnegative (W : X₀ ≃L[ℝ] X₀) (J N «D» length : ℕ)
    (d ρ B c A : ℝ) (Y : X₀) (hr : 0≤ρ) (hB : 0≤B) (hA : 0≤A) :
    0≤physicalAnnulusPrice W J N «D» length d ρ B c A Y := by
  unfold physicalAnnulusPrice coframeGrowth
  positivity

/-- Buy the original cutoff and all its true annular stress rows. F is the
coefficient-box constant of the selected list, before its observation
growth. No spatial derivative bound for a cut stress or a cut covector is
supplied. The same kernel matrix H is used for the compact phase purchase
and the whitening of the amplitudes. -/
theorem exists_whitened_cut_stress {P S : Type*} [TopologicalSpace P]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (K : Set P) (ck : IsCompact K) (H : P → Matrix I₀ I₀ ℂ) (ξ : P → StrongDual ℝ X₀)
    (regH : ∀ i j,ContinuousOn (fun p => H p i j) K) (regξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (χ : X₀ → ℝ) (compact : HasCompactSupport χ)
    (smooth : ContDiff ℝ ∞ χ) (plateau : ∀ y : X₀,‖y‖<1 → χ y=1) (J N «D» : ℕ) :
    ∃ c : ℝ,0<c ∧ ∃ B : ℝ,0<B ∧ ∃ cut : ℝ,0≤cut ∧ ∀ p (hp : p∈K),∀ z x : X₀,∀ v d b : Pos,
      (d:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 → ∀ ρ∈Icc (0:ℝ) 1,∀ vs : List Col₀,∀ A : ℝ,0≤A →
      let W := physicalCoframe (H p) (symm p hp) (pos p hp)
      let Y := primaryNormalized 1 (W z) d (W x)
      let c₀ := pulledPrimary (H p) (symm p hp) (pos p hp) (ξ p) z d vs
      let θ := observationCut χ z d ρ
      (∀ f∈normalizeHistory ((b:ℝ):ℂ) vs,∀ a,SpatialObserverJet J Y
        (fun y => eval (fun i => (y i:ℂ)) (f a)) (A*(1+‖Y‖)^«D»)) →
      ForcingJet J v univ {x} θ cut ∧ ∀ i : Bool,ForcingJet J v univ {x}
        (cutoffStress j θ (covectorChannel i c₀))
        (whitenedCutStressPrice j W J N «D» vs.length i d ρ B c A cut (primaryOffset z d x)) := by
  obtain ⟨c,hc,B,hB,phase⟩ := exists_physical_annular_carrier K ck H ξ regH regξ symm pos J N «D»
  obtain ⟨cut,hcut,all⟩ := exists_observation_cut_prices χ compact smooth J
  refine ⟨c,hc,B,hB,cut,hcut,?_⟩
  intro p hp z x v d b d1 db native ρ hr vs A hA W Y c₀ θ amp
  have vd : (v:ℝ)≤d := native.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr d1)])
  have purchased := all z x v d vd ρ hr
  refine ⟨purchased.1,?_⟩
  intro i
  let fee := whitenedCutStressPrice j W J N «D» vs.length i d ρ B c A cut (primaryOffset z d x)
  by_cases inner : ‖ρ • primaryOffset z d x‖<1
  · have cont : Continuous (fun y : X₀ => ρ • primaryOffset z d y) :=
      ((continuous_id.sub continuous_const).const_smul (d:ℝ)⁻¹).const_smul ρ
    have patch : ∀ᶠ y in 𝓝 x,‖ρ • primaryOffset z d y‖<1 :=
      cont.norm.continuousAt.eventually_lt continuousAt_const inner
    have vanishes : cutoffStress j θ (covectorChannel i c₀)=ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [patch] with y hy
      apply cutoffStress_constant_germ j θ (covectorChannel i c₀)
      exact (cont.norm.continuousAt.eventually_lt continuousAt_const hy).mono (fun u hu => plateau _ hu)
    have sc := observationCut_smooth χ smooth z d ρ
    have sh := covectorChannel_smooth i c₀ (pulledPrimary_smooth (H p) (symm p hp) (pos p hp) (ξ p) z d vs)
    have reg : ContDiff ℝ ∞ (cutoffStress j θ (covectorChannel i c₀)) :=
      (integerFeedbackStressRead j).contDiff.comp
        ((cutoffSymmetricProduct.contDiff.comp (sc.fderiv_right (by simp))).clm_apply sh)
    have ha := physicalAnnulusPrice_nonnegative W J N «D» vs.length d ρ B c A (primaryOffset z d x) hr.1 hB.le hA
    have pc := channelBasisPrice_nonnegative n i
    have nonneg : 0 ≤ fee :=
      mul_nonneg (norm_nonneg (integerFeedbackStressRead j))
        (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (div_nonneg hr.1 d.property.le) hcut))
          (mul_nonneg pc ha))
    apply pointJet J v univ x _ fee reg.contDiffOn nonneg
    intro k _
    rw [(vanishes.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact nonneg
  · have cap := phase p hp z x v d d1 native ρ hr.1 (le_of_not_gt inner)
    have scalar := pulledPrimary_annular_component (H p) (symm p hp) (pos p hp) (ξ p) z x v d b vd db J N «D»
      ρ B c A hr.1 hB.le hA vs amp cap
    have raw := covectorChannel_jet i c₀ J v univ isOpen_univ x (mem_univ _) _ scalar
    exact cutoffStress_jet j θ (covectorChannel i c₀) J v univ {x} isOpen_univ (subset_univ _) _ _
      purchased.2 raw

section Metric

variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- This identity differentiates the Gram metric of the genuinely
reconstructed cut position. The argument of the extra stress is the
Riesz-projected tensor because the cutoff acts before reconstruction. -/
theorem cut_primary_metric_variation (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (σ α : ℝ) (nonzero : σ≠0)
    (G : X₀ → Y₀) (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (χ : X₀ → ℝ) (C : X₀ → X₀) (O : Set X₀) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hχ : ContDiffOn ℝ ∞ χ O) (hC : ContDiffOn ℝ ∞ C O)
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (y : X₀) (hy : y∈O) (u w : X₀) :
    let B := physicalMaterialShapeRow j σ G frame strength y
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
    let t := j.symm (symmetricSquareProduct X₀ u w)
    let V := reconstructedPosition j σ G C frame strength
    let Vχ := reconstructedPosition j σ G (fun x => χ x • C x) frame strength
    primaryMetricVariation G Vχ u w y = χ y*primaryMetricVariation G V u w y+
      (2*σ)*cutoffStress j χ C y (t-R (B t)) := by
  intro B R t V Vχ
  have cut := (original_primary_metric_cutoff j σ α nonzero G χ C frame strength op phys imm hχ hC hf hs normal).2 y hy u w
  have base := (original_primary_metric_projection j σ α nonzero G C frame strength op phys imm hC hf hs normal).2 y hy u w
  change deriv _ 0=_*deriv _ 0+_
  rw [cut.2.deriv,base.2.deriv]
  ring

/-- On a compact physical buffer buy the whole Riesz kernel projector
before any tangent pair. Each later tensor costs its norm exactly once. -/
theorem compact_primary_projection_price (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (σ α : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k) (O K : Set X₀)
    (op : IsOpen O) (ck : IsCompact K) (sub : K⊆O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (J : ℕ) :
    let B := physicalMaterialShapeRow j σ G frame strength
    let R := fun y => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B y)
    ∃ P : ℝ,0≤P ∧ ∀ x∈K,∀ v : Pos,(v:ℝ)≤1 → ∀ t : S,
      ForcingJet J v O {x} (fun y => t-R y (B y t)) (‖t‖*P) := by
  intro B R
  let Q := fun y => ContinuousLinearMap.id ℝ S-(R y).comp (B y)
  have g : ContDiffOn ℝ ∞ G O := fun y hy => (phys.regular y hy).contDiffWithinAt
  have raw : ContDiffOn ℝ ∞ B O := by
    apply physicalMaterialShapeRow_smooth j σ G frame strength
    intro i
    apply contDiffOn_infty.mpr
    intro h
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow σ G _ op h
      (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
      (fun y hy => normal y hy _)
  have inverse : ContDiffOn ℝ ∞ R O := (contMDiffOn_metricRowRightInverse
    (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) B contMDiffOn_const
    raw.contMDiffOn (fun _ _ q hq => real_inner_self_pos.mpr hq) (phys.material_onto j)).contDiffOn
  have reg : ContDiffOn ℝ ∞ Q O := contDiffOn_const.sub (inverse.clm_comp raw)
  obtain ⟨P,hP,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => K) (fun _ => ck)
    (fun _ => Q) (fun _ y hy => reg.contDiffAt (op.mem_nhds (sub hy))) 0 J
  refine ⟨P,hP,?_⟩
  intro x hx v small t
  have full : ForcingJet J v O {x} Q P := by
    apply pointJet J v O x Q P reg hP
    intro h hh
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le small)).trans
      (by simpa only [Nat.add_zero] using cap () h hh x hx)
  let ev := ContinuousLinearMap.apply ℝ S t
  have bound : ‖ev‖≤‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun L => (L.le_opNorm t).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear op (singleton_subset_iff.mpr (sub hx)) ev full).increase (mul_le_mul_of_nonneg_right bound hP)

private theorem windowJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : X₀} {J : ℕ} {v : Pos}
    {O : Set X₀} {f : X₀ → V} {price : ℝ} (h : ForcingJet J v univ {x} f price) : ForcingJet J v O {x} f price :=
  ⟨h.smooth.mono (subset_univ _),h.budget.1.mono (subset_univ _),h.budget.2⟩

/-- Product and evaluation of the actual two fields in the cut metric
identity. Both inputs on the right are obtained above from the uncut
kernel problem and the differentiated cutoff. -/
theorem cut_primary_metric_jet (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (σ α : ℝ) (nonzero : σ≠0)
    (G : X₀ → Y₀) (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (θ : X₀ → ℝ) (C : X₀ → X₀) (O : Set X₀) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hC : ContDiffOn ℝ ∞ C O)
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (u w x : X₀) (hx : x∈O) (v : Pos) (J : ℕ) (cut base tail geom : ℝ) :
    let B := physicalMaterialShapeRow j σ G frame strength
    let R := fun y => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B y)
    let t := j.symm (symmetricSquareProduct X₀ u w)
    let V := reconstructedPosition j σ G C frame strength
    ForcingJet J v O {x} θ cut → ForcingJet J v O {x} (primaryMetricVariation G V u w) base →
    ForcingJet J v O {x} (cutoffStress j θ C) tail → ForcingJet J v O {x} (fun y => t-R y (B y t)) geom →
    ForcingJet J v O {x} (primaryMetricVariation G (reconstructedPosition j σ G (fun y => θ y • C y) frame strength) u w)
      ((2:ℝ)^J*cut*base+|2*σ| * ((2:ℝ)^J*tail*geom)) := by
  intro B R t V cutJet uncut raw geometry
  have sub := singleton_subset_iff.mpr hx
  have main := ForcingJet.product op sub cutJet uncut
  have extra := ForcingJet.bilinear op sub (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
    ContinuousLinearMap.norm_id_le raw geometry
  apply ForcingJet.congr op sub (ForcingJet.add op sub main (ForcingJet.scale op sub (2*σ) extra))
  intro y hy
  exact cut_primary_metric_variation j σ α nonzero G frame strength θ C O op phys imm
    cutJet.smooth hC hf hs normal y hy u w

end Metric

section Material

variable {k : ℕ} {S M κ Θ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype κ] [TopologicalSpace Θ]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable (D₀ : NormalMeanChart S k F e σ)

/-- Uniform annular purchase on the original finite-dimensional material
menu, followed by the true local Riesz geometry at the selected site. The
coefficient menu and cancellation belong to one list. The only two
spatial sources on the final right hand side are its uncut stress and its
differentiated observation cutoff. -/
theorem exists_material_cut_metric_native_price (J s N «D» : ℕ) (K : Set Θ) (ck : IsCompact K)
    (H : Θ → Matrix I₀ I₀ ℂ) (ξ : Θ → StrongDual ℝ X₀) (regH : ∀ i j,ContinuousOn (fun p => H p i j) K)
    (regξ : ContinuousOn ξ K) (symm : ∀ p∈K,(H p).transpose=H p)
    (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X₀ → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (plateau : ∀ y : X₀,‖y‖<1 → χ y=1) (α : ℝ) (nonzero : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) D₀.frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) D₀.domain)
    (imm : ∀ y∈D₀.domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) y)) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    ∃ C : ℝ,0<C ∧ ∃ c : ℝ,0<c ∧ ∃ B : ℝ,0<B ∧ ∃ cut : ℝ,0≤cut ∧
    ∀ p (hp : p∈K),∀ z : X₀,∀ hz : z∈D₀.domain,∀ basis : Module.Basis κ ℝ (D₀.row z).ker,
      let W := physicalCoframe (H p) (symm p hp) (pos p hp)
      let H' := whitenedHessian (H p)
      let ξ' := (ξ p).comp W.symm.toContinuousLinearMap
      let rows := materialKernelRows D₀ z basis
      let T := (physicalStressArrays D₀.stress G rows (ξ p)).inCoframe W (nativeRoot (H p))
      ∃ O : Set X₀,IsOpen O ∧ z∈O ∧ O⊆D₀.domain ∧ ∀ A⊆O,IsCompact A →
      ∃ C₀ P Q : ℝ,0≤C₀ ∧ 0≤P ∧ 0≤Q ∧ ∀ x : X₀,∀ v d b : Pos,(b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
        (∀ t∈Icc (0:ℝ) 1,z+t • (x-z)∈A) → ∀ ρ∈Icc (0:ℝ) 1,
        ∀ vs : List Col₀,vs.length=s+1 → CoefficientsVanish (T.operators 1 H' (W z)) vs →
        ∀ L : ℝ,0≤L →
        let Y := primaryNormalized 1 (W z) d (W x)
        let prof := L*(1+‖Y‖)^«D»
        PrimaryColumnJets J 1 H' Y b vs prof →
        let f := pulledPrimary (H p) (symm p hp) (pos p hp) (ξ p) z d vs
        let θ := observationCut χ z d ρ
        let M₀ := (max 1 ‖W.toContinuousLinearMap‖)^J*physicalPrimaryStressPrice J s 1 H' ξ' (W z) (W x) d v b C C₀ prof
        ∀ i : Bool,let tail := whitenedCutStressPrice D₀.stress W J N «D» vs.length i d ρ B c L cut (primaryOffset z d x)
          ForcingJet J v O {x} (cutoffStress D₀.stress θ (covectorChannel i f)) tail ∧
          ∀ u w : X₀,let t := D₀.stress.symm (symmetricSquareProduct X₀ u w)
            let base := |2*σ| * ∑ _a : κ,(2:ℝ)^J*(‖t‖*P)*M₀
            let V := reconstructedPosition D₀.stress σ G (fun y => θ y • covectorChannel i f y) D₀.frame str
            ForcingJet J v O {x} (primaryMetricVariation G V u w)
              ((2:ℝ)^J*cut*base+|2*σ| * ((2:ℝ)^J*tail*(‖t‖*Q))) := by
  intro G str
  obtain ⟨C,hC,buy⟩ := exists_primary_array_price n J κ
  obtain ⟨c,hc,B,hB,cut,hcut,truncation⟩ := exists_whitened_cut_stress K ck H ξ regH regξ symm pos D₀.stress
    χ compact smooth plateau J N «D»
  refine ⟨C,hC,c,hc,B,hB,cut,hcut,?_⟩
  intro p hp z hz basis W H' ξ' rows T
  obtain ⟨O,op,here,inD,geometry⟩ := material_whitened_stress_metric_price D₀ J s C buy z hz basis
    (H p) (symm p hp) (pos p hp) (ξ p) α nonzero phys imm
  refine ⟨O,op,here,inD,?_⟩
  intro A sub compactA
  obtain ⟨C₀,P,h₀,hP,accepted⟩ := geometry A sub compactA
  have current : PhysicalShapeRowSource σ α G D₀.frame str O :=
    ⟨phys.positive,fun y hy => phys.regular y (inD hy),fun y hy => phys.floor y (inD hy)⟩
  have normal (y : X₀) (hy : y∈O) (q : E k) :
      D₀.frame y (str y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ := D₀.normal y (inD hy) q
  obtain ⟨Q,hQ,projected⟩ := compact_primary_projection_price D₀.stress σ α G D₀.frame str O A op compactA sub
    current (D₀.frameSmooth.mono inD) contDiffOn_const normal J
  refine ⟨C₀,P,Q,h₀,hP,hQ,?_⟩
  intro x v d b b1 db native seg ρ hr vs len cancel L hL Y prof amp f θ M₀ i tail
  have d1 := db.trans b1
  have v1 := native.trans (pow_le_one₀ d.property.le d1)
  have hprof : 0≤prof := mul_nonneg hL (pow_nonneg (by positivity) _)
  have both := accepted x v d b b1 db native seg vs len cancel prof hprof amp
  obtain ⟨cutJet,stress⟩ := truncation p hp z x v d b d1 db native ρ hr vs L hL (fun q hq a => (amp q hq a).1)
  have raw : ForcingJet J v O {x} (cutoffStress D₀.stress θ (covectorChannel i f)) tail := windowJet (stress i)
  have xA : x∈A := by
    have endpoint := seg 1 (by simp)
    rwa [one_smul,show z+(x-z)=x by abel] at endpoint
  refine ⟨raw,?_⟩
  intro u w t base V
  have smoothChannel := covectorChannel_smooth i f (pulledPrimary_smooth (H p) (symm p hp) (pos p hp) (ξ p) z d vs)
  have uncut : ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition D₀.stress σ G (covectorChannel i f) D₀.frame str) u w) base := by
    cases i
    · exact (both.2 u w).1
    · exact (both.2 u w).2
  exact cut_primary_metric_jet D₀.stress σ α nonzero G D₀.frame str θ (covectorChannel i f) O op current
    (fun y hy => imm y (inD hy)) smoothChannel.contDiffOn (D₀.frameSmooth.mono inD) contDiffOn_const normal
    u w x (sub xA) v J cut base tail (‖t‖*Q) (windowJet cutJet) uncut raw (projected x xA v v1 t)

end Material

section CenterWeight

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ}

/-- A site sampling weight is a fixed scalar for observation derivatives.
An independent center cutoff is included by taking a to be its value at
this site. Its gradient never enters the physical transition commutator. -/
theorem cutoffStress_center_weight (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (a : ℝ) (θ : X₀ → ℝ)
    (f : X₀ → X₀) (smooth : ContDiff ℝ ∞ θ) (y : X₀) :
    cutoffStress j (fun x => a*θ x) f y=a • cutoffStress j θ f y := by
  have eq : (fun x => a*θ x)=a • θ := rfl
  rw [eq]
  change integerFeedbackStressRead j (cutoffSymmetricProduct (fderiv ℝ (fun x => a • θ x) y) (f y))=_
  rw [fderiv_fun_const_smul (smooth.differentiable (by simp) y) a]
  simp only [map_smul,ContinuousLinearMap.smul_apply,cutoffStress]

theorem primaryMetricVariation_center_weight (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (σ α : ℝ) (nonzero : σ≠0)
    (G : X₀ → Y₀) (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (θ : X₀ → ℝ) (f : X₀ → X₀) (O : Set X₀) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (ht : ContDiff ℝ ∞ θ) (hc : ContDiffOn ℝ ∞ f O)
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (a : ℝ) (y : X₀) (hy : y∈O) (u w : X₀) :
    primaryMetricVariation G (reconstructedPosition j σ G (fun x => (a*θ x) • f x) frame strength) u w y=
      a*primaryMetricVariation G (reconstructedPosition j σ G (fun x => θ x • f x) frame strength) u w y := by
  rw [cut_primary_metric_variation j σ α nonzero G frame strength (fun x => a*θ x) f O op phys imm
    (contDiffOn_const.mul ht.contDiffOn) hc hf hs normal y hy u w,
    cut_primary_metric_variation j σ α nonzero G frame strength θ f O op phys imm ht.contDiffOn hc hf hs normal y hy u w,
    cutoffStress_center_weight j a θ f ht y,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- The signed raw center weight is restored once in the metric reading;
its absolute value is paid once in every observed derivative. -/
theorem primaryMetricJet_center_weight (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (σ α : ℝ) (nonzero : σ≠0)
    (G : X₀ → Y₀) (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (θ : X₀ → ℝ) (f : X₀ → X₀) (O : Set X₀) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (ht : ContDiff ℝ ∞ θ) (hc : ContDiffOn ℝ ∞ f O)
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (x : X₀) (hx : x∈O) (a : ℝ) (u w : X₀) (J : ℕ) (v : Pos) (C : ℝ)
    (jet : ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j σ G (fun y => θ y • f y) frame strength) u w) C) :
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j σ G (fun y => (a*θ y) • f y) frame strength) u w) (|a| * C) := by
  have sub := singleton_subset_iff.mpr hx
  apply ForcingJet.congr op sub (ForcingJet.scale op sub a jet)
  intro y hy
  exact primaryMetricVariation_center_weight j σ α nonzero G frame strength θ f O op phys imm ht hc hf hs normal a y hy u w

end CenterWeight
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
