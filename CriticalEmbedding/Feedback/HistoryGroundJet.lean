import CriticalEmbedding.Feedback.FlightPacketRows
import CriticalEmbedding.Feedback.HistoryFlightExtension
import CriticalEmbedding.Feedback.HistoryNativeReading

/-! A normalized signed row of the actual angular kernel is bounded
by its unweighted physical shapes and its selected density.  All
prices are chosen for the fixed stress coordinates.  The auxiliary
compact collar of the smooth extension is used only to identify the
integrand and is absent from the price. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace

universe u
namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The ordered basis map of the fixed stress, before any choice of
site or geometry. -/
def flightStressMap (tensor : S ≃ₗ[ℝ] SymmetricSquare X) :
    StrongDual ℝ S →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun c := fun i => c (tensor.symm (symmetricSquareProduct X
    (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flightStressReader (tensor : S ≃ₗ[ℝ] SymmetricSquare X) :
    (Fin n × Fin n → ℝ) →L[ℝ] StrongDual ℝ S :=
  (flightStressMap tensor).leftInverse.toContinuousLinearMap

/-- A numerical purchase, made before the family, for each prescribed
order and bound on the primitive coefficients. -/
def flightSourcePrice (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (rate L : ℝ)
    (hc : 0 < rate) (m : ℕ) : ℝ :=
  let host := groundParameterMenu n rate L hc
  let R := flightStressReader tensor
  (m.factorial:ℝ)*(gaussianTensorRead_price R host (groundParameterMenu_plateau rate L hc) m).choose * L^m

theorem flight_source_price_nonneg (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (rate L : ℝ)
    (hc : 0 < rate) (m : ℕ) (nn : 0 ≤ L) : 0 ≤ flightSourcePrice tensor rate L hc m :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gaussianTensorRead_price (flightStressReader tensor)
    (groundParameterMenu n rate L hc) (groundParameterMenu_plateau rate L hc) m).choose_spec.1)
    (pow_nonneg nn _)

/-- Transport the price through all of the original angular, width,
centre and offset variables. Only the positive-order derivatives of
the augmented input need a bound, so the offset remains unbounded. -/
theorem flight_source_jet {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (rate L : ℝ) (hc : 0 < rate) (one : 1 ≤ L)
    (m : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1)
    (g : Z → GroundParameterSpace n) (sm : ContDiff ℝ ∞ g) (x : Z)
    (paid : ∀ j ≤ m, (v:ℝ)^j*‖iteratedFDeriv ℝ j g x‖ ≤ L)
    (floor : ∀ y : X, rate*‖y‖^2 ≤ (parameterMark (g x)).damping y y)
    (y : X) (k : ℕ) (hk : k ≤ m) :
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun p : Z × X => gaussianTensorRead (flightStressReader tensor)
      (groundParameterMenu n rate L hc) (g p.1,p.2)) (x,y)‖ ≤
      flightSourcePrice tensor rate L hc m*Real.exp (-(rate/2)*‖y‖^2) := by
  let host := groundParameterMenu n rate L hc
  let R := flightStressReader tensor
  let purchase := gaussianTensorRead_price R host (groundParameterMenu_plateau rate L hc) m
  have hit : g x ∈ host.parameters := by
    refine ⟨?_,Set.mem_iInter.mpr floor⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans _ (le_max_right 1 L)
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid 0 (Nat.zero_le _)
  let pull := fun p : Z × X => (g p.1,p.2)
  have sp : ContDiff ℝ ∞ pull := (sm.comp contDiff_fst).prodMk contDiff_snd
  have bound (j : ℕ) (hj : 1 ≤ j) (le : j ≤ k) :
      (v:ℝ)^j * ‖iteratedFDeriv ℝ j pull (x,y)‖ ≤ L := by
    have pos := pow_pos v.property j
    have unit : 1 ≤ L/(v:ℝ)^j := (one_le_div pos).mpr
      ((pow_le_one₀ v.property.le small).trans one)
    apply (le_div_iff₀' pos).mp
    exact append_offset_price g sm x y unit j hj ((le_div_iff₀' pos).mpr (paid j (le.trans hk)))
  have cost := ground_composite_jet (gaussianTensorRead R host) pull (x,y) m k hk
    (gaussianTensorRead_smooth R host) sp v.property one
    (fun j hj => purchase.choose_spec.2 (g x) hit y j (hj.trans hk)) bound
  apply cost.trans_eq
  change (m.factorial:ℝ)*(purchase.choose*Real.exp (-(rate/2)*‖y‖^2))*L^m =
    ((m.factorial:ℝ)*purchase.choose*L^m)*_
  ring

#print axioms flight_source_price_nonneg
#print axioms flight_source_jet

section Primitive
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Z" => P × (ℝ × X)

theorem flight_width_price (v : Pos) (small : (v:ℝ) ≤ 1) (θ : P) (d : ℝ) (hd : |d| ≤ 1) (x : X) (k : ℕ) :
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun p : Z => p.2.1) (θ,(d,x))‖ ≤ 1 := by
  let L := (ContinuousLinearMap.fst ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ P (ℝ × X))
  have normL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p.2.1‖ ≤ 1*‖p‖
    rw [one_mul]
    exact (le_max_left ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ ‖p.2‖)
  change (v:ℝ)^k * ‖iteratedFDeriv ℝ k (L : Z → ℝ) (θ,(d,x))‖ ≤ 1
  rcases k with _|k
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hd
  rcases k with _|k
  · rw [norm_iteratedFDeriv_one,L.fderiv,pow_one]
    exact (mul_le_of_le_one_left (norm_nonneg L) small).trans normL
  · have eq : fderiv ℝ (L : Z → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
    rw [← norm_iteratedFDeriv_fderiv,eq,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]
    exact zero_le_one

theorem flight_density_price (v : Pos) (f : X → ℝ) (sm : ContDiff ℝ ∞ f)
    (θ : P) (d : ℝ) (x : X) (k : ℕ) :
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun p : Z => f p.2.2) (θ,(d,x))‖ ≤
      (v:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ := by
  let L := (ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ P (ℝ × X))
  have normL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p.2.2‖ ≤ 1*‖p‖
    rw [one_mul]
    exact (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ ‖p.2‖)
  have b := material_affine_slice_bound f sm 0 L normL (θ,(d,x)) k
  simp only [zero_add] at b
  exact mul_le_mul_of_nonneg_left b (pow_nonneg v.property.le _)

def flightRawShape {s : ℕ} (l : Fin s)
    (raw : Z → PolynomialMark (Fin s) n (criticalDim n)) (p : Z) :=
  let m := raw p
  (m.frequency,m.damping,m.chirp,m.realCoeff l,m.imagCoeff l)

/-- The width and unit scalar need only be specified as germs on
the physical body. This permits a smooth extension by zero elsewhere. -/
theorem flight_parameter_price {s : ℕ} (l : Fin s)
    (raw : Z → PolynomialMark (Fin s) n (criticalDim n)) (sm : PolynomialMarkSmooth raw)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f) (v : Pos) (small : (v:ℝ) ≤ 1)
    (θ : P) (d : ℝ) (hd : |d| ≤ 1) (x : X) (k : ℕ) {A W : ℝ}
    (germ : ∀ᶠ p in 𝓝 (θ,(d,x)), (raw p).width = p.2.1 ∧ (raw p).weight = 1)
    (shape : (v:ℝ)^k * ‖iteratedFDeriv ℝ k (flightRawShape l raw) (θ,(d,x))‖ ≤ A)
    (density : (v:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ W) :
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun p : Z => flightParameter l (f p.2.2) (raw p)) (θ,(d,x))‖ ≤
      max (max 1 W) A := by
  have sh : ContDiff ℝ ∞ (flightRawShape l raw) := sm.frequency.prodMk
    (sm.damping.prodMk (sm.chirp.prodMk ((sm.realCoeff l).prodMk (sm.imagCoeff l))))
  have sw : ContDiff ℝ ∞ (fun p : Z => p.2.1) := contDiff_fst.comp contDiff_snd
  have sd : ContDiff ℝ ∞ (fun p : Z => f p.2.2) := sf.comp (contDiff_snd.comp contDiff_snd)
  have eq : (fun p : Z => flightParameter l (f p.2.2) (raw p)) =ᶠ[𝓝 (θ,(d,x))]
      (fun p : Z => ((p.2.1,f p.2.2),flightRawShape l raw p)) := by
    filter_upwards [germ] with p hp
    simp only [flightParameter,flightRawShape,hp.1,hp.2,mul_one]
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_prodMk (sw.prodMk sd).contDiffAt sh.contDiffAt (by simp : (k:ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod,
    iteratedFDeriv_prodMk sw.contDiffAt sd.contDiffAt (by simp : (k:ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod,
    mul_max_of_nonneg _ _ (pow_nonneg v.property.le _),
    mul_max_of_nonneg _ _ (pow_nonneg v.property.le _)]
  exact max_le_max (max_le_max (flight_width_price v small θ d hd x k)
    ((flight_density_price v f sf θ d x k).trans density)) shape

#print axioms flight_width_price
#print axioms flight_density_price
#print axioms flight_parameter_price
end Primitive

variable {k : ℕ} {«ι» M I P : Type*} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}
local notation "Z" => P × (ℝ × X)
local notation "Wide" => (P × (ℝ × X)) × X

theorem Coefficients.normalized_tensor (E₀ : G.Coefficients a t)
    (l : Fin (G.menu a).size) (single : (G.menu a).size = 1)
    (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (rate cap : ℝ) (hc : 0 < rate)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate cap hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (v : Pos) (ℓ : ℕ) (f : X → ℝ) (same : ∀ p : Z, (v:ℝ)^ℓ*E₀.density p = f p.2.2) :
    (fun p : Wide => (v:ℝ)^ℓ • E₀.historyTensor p) =
      (fun p : Wide => gaussianTensorRead (flightStressReader «D».stress)
        (groundParameterMenu n rate cap hc) (flightParameter l (f p.1.2.2) (E₀.raw p.1),p.2)) := by
  have reader : (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots =
      flightStressReader «D».stress := by
    rw [transport]
    rfl
  funext p
  unfold Coefficients.historyTensor gaussianTensorRead
  rw [reader,← map_smul]
  apply congrArg (flightStressReader «D».stress)
  funext ij
  let b := nativeSlotBasis n
  let host := groundParameterMenu n rate cap hc
  change (v:ℝ)^ℓ * (weightedGaussianMark (E₀.density p.1) (E₀.raw p.1)).cutSlot
    (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi
    0 p.2 (b ij.1) (b ij.2) =
    (parameterMark (flightParameter l (f p.1.2.2) (E₀.raw p.1))).cutSlot
      (physicalGroundCutoff n) host.coordinate (fun _ => 0) (fun _ _ => 0)
      0 p.2 (b ij.1) (b ij.2)
  rw [weightedGaussianMark_slot,← mul_assoc,same,cut,coords,grade,powers]
  exact (flight_parameter_slot l single _ _ _ _ _ _ _ _).symm

/-- Estimate the kernel differentiated *before* both the width
coefficient and the true angular integral. The order m and the
bounds D, L are the only numerical inputs besides the fixed stress
and damping. -/
theorem Coefficients.ground_source_price (E₀ : G.Coefficients a t)
    (l : Fin (G.menu a).size) (single : (G.menu a).size = 1)
    (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (rate D₀ L : ℝ) (hc : 0 < rate)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate L hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (v : Pos) (small : (v:ℝ) ≤ 1) (m ℓ : ℕ)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
    (same : ∀ p : Z, (v:ℝ)^ℓ*E₀.density p = f p.2.2)
    (paid : WeightedJetBound m v «D».domain f D₀)
    (d : ℝ) (hd : |d| ≤ 1)
    (germ : ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ᶠ p in 𝓝 (θ.val,(d,x)),
      (E₀.raw p).width = p.2.1 ∧ (E₀.raw p).weight = 1)
    (shape : WeightedJetBound m v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ «D».domain}
      (flightRawShape l E₀.raw) L)
    (floor : ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ y : X,
      rate*‖y‖^2 ≤ (E₀.raw (θ.val,(d,x))).damping y y) :
    ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ y : X, ∀ j ≤ m,
      ((v:ℝ)^ℓ*(v:ℝ)^j)*‖iteratedFDeriv ℝ j E₀.historyTensor ((θ.val,(d,x)),y)‖ ≤
        flightSourcePrice «D».stress rate (max (max 1 D₀) L) hc m *
          Real.exp (-(rate/2)*‖y‖^2) := by
  let cap := max (max 1 D₀) L
  have one : 1 ≤ cap := (le_max_left _ _).trans (le_max_left _ _)
  let g := fun p : Z => flightParameter l (f p.2.2) (E₀.raw p)
  have reg : ContDiff ℝ ∞ g := by
    let sm := E₀.smooth
    exact (sm.width.prodMk ((sf.comp (contDiff_snd.comp contDiff_snd)).mul sm.weight)).prodMk
      (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk
        ((sm.realCoeff l).prodMk (sm.imagCoeff l)))))
  have tensor : ContDiff ℝ ∞ E₀.historyTensor := by
    unfold Coefficients.historyTensor
    exact gaussianTensorRead_smooth _ _
  have eq := E₀.normalized_tensor l single transport rate cap hc cut coords grade powers v ℓ f same
  intro θ x hx y j hj
  have bounds (b : ℕ) (hb : b ≤ m) : (v:ℝ)^b*‖iteratedFDeriv ℝ b g (θ.val,(d,x))‖ ≤ cap :=
    flight_parameter_price l E₀.raw E₀.smooth f sf v small θ.val d hd x b (germ θ x hx)
      (shape.2 b hb _ ⟨θ.property,hx⟩) (paid.2 b hb _ hx)
  have actual := flight_source_jet «D».stress rate cap hc one m v small g reg (θ.val,(d,x))
    bounds (floor θ x hx) y j hj
  unfold g at actual
  rw [← eq,iteratedFDeriv_const_smul_apply' (tensor.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg v.property.le ℓ)] at actual
  rw [mul_comm ((v:ℝ)^ℓ),mul_assoc]
  exact actual

#print axioms Coefficients.normalized_tensor
#print axioms Coefficients.ground_source_price

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
