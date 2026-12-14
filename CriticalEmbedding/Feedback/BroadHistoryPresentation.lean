import CriticalEmbedding.Feedback.FlightPacketRows

/-! The actual broad angular law can be used without ever inverting
its contraction. The signed history density is constant along that
broad coordinate for the physical product law. It is estimated at the
previous spatial width, including every derivative of its grades. -/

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

open GlobalEmbedding.Continuation

/-- Retain all signs in the polynomial in the physical width. -/
def flightPolynomial {degree : ℕ} (d : Pos) (f : Fin (degree+1) → X → ℝ) (x : X) : ℝ :=
  ∑ j, (d:ℝ)^j.val • f j x

theorem flight_polynomial_smooth {degree : ℕ} (d : Pos) (f : Fin (degree+1) → X → ℝ)
    (reg : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ (flightPolynomial d f) :=
  ContDiff.sum (fun j _ => (reg j).const_smul _)

/-- The same fee works at every subsequent positive width. -/
theorem flight_polynomial_price {degree m : ℕ} (d v : Pos) (thin : (d:ℝ) ≤ v)
    (f : Fin (degree+1) → X → ℝ) (reg : ∀ j, ContDiff ℝ ∞ (f j)) {K : Set X} {A : ℝ}
    (nn : 0 ≤ A) (paid : ∀ j, ∀ k ≤ m, ∀ x ∈ K,
      (v:ℝ)^j.val * ((v:ℝ)^k * ‖iteratedFDeriv ℝ k (f j) x‖) ≤ A) :
    WeightedJetBound m v K (flightPolynomial d f) (((degree:ℝ)+1)*A) := by
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  unfold flightPolynomial
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => ((reg j).const_smul _).contDiffAt.of_le (by simp))]
  have vk := pow_nonneg v.property.le k
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) vk).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j : Fin (degree+1), A := by
      apply Finset.sum_le_sum
      intro j _
      rw [iteratedFDeriv_const_smul_apply' ((reg j).contDiffAt.of_le (by simp)),
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.property.le _),mul_left_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le thin j.val)
        (mul_nonneg vk (norm_nonneg _))).trans (paid j k hk x hx)
    _ = _ := by simp

/-- Adding the free broad variable costs at most the norm of the
second projection, including for the zeroth derivative. -/
theorem flight_scalar_price {m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : Pos) (f : X → ℝ) (reg : ContDiff ℝ ∞ f) {K : Set X} {A : ℝ}
    (paid : WeightedJetBound m v K f A) (b : Z) (z : X) (hz : (v:ℝ) • z ∈ K)
    (k : ℕ) (hk : k ≤ m) :
    ‖iteratedFDeriv ℝ k (fun t : Z × X => f ((v:ℝ) • t.2)) (b,z)‖ ≤ A := by
  let snd := ContinuousLinearMap.snd ℝ Z X
  have cost : ‖snd‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    change ‖t.2‖ ≤ 1*‖t‖
    simp [Prod.norm_def]
  let h := fun u : X => f ((v:ℝ) • u)
  have sh : ContDiff ℝ ∞ h := reg.comp (contDiff_id.const_smul _)
  have est := material_affine_slice_bound h sh 0 snd cost (b,z) k
  simp only [zero_add] at est
  apply est.trans
  change ‖iteratedFDeriv ℝ k (f ∘ slowDilation (v:ℝ) v.property.ne') z‖ ≤ A
  rw [norm_iteratedFDeriv_slowDilation f _ v.property]
  exact paid.2 k hk _ hz

#print axioms flight_polynomial_smooth
#print axioms flight_polynomial_price
#print axioms flight_scalar_price

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable {G : SpatialGaussianFamily A I}
  {pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)}
  {T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)} {C : ℝ} {degree : ℕ}
variable {τ : Type u} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Wide" => (Ang × X) × X

/-- The original angular weight is debited exactly once on every
grade. For the physical law this scalar is independent of the draw. -/
def flightRows (C mass : ℝ) {a : I} (geo : G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S) (j : Fin (degree+1)) (x : X) :=
  geo.extendedSelected j.val C (H j) x * mass

theorem flight_rows_smooth (C mass : ℝ) {a : I} (geo : G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S) (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (j : Fin (degree+1)) : ContDiff ℝ ∞ (flightRows C mass geo H j) :=
  (geo.extendedSelected_smooth j.val C (H j) (reg j)).mul contDiff_const

section ProductLaw
variable (G pol T C)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

theorem flight_density_same
    (a : I) (d : Pos) (mass : ℝ) (geo : G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S)
    (same : ∀ j (z : «D».domain), H j z.val = (history j.val).1 z)
    (z : «D».domain) (θ : Kθ)
    (law : G.jacobian a z.1 * (G.weights a z.1 θ : ℝ) = mass) :
    flightPolynomial d (flightRows C mass geo H) z.1 = G.historyDensity pol T C degree a d z.1 θ := by
  unfold historyDensity
  dsimp only
  rw [G.mother_intensity pol a z,historyIntensity,Finset.sum_mul,Finset.sum_mul]
  unfold flightPolynomial
  apply Finset.sum_congr rfl
  intro j _
  unfold flightRows
  rw [geo.extendedSelected_same j.val C (H j) z,same j z,constructedMeanGrade_intensity,← law]
  simp only [smul_eq_mul,fitMeanField,mul_assoc]

/-- Make the presentation on the broad parameter domain itself,
with no extension of an inverse map of angular keys. -/
def present_broad_flight
    (a : I) (d w : Pos) (c : X)
    (inner : «D».support ⊆ closedBall c (8*(w:ℝ)))
    (outer : closedBall c (16*(w:ℝ)) ⊆ «D».domain)
    (unit : G.Coefficients a unitIntensity)
    (mass : ℝ) (law : ∀ x ∈ «D».domain, ∀ θ : Kθ,
      G.jacobian a x * (G.weights a x θ : ℝ) = mass)
    (geo : G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S)
    (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : «D».domain), H j z.val = (history j.val).1 z)
    (key : Kθ → Ang)
    (mark : Ang × X → PolynomialMark (Fin (G.menu a).size) n (criticalDim n))
    (sm : PolynomialMarkSmooth mark)
    (marks : ∀ x ∈ «D».domain, ∀ θ : Kθ, mark (key θ,x) = (G.menu a).mark θ ((d:ℝ),x))
    (pos : 0 < G.radius a d) (flight : (d:ℝ) * (2/G.radius a d) ≤ (w:ℝ))
    (cut : (G.menu a).cutoff = physicalGroundCutoff n) :
    G.PacketPresentation pol T C degree a d key (flightWindow c w) := by
  have inside : tsupport (flightWindow c w) ⊆ «D».domain := by
    rw [flight_window_support]
    exact outer
  refine ⟨inside,fun x hx => unit.placed _ (unit.centers x hx),?_,mark,sm,
    fun p => flightPolynomial d (flightRows C mass geo H) p.2,
    (flight_polynomial_smooth d _ (flight_rows_smooth C mass geo H reg)).comp contDiff_snd,
    fun x hx θ => marks x (inside hx) θ,?_⟩
  · intro z hz x _ lit
    rw [cut] at lit
    let χ : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    change G.radius a d • siteOffset d z x ∈ tsupport (χ : X → ℝ) at lit
    rw [χ.tsupport_eq] at lit
    exact flight_window_wide_plateau c w d pos flight (inner hz) lit
  · intro x hx θ
    exact G.flight_density_same pol T C a d mass geo H same ⟨x,inside hx⟩ θ (law x (inside hx) θ)

#print axioms flight_rows_smooth
#print axioms flight_density_same
#print axioms present_broad_flight

end ProductLaw

/-- The unweighted parameters of the two positions. In particular,
the zeroth jet of the signed density is not included in this input. -/
def flightShape {s : ℕ} (l : Fin s) (v : Pos)
    (mark : Ang × X → PolynomialMark (Fin s) n (criticalDim n)) (p : Ang × X) :=
  let m := mark (p.1,(v:ℝ) • p.2)
  (m.frequency,m.damping,m.chirp,m.realCoeff l,m.imagCoeff l)

namespace PacketPresentation
variable {a : I} {d : {s:ℝ//0<s}} {key : Kθ → EuclideanSpace ℝ τ}
  {χ : CriticalEmbedding.E n → ℝ} (p : G.PacketPresentation pol T C degree a d key χ)

/-- Split the actual normalized vector into its primitive angular
shapes and its normalized signed intensity grades. The maximum is
independent of the post-selected label, site and ambient manifold. -/
theorem selected_ground_price (l : Fin (G.menu a).size) (v : Pos) (m : ℕ)
    (thin : (d:ℝ) ≤ v) (small : (d:ℝ) ≤ 1)
    (width : ∀ t, (p.mark t).width = (d:ℝ))
    (unit : ∀ t, (p.mark t).weight = 1)
    (f : Fin (degree+1) → X → ℝ) (reg : ∀ j, ContDiff ℝ ∞ (f j))
    (density : ∀ t, p.density t = flightPolynomial d f t.2)
    {K L : ℝ} (nn : 0 ≤ K)
    (paid : ∀ j, ∀ k ≤ m, ∀ x ∈ tsupport χ,
      (v:ℝ)^j.val * ((v:ℝ)^k * ‖iteratedFDeriv ℝ k (f j) x‖) ≤ K)
    (zone : Set Ang)
    (shapes : ∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (flightShape l v p.mark) (b,z)‖ ≤ L) :
    ∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (p.normalizedGround l v) (b,z)‖ ≤
        max (max 1 (((degree:ℝ)+1)*K)) L := by
  let shape := flightShape l v p.mark
  let scalar := fun u : Ang × X => flightPolynomial d f ((v:ℝ) • u.2)
  let size := fun _ : Ang × X => (d:ℝ)
  have ss : ContDiff ℝ ∞ shape := by
    let sm := p.smooth
    exact (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk
      ((sm.realCoeff l).prodMk (sm.imagCoeff l))))).comp
        (contDiff_fst.prodMk (contDiff_snd.const_smul (v:ℝ)))
  have sc : ContDiff ℝ ∞ scalar :=
    (flight_polynomial_smooth d _ reg).comp (contDiff_snd.const_smul _)
  have sz : ContDiff ℝ ∞ size := contDiff_const
  have eq : p.normalizedGround l v = fun u => ((size u,scalar u),shape u) := by
    funext u
    simp only [normalizedGround,flightParameter,density,width,unit,mul_one,size,scalar,shape,flightShape]
  intro b hb z hz r hr
  rw [eq,iteratedFDeriv_prodMk (sz.prodMk sc).contDiffAt ss.contDiffAt
    (by simp : (r:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod,
    iteratedFDeriv_prodMk sz.contDiffAt sc.contDiffAt
    (by simp : (r:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
  refine max_le_max (max_le_max ?_ ?_) (shapes b hb z hz r hr)
  · unfold size
    cases r with
    | zero => rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos d.property]; exact small
    | succ j =>
      rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      exact zero_le_one
  · exact flight_scalar_price v _ (flight_polynomial_smooth d f reg)
      (flight_polynomial_price d v thin f reg nn paid) b z hz r hr

#print axioms selected_ground_price

end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
