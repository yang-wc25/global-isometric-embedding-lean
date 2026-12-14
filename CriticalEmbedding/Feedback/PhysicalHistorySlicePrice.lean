import CriticalEmbedding.Feedback.BroadHistoryPresentation
import CriticalEmbedding.Feedback.HistoryGroundJet
import CriticalEmbedding.Feedback.PhysicalSelectedPrice

/-! Pay only the derivatives used by the quadrature. Angular jets
are taken in the original broad coordinate at a fixed centre. Spatial
jets are obtained by restricting the weighted native parameter map at
a fixed original angle. Both use the same signed polynomial. -/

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

universe uAngle uIdx uSheet

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
  {pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)}
  {T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)} {C : ℝ} {degree : ℕ}
  {τ : Type uAngle} [Fintype τ]
local notation "X" => CriticalEmbedding.E n
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Pos" => {s : ℝ // 0 < s}

open GlobalEmbedding.Continuation
local notation "Cov" => StrongDual ℝ S

def selectedDensityPrice {degree : ℕ} (m : ℕ) (C R mass : ℝ) (price : Fin (degree+1) → ℝ) : ℝ :=
  ((degree:ℝ)+1) * (mass * (|C| * R + (2:ℝ)^m * R * ∑ j, price j))

theorem selected_density_price (C : ℝ) (m : ℕ) (v d : Pos) (dv : (d:ℝ) ≤ v)
    {a : I} (geo : G.SelectedLabelGeometry a) (density : ℝ)
    (H : Fin (degree+1) → X → Cov) (reg : ∀ j, ContDiff ℝ ∞ (H j))
    {mass R : ℝ} (cost : |density| ≤ mass)
    (offset : ForcingJet m v «D».domain «D».domain geo.offset R)
    (reader : ForcingJet m v «D».domain «D».domain geo.response R)
    (price : Fin (degree+1) → ℝ)
    (paid : ∀ j, ForcingJet m v «D».domain «D».domain ((v:ℝ)^j.val • H j) (price j)) :
    WeightedJetBound m v «D».domain (flightPolynomial d (flightRows C density geo H))
      (selectedDensityPrice m C R mass price) := by
  have nn (j) : 0 ≤ price j := (paid j).budget.2.1
  have ns := Finset.sum_nonneg (s:=Finset.univ) (f:=price) (fun j _ => nn j)
  have nr := reader.budget.2.1
  have nm := (abs_nonneg _).trans cost
  let f := flightRows C density geo H
  have smooth : ∀ j, ContDiff ℝ ∞ (f j) := flight_rows_smooth C density geo H reg
  unfold selectedDensityPrice
  refine flight_polynomial_price d v dv f smooth (by positivity) ?_
  intro j k hk x hx
  have h := geo.price_selected_jet j.val C (H j) offset reader (paid j)
  have bound : price j ≤ ∑ i, price i :=
    Finset.single_le_sum (s:=Finset.univ) (f:=price) (fun i _ => nn i) (Finset.mem_univ j)
  have pre := ForcingJet.scale «D».openDomain Subset.rfl density h
  have fee := mul_le_mul cost
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (2:ℝ)^m * R)))
    h.budget.2.1 nm
  have eq : density • ((v:ℝ)^j.val • geo.extendedSelected j.val C (H j)) =
      fun z => (v:ℝ)^j.val • f j z := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,f,flightRows]
    ring
  rw [eq] at pre
  have bill := (pre.increase fee).budget.2.2 k hk x hx
  rw [iteratedFDeriv_const_smul_apply' ((smooth j).contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos v.property j.val),mul_left_comm] at bill
  exact bill

#print axioms selected_density_price

/-- The five entries are exactly the frequency, both Hessian parts
and both ground vectors in the actual named position. -/
def markShape {s : ℕ} (l : Fin s) (mark : PolynomialMark (Fin s) n (criticalDim n)) :=
  (mark.frequency,mark.damping,mark.chirp,mark.realCoeff l,mark.imagCoeff l)

private theorem projected_shape {s : ℕ} (l : Fin s)
    (raw : P × (ℝ × X) → PolynomialMark (Fin s) n (criticalDim n))
    (sm : PolynomialMarkSmooth raw) (θ : P) (w : ℝ) (x : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => markShape l (raw (θ,(w,z)))) x‖ ≤
      ‖iteratedFDeriv ℝ j (flightRawShape l raw) (θ,(w,x))‖ := by
  let L : X →L[ℝ] P × (ℝ × X) :=
    (0 : X →L[ℝ] P).prod (ContinuousLinearMap.inr ℝ ℝ X)
  have norm : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖((0:P),((0:ℝ),z))‖ ≤ 1*‖z‖
    simp [Prod.norm_def]
  have reg : ContDiff ℝ ∞ (flightRawShape l raw) := sm.frequency.prodMk
    (sm.damping.prodMk (sm.chirp.prodMk ((sm.realCoeff l).prodMk (sm.imagCoeff l))))
  have eq (z : X) : (θ,(w,(0:X))) + L z = (θ,(w,z)) := by simp [L]
  have h := material_affine_slice_bound _ reg (θ,(w,(0:X))) L norm x j
  simp only [eq] at h
  exact h

/-- Restrict at the original draw, with its own positive width. Only
the actual open buffer of the coefficient is needed at the centre. -/
theorem original_site_shape {a : I} (unit : G.Coefficients a unitIntensity)
    (l : Fin (G.menu a).size) (d v : Pos) (θ : Kθ)
    (mark : X → PolynomialMark (Fin (G.menu a).size) n (criticalDim n))
    (same : ∀ x ∈ «D».domain, mark x = (G.menu a).mark θ ((d:ℝ),x))
    {m : ℕ} {L : ℝ}
    (paid : WeightedJetBound m v {p : P × (ℝ × X) | p.1 ∈ Kθ ∧ p.2.2 ∈ «D».domain}
      (flightRawShape l unit.raw) L)
    (x : X) (hit : ((d:ℝ),(v:ℝ) • x) ∈ unit.buffer) (j : ℕ) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun z => markShape l (mark ((v:ℝ) • z))) x‖ ≤ L := by
  let f := fun z => markShape l (mark z)
  have germ : f =ᶠ[𝓝 ((v:ℝ) • x)] fun z => markShape l (unit.raw (θ.val,((d:ℝ),z))) := by
    have c : Continuous (fun z : X => ((d:ℝ),z)) := continuous_const.prodMk continuous_id
    have localBuffer : ∀ᶠ z : X in 𝓝 ((v:ℝ) • x), ((d:ℝ),z) ∈ unit.buffer :=
      c.continuousAt.preimage_mem_nhds (unit.openBuffer.mem_nhds hit)
    filter_upwards [localBuffer] with z hz
    unfold f
    rw [unit.marks _ hz θ,same _ (unit.inside _ hz)]
  change ‖iteratedFDeriv ℝ j (f ∘ slowDilation (v:ℝ) v.property.ne') x‖ ≤ L
  rw [norm_iteratedFDeriv_slowDilation f _ v.property,(germ.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (mul_le_mul_of_nonneg_left (projected_shape l unit.raw unit.smooth θ.val d _ j)
    (pow_nonneg v.property.le _)).trans (paid.2 j hj _ ⟨θ.property,unit.inside _ hit⟩)

#print axioms original_site_shape

private theorem parameter_slice {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {s : ℕ} (l : Fin s) (d : Pos) (small : (d:ℝ) ≤ 1)
    (mark : Z → PolynomialMark (Fin s) n (criticalDim n)) (sm : PolynomialMarkSmooth mark)
    (width : ∀ z, (mark z).width = (d:ℝ)) (unit : ∀ z, (mark z).weight = 1)
    (f : Z → ℝ) (sf : ContDiff ℝ ∞ f) (x : Z) (j : ℕ) {L K : ℝ}
    (shape : ‖iteratedFDeriv ℝ j (fun z => markShape l (mark z)) x‖ ≤ L)
    (scalar : ‖iteratedFDeriv ℝ j f x‖ ≤ K) :
    ‖iteratedFDeriv ℝ j (fun z => flightParameter l (f z) (mark z)) x‖ ≤ max (max 1 K) L := by
  let size := fun _ : Z => (d:ℝ)
  let body := fun z => markShape l (mark z)
  have ss : ContDiff ℝ ∞ size := contDiff_const
  have sb : ContDiff ℝ ∞ body := sm.frequency.prodMk
    (sm.damping.prodMk (sm.chirp.prodMk ((sm.realCoeff l).prodMk (sm.imagCoeff l))))
  have eq : (fun z => flightParameter l (f z) (mark z)) = fun z => ((size z,f z),body z) := by
    funext z
    simp only [size,body,markShape,flightParameter,width,unit,mul_one]
  rw [eq,iteratedFDeriv_prodMk (ss.prodMk sf).contDiffAt sb.contDiffAt
    (by simp : (j:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod,
    iteratedFDeriv_prodMk ss.contDiffAt sf.contDiffAt
    (by simp : (j:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
  refine max_le_max (max_le_max ?_ scalar) shape
  unfold size
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos d.property]; exact small
  | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) _,Pi.zero_apply,norm_zero]; exact zero_le_one

private theorem smooth_slice {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {s : ℕ} {mark : Ang × X → PolynomialMark (Fin s) n (criticalDim n)}
    (sm : PolynomialMarkSmooth mark) (g : Z → Ang × X) (reg : ContDiff ℝ ∞ g) :
    PolynomialMarkSmooth (mark ∘ g) :=
  ⟨sm.width.comp reg,sm.weight.comp reg,sm.frequency.comp reg,sm.damping.comp reg,
    sm.chirp.comp reg,fun l => (sm.realCoeff l).comp reg,fun l => (sm.imagCoeff l).comp reg⟩

namespace PacketPresentation
variable {a : I} {d : {s:ℝ//0<s}} {key : Kθ → EuclideanSpace ℝ τ}
  {χ : CriticalEmbedding.E n → ℝ} (p : G.PacketPresentation pol T C degree a d key χ)

/-- An original spatial jet at a drawn key and an original angular jet
at a fixed centre suffice for the two derivatives actually sampled. -/
theorem history_slices (l : Fin (G.menu a).size) (v : Pos) (small : (d:ℝ) ≤ 1)
    (unit : G.Coefficients a unitIntensity)
    (live : ∀ x ∈ tsupport χ, ((d:ℝ),x) ∈ unit.buffer)
    (same : ∀ x ∈ «D».domain, ∀ θ, p.mark (key θ,x) = (G.menu a).mark θ ((d:ℝ),x))
    (width : ∀ t, (p.mark t).width = (d:ℝ)) (one : ∀ t, (p.mark t).weight = 1)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f) (density : ∀ t, p.density t = f t.2)
    {m : ℕ} {K L : ℝ} (weighted : WeightedJetBound m v «D».domain f K)
    (joint : WeightedJetBound m v {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ «D».domain}
      (flightRawShape l unit.raw) L)
    (zone : Set Ang)
    (frozen : ∀ b ∈ zone, ∀ x ∈ tsupport χ, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun t => markShape l (p.mark (t,x))) b‖ ≤ L) :
    (∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun t => p.normalizedGround l v (t,z)) b‖ ≤ max (max 1 K) L) ∧
    (∀ θ, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun t => p.normalizedGround l v (key θ,t)) z‖ ≤ max (max 1 K) L) := by
  constructor
  · intro b hb z hz j hj
    let x := (v:ℝ) • z
    let g := fun t : Ang => (t,x)
    have cost : ‖iteratedFDeriv ℝ j (fun _ : Ang => f x) b‖ ≤ K := by
      cases j with
      | zero =>
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
          weighted.2 0 (Nat.zero_le _) x (p.inside hz)
      | succ j =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) _,Pi.zero_apply,norm_zero]
        exact weighted.1
    simp only [normalizedGround,density]
    exact parameter_slice l d small (p.mark ∘ g)
      (smooth_slice p.smooth g (contDiff_id.prodMk contDiff_const)) (fun t => width (g t))
      (fun t => one (g t)) (fun _ => f x) contDiff_const b j (frozen b hb x hz j hj) cost
  · intro θ z hz j hj
    let g := fun t : X => (key θ,(v:ℝ) • t)
    let h := fun t : X => f ((v:ℝ) • t)
    have cost : ‖iteratedFDeriv ℝ j h z‖ ≤ K := by
      change ‖iteratedFDeriv ℝ j (f ∘ slowDilation (v:ℝ) v.property.ne') z‖ ≤ K
      rw [norm_iteratedFDeriv_slowDilation f _ v.property]
      exact weighted.2 j hj _ (p.inside hz)
    have shape := original_site_shape unit l d v θ (fun x => p.mark (key θ,x))
      (fun x hx => same x hx θ) joint z (live _ hz) j hj
    simp only [normalizedGround,density]
    exact parameter_slice l d small (p.mark ∘ g)
      (smooth_slice p.smooth g (contDiff_const.prodMk (contDiff_id.const_smul _)))
      (fun t => width (g t)) (fun t => one (g t)) h (sf.comp (contDiff_id.const_smul _)) z j shape cost

#print axioms history_slices
end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
