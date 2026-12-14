import CriticalEmbedding.Feedback.FlightPacketRows

/-! Angular differentiation fixes the physical centre. Centre
differentiation fixes the selected angle. Freeze one coordinate at a
time before applying the Gaussian envelope, with both slices taken
from a single physical packet. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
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

namespace PacketPresentation
variable {a : I} {d : {s:ℝ//0<s}} {key : Kθ → EuclideanSpace ℝ τ}
  {χ : CriticalEmbedding.E n → ℝ} (p : G.PacketPresentation pol T C degree a d key χ)

local notation "Wide" => (Ang × X) × X

/-- Uniform on the whole contracted angular body in the first slice.
The second slice uses only actual keys. There is no mixed order to pay
between the two slices, and no inverse angular radius is taken. -/
theorem separate_ground_rows (l : Fin (G.menu a).size) (v : Pos)
    (single : (G.menu a).size = 1) (rate L : ℝ) (hc : 0 < rate) (one : 1 ≤ L)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate L hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (radius : G.radius a d ∈ Ioc (0:ℝ) 1)
    (q J : ℕ) (zone : Set Ang) (inside : ∀ θ, key θ ∈ zone)
    (angles : ∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ →
      ∀ j ≤ J+q+n+1, ‖iteratedFDeriv ℝ j (fun t => p.normalizedGround l v (t,z)) b‖ ≤ L)
    (sites : ∀ θ, ∀ z : X, (v:ℝ) • z ∈ tsupport χ →
      ∀ j ≤ J+q+n+1, ‖iteratedFDeriv ℝ j (fun x => p.normalizedGround l v (key θ,x)) z‖ ≤ L)
    (floor : ∀ b ∈ zone, ∀ z ∈ tsupport χ, ∀ y : X, rate*‖y‖^2 ≤ (p.mark (b,z)).damping y y) :
    let m := J+q+n+1
    let B := (ground_packet_envelope.{uAngle} n m rate L hc one).choose
    (∀ b ∈ zone, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ J,
      ‖iteratedFDeriv ℝ (q+1) (fun t => angularSiteJet p.packet k ((t,z),y)) b‖ ≤
        B * Real.exp (-(rate/2)*‖y‖^2)) ∧
    (∀ θ z, (v:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (fun t : X × X => p.packet ((key θ,(v:ℝ) • t.1),t.2)) (z,y)‖ ≤
        B * Real.exp (-(rate/2)*‖y‖^2)) ∧
    (∀ θ z, (v:ℝ) • z ∈ tsupport χ →
      ‖iteratedFDeriv ℝ 0 (p.normalizedGround l v) (key θ,z)‖ ≤ L) := by
  intro m B
  let host := groundParameterMenu n rate L hc
  have value (b : Ang) (z : X) (y : X) :
      p.packet ((b,(v:ℝ) • z),y) =
        expandingForm host (G.radius a d) (p.normalizedGround l v (b,z),y) :=
    congrFun (p.normalized_ground_packet l v single rate L hc cut coords grade powers) ((b,z),y)
  have regular := p.normalized_ground_smooth l v
  refine ⟨?_,?_,?_⟩
  · intro b hb z hz y k hk
    let x := (v:ℝ)⁻¹ • z
    have restore : (v:ℝ) • x = z := smul_inv_smul₀ v.property.ne' z
    have hit : (v:ℝ) • x ∈ tsupport χ := restore.symm ▸ hz
    let g := fun t : Ang => p.normalizedGround l v (t,x)
    let F₀ := fun w : Wide => p.packet ((w.1.1,(v:ℝ) • x),w.2)
    have sg : ContDiff ℝ ∞ g := regular.comp (contDiff_id.prodMk contDiff_const)
    have sf : ContDiff ℝ ∞ F₀ := p.packet_smooth.comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)
    have rel : (fun t => angularSiteJet p.packet k ((t,z),y)) =
        (fun t => angularSiteJet F₀ k ((t,0),y)) := by
      funext t
      simp only [angularSiteJet,F₀,restore]
    rw [rel]
    apply (angularSiteJet_broad_bound F₀ sf k (q+1) 0 y b).trans
    let fst := ContinuousLinearMap.fst ℝ Ang X
    have nf : ‖fst‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      rw [one_mul]
      exact norm_fst_le w
    have jets (j : ℕ) (hj : j ≤ m) :
        ‖iteratedFDeriv ℝ j (g ∘ fst) (b,0)‖ ≤ L := by
      have bill := material_affine_slice_bound g sg 0 fst nf (b,0) j
      simp only [zero_add] at bill
      exact bill.trans (angles b hb x hit j hj)
    have eq : F₀ = fun w : Wide =>
        expandingForm host (G.radius a d) ((g ∘ fst) w.1,w.2) := funext fun w => value w.1.1 x w.2
    rw [eq]
    exact (ground_packet_envelope.{uAngle} n m rate L hc one).choose_spec.2
      (g ∘ fst) (sg.comp fst.contDiff) (b,0) jets (floor b hb _ hit) _ radius y _
        (by unfold m; omega)
  · intro θ z hz y k hk
    let g := fun x : X => p.normalizedGround l v (key θ,x)
    have sg : ContDiff ℝ ∞ g := regular.comp (contDiff_const.prodMk contDiff_id)
    let snd := ContinuousLinearMap.snd ℝ Ang X
    have ns : ‖snd‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      rw [one_mul]
      exact norm_snd_le w
    have jets (j : ℕ) (hj : j ≤ m) :
        ‖iteratedFDeriv ℝ j (g ∘ snd) (0,z)‖ ≤ L := by
      have bill := material_affine_slice_bound g sg 0 snd ns (0,z) j
      simp only [zero_add] at bill
      exact bill.trans (sites θ z hz j hj)
    let F₀ := fun w : Wide => p.packet ((key θ,(v:ℝ) • w.1.2),w.2)
    have sf : ContDiff ℝ ∞ F₀ := p.packet_smooth.comp
      ((contDiff_const.prodMk ((contDiff_snd.comp contDiff_fst).const_smul (v:ℝ))).prodMk contDiff_snd)
    let embed : X × X →L[ℝ] Wide :=
      ((0 : X × X →L[ℝ] Ang).prod (ContinuousLinearMap.fst ℝ X X)).prod
        (ContinuousLinearMap.snd ℝ X X)
    have cost : ‖embed‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      change ‖(((0:Ang),t.1),t.2)‖ ≤ 1*‖t‖
      simp [Prod.norm_def]
    have bill := material_affine_slice_bound F₀ sf 0 embed cost (z,y) k
    simp only [zero_add] at bill
    apply bill.trans
    have eq : F₀ = fun w : Wide =>
        expandingForm host (G.radius a d) ((g ∘ snd) w.1,w.2) := funext fun w => value (key θ) w.1.2 w.2
    rw [eq]
    exact (ground_packet_envelope.{uAngle} n m rate L hc one).choose_spec.2
      (g ∘ snd) (sg.comp snd.contDiff) (0,z) jets (floor _ (inside θ) _ hz) _ radius y k hk
  · intro θ z hz
    simpa only [norm_iteratedFDeriv_zero] using sites θ z hz 0 (Nat.zero_le _)

#print axioms separate_ground_rows
end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
