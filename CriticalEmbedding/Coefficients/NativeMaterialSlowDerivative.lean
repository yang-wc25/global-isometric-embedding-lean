import CriticalEmbedding.Coefficients.NativeFastPencilVariation
import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import CriticalEmbedding.Coefficients.NativeKernelJetWindows

/-! Material derivatives of the solved held stack at the angle and
pulse produced by the installation. A real angle lift is recentered at
the marked point so that the estimate takes place in a fixed compact
box, independently of the terminal width. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.FiniteInstallationFamily
open scoped AtlasParameterInstances

section MaterialDerivative

variable {X A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The physical material curve expressed in a real lift based at
`a`. The material point and the pulse are free to move. -/
def scaledMaterialTrace (H : X×(A×ℝ) → Y) (φ : X → A) (p : X → ℝ)
    (s : ℝ) (x : X) (a : A) (y : X) : Y :=
  H (y,a+s⁻¹ • (φ y-φ x),p y)

theorem scaledMaterialTrace_derivative (H : X×(A×ℝ) → Y) (φ : X → A) (p : X → ℝ)
    (x : X) (a : A) (s : ℝ) (hs : s≠0)
    (dH : DifferentiableAt ℝ H (x,a,p x)) (dφ : DifferentiableAt ℝ φ x)
    (dp : DifferentiableAt ℝ p x) (v : X) :
    s • fderiv ℝ (scaledMaterialTrace H φ p s x a) x v -
      fderiv ℝ H (x,a,p x) (0,fderiv ℝ φ x v,0) =
        s • fderiv ℝ H (x,a,p x) (v,0,fderiv ℝ p x v) := by
  let phase (y : X) := a+s⁻¹ • (φ y-φ x)
  let point (y : X) := (y,phase y,p y)
  have dhp : HasFDerivAt phase (s⁻¹ • fderiv ℝ φ x) x :=
    ((dφ.hasFDerivAt.sub_const (φ x)).const_smul s⁻¹).const_add a
  have dpt := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (dhp.prodMk dp.hasFDerivAt)
  have pt : point x=(x,a,p x) := by simp [point,phase]
  have dh : HasFDerivAt H (fderiv ℝ H (x,a,p x)) (point x) := by
    rw [pt]; exact dH.hasFDerivAt
  have comp := (dh.comp x dpt).fderiv
  change s • fderiv ℝ (H ∘ point) x v - _ = _
  rw [comp]
  let L := fderiv ℝ H (x,a,p x)
  let w := fderiv ℝ φ x v
  let u := fderiv ℝ p x v
  change s • L (v,s⁻¹ • w,u)-L (0,w,0)=s • L (v,0,u)
  have split : (v,s⁻¹ • w,u) = (v,(0:A),u)+s⁻¹ • ((0:X),w,(0:ℝ)) := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
  rw [split,map_add,map_smul,smul_add,smul_smul,mul_inv_cancel₀ hs,one_smul,add_sub_cancel_right]

theorem scaledMaterialTrace_bound (H : X×(A×ℝ) → Y) (φ : X → A) (p : X → ℝ)
    (x : X) (a : A) (s : ℝ) (hs : 0<s) (dH : DifferentiableAt ℝ H (x,a,p x))
    (dφ : DifferentiableAt ℝ φ x) (dp : DifferentiableAt ℝ p x) (v : X) :
    ‖s • fderiv ℝ (scaledMaterialTrace H φ p s x a) x v -
      fderiv ℝ H (x,a,p x) (0,fderiv ℝ φ x v,0)‖ ≤
        s * (‖fderiv ℝ H (x,a,p x)‖ * max 1 ‖fderiv ℝ p x‖) * ‖v‖ := by
  rw [scaledMaterialTrace_derivative H φ p x a s hs.ne' dH dφ dp v,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  let L := fderiv ℝ H (x,a,p x)
  let dpulse := fderiv ℝ p x
  have dom : ‖(v,(0:A),dpulse v)‖≤max 1 ‖dpulse‖*‖v‖ := by
    simp only [Prod.norm_def,norm_zero,max_le_iff]
    refine ⟨?_,⟨?_,?_⟩⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ‖dpulse‖) (norm_nonneg v)
    · exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg v)
    · exact (dpulse.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
  calc s * ‖L (v,(0:A),dpulse v)‖ ≤ s * (‖L‖ * (max 1 ‖dpulse‖*‖v‖)) :=
        mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left dom (norm_nonneg L))) hs.le
       _ = _ := by ring

private theorem continuousOn_norm_fderiv {f : X → Y} {s : Set X}
    (h : ContDiffOn ℝ ∞ (fderiv ℝ f) s) :
    ContinuousOn (fun x => ‖fderiv ℝ f x‖) s :=
  h.continuousOn.norm

end MaterialDerivative

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] : IsClosed (symmetricSquareRelations Z : Set (Z ⊗[ℝ] Z)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] : NormedAddCommGroup (SymmetricSquare Z) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations Z)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (c : M)

local notation "Mark" => HeldChartMark Model (n/20)
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw
local notation "H₀" => nativeIntegerHeldChart (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
local notation "sol" => nativeWindowSolution «D» raw z m ρ θ ds ε

/-- Every coordinate is lifted into the closed interval from `-π`
to `π` only at the center. Nearby differences use the genuine
material scalar rather than a branch of the principal argument. -/
def centeredMaterialAngle {r : ℕ} (φ : M → Fin r → ℝ) (s : ℝ) (x : M) : Fin r → ℝ :=
  fun j => Real.Angle.toReal (physicalTorusPhase φ s x j)

theorem centeredMaterialAngle_bound {r : ℕ} (φ : M → Fin r → ℝ) (s : ℝ) (x : M) :
    ‖centeredMaterialAngle φ s x‖ ≤ Real.pi := by
  apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
  intro j
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(Real.Angle.neg_pi_lt_toReal (physicalTorusPhase φ s x j)).le,Real.Angle.toReal_le_pi (physicalTorusPhase φ s x j)⟩

theorem centeredMaterialAngle_reduces {r : ℕ} (φ : M → Fin r → ℝ) (s : ℝ) (x y : M) :
    (fun j => (((centeredMaterialAngle φ s x+s⁻¹ • (φ y-φ x)) j : ℝ) : Real.Angle)) =
      physicalTorusPhase φ s y := by
  funext j
  change ((Real.Angle.toReal (physicalTorusPhase φ s x j)+s⁻¹*((φ y j)-(φ x j)):ℝ):Real.Angle)=_
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
  change ((φ x j/s : ℝ):Real.Angle)+((s⁻¹*(φ y j-φ x j):ℝ):Real.Angle)=((φ y j/s:ℝ):Real.Angle)
  rw [← Real.Angle.coe_add]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- One price on the material buffer applies to every terminal width,
every original point of that buffer, and every material direction.
The pulse here is the norm in the actual incoming state. -/
theorem incoming_held_slow_bound {N k : ℕ} (data : Recipe M «D».beforePulse k)
    (cols : InitialColumns M N «D».beforePulse k) (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : FiniteInstallationFamily.Scale)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (K : Set M) (hK : IsCompact K) (hc : K⊆(extChartAt IM c).source) :
    let chart := extChartAt IM c
    let pulse := incomingPulseMark data cols F st valid carry rp
    let p := fun y : Model => (pulse (chart.symm y)).val
    let φ := Φ ∘ chart.symm
    ∃ B : ℝ,0<B ∧ ∀ x∈K,∀ s : ℝ,0<s → ∀ v : Model,
      let u := chart x
      let a := centeredMaterialAngle Φ s x
      ‖s • fderiv ℝ (scaledMaterialTrace H₀ φ p s u a) u v -
        fderiv ℝ H₀ (u,a,p u) (0,fderiv ℝ φ u v,0)‖ ≤ s*B*‖v‖ := by
  intro chart pulse p φ
  let Ω : Set Mark := chart.target ×ˢ univ
  let S := nativeMarkBox (I := IM) (n := n) c K Real.pi (materialPulseLower k) (materialPulseUpper k)
  have ho := isOpen_extChartAt_target (I := IM) c
  have hΩ : IsOpen Ω := ho.prod isOpen_univ
  have sc : IsCompact S := nativeMarkBox_compact (I := IM) (n := n) c K hK hc Real.pi (materialPulseLower k) (materialPulseUpper k)
  have incl : S⊆Ω := fun y hy => ⟨(nativeMarkBox_inside (I := IM) (n := n) c K hc Real.pi (materialPulseLower k) (materialPulseUpper k) y hy).1,mem_univ _⟩
  have hh := nativeIntegerHeldChart_smooth (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε hf hd hs
  have hp₀ := incomingPulseMark_smooth data cols F st valid carry hw hp rp
  have psm : ContDiffOn ℝ ∞ p chart.target := (hp₀.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have phism : ContDiffOn ℝ ∞ φ chart.target :=
    ((masterSlowMap_smooth (fundedTorusAxis n) raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have kc : IsCompact (chart '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt (I := IM) c).mono hc)
  have ks : chart '' K ⊆ chart.target := by rintro _ ⟨x,hx,rfl⟩; exact chart.map_source (hc hx)
  have hDH : ContDiffOn ℝ ∞ (fderiv ℝ H₀) Ω := hh.fderiv_of_isOpen hΩ (by simp)
  have hDp : ContDiffOn ℝ ∞ (fderiv ℝ p) chart.target := psm.fderiv_of_isOpen ho (by simp)
  have hDHn : ContinuousOn (fun y => ‖fderiv ℝ H₀ y‖) Ω :=
    continuousOn_norm_fderiv (f := H₀) hDH
  obtain ⟨L,hL⟩ := sc.bddAbove_image (hDHn.mono incl)
  obtain ⟨U,hU⟩ := kc.bddAbove_image (hDp.continuousOn.norm.mono ks)
  refine ⟨max 1 L*max 1 U,mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro x hx s spos v u a
  have hu : u∈chart.target := chart.map_source (hc hx)
  have hmark : (u,a,p u)∈S := by
    refine ⟨⟨x,hx,rfl⟩,?_,(pulse (chart.symm u)).property⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact centeredMaterialAngle_bound Φ s x
  have hbase := incl hmark
  have estimate := scaledMaterialTrace_bound H₀ φ p u a s spos
    ((hh.contDiffAt (hΩ.mem_nhds hbase)).differentiableAt (by simp))
    ((phism.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp))
    ((psm.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)) v
  apply estimate.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  apply mul_le_mul_of_nonneg_left _ spos.le
  exact mul_le_mul ((hL ⟨(u,a,p u),hmark,rfl⟩).trans (le_max_right _ _))
    (max_le_max_left _ (hU ⟨u,⟨x,hx,rfl⟩,rfl⟩)) (zero_le_one.trans (le_max_left _ _))
    (zero_le_one.trans (le_max_left _ _))

/-- Each value of the recentered trace is exactly the actual held
operator at the physical torus phase, on the moving original stress
frame of the fixed material chart. -/
theorem materialTrace_original (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    {lo hi : ℝ} (p : M → Icc lo hi) (x y : M)
    (hx : x∈(extChartAt IM c).source) (hy : y∈(extChartAt IM c).source)
    (s : ℝ) (Q : StressCoordinateModel n) (j : Fin («D».beforePulse+1)) :
    let e := extChartAt IM c
    scaledMaterialTrace H₀ (Φ ∘ e.symm) (fun u => (p (e.symm u)).val) s (e x)
      (centeredMaterialAngle Φ s x) (e y) Q j =
      originalIntegerHeld (I := IM) («D» := «D») (code := code) raw z m ρ θ d ds δ C ε (y,physicalTorusPhase Φ s y,p y)
        (originalStressFrame (I := IM) b c y hy Q) j := by
  intro e
  let a := centeredMaterialAngle Φ s x+s⁻¹ • (Φ y-Φ x)
  have val := nativeIntegerHeldChart_original (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε hf hs y hy a (p y) Q j
  have lift : (fun i => ((a i:ℝ):Real.Angle))=physicalTorusPhase Φ s y := centeredMaterialAngle_reduces Φ s x y
  rw [lift] at val
  simpa only [scaledMaterialTrace,Function.comp_apply,e.left_inv hx,e.left_inv hy,a] using val

/-- The vertical term of the chain rule is exactly the two actual
master harmonics and their sum, row by row, in the material frame. -/
theorem held_chart_angular_read (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    {lo hi : ℝ} (ord : lo≤hi) (x : M) (hx : x∈(extChartAt IM c).source) (p : Icc lo hi)
    (a w : Fin (n/20) → ℝ) (Q : StressCoordinateModel n) (j : Fin («D».beforePulse+1)) :
    (fderiv ℝ H₀ ((extChartAt IM c) x,a,p.val) (0,w,0)) Q j =
      fastHeldRows «D» raw z d δ C code x (originalStressFrame (I := IM) b c x hx Q)
        (fun i => (a i : Real.Angle)) w j := by
  let u := extChartAt IM c x
  let line (t : ℝ) : Mark := (u,a+t • w,p.val)
  let v : Mark := (0,w,0)
  have dang : HasDerivAt (fun t : ℝ => a+t • w) w 0 := by
    have lineDeriv := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add a
    rw [one_smul] at lineDeriv
    exact lineDeriv
  have dline : HasDerivAt line v 0 :=
    (hasDerivAt_const (0:ℝ) u).prodMk (dang.prodMk (hasDerivAt_const (0:ℝ) p.val))
  have zero : line 0=(u,a,p.val) := by simp [line]
  have sm := nativeIntegerHeldChart_smooth (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε hf hd hs
  have mem : (u,a,p.val)∈(extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ)) :=
    ⟨(extChartAt IM c).map_source hx,mem_univ _⟩
  have differentiable := (sm.contDiffAt (((isOpen_extChartAt_target (I := IM) c).prod
    isOpen_univ).mem_nhds mem)).differentiableAt (by simp)
  have mapAt : HasFDerivAt H₀ (fderiv ℝ H₀ (u,a,p.val)) (line 0) := by
    rw [zero]; exact differentiable.hasFDerivAt
  let readings := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin («D».beforePulse+1) => ℝ)).toContinuousLinearMap
  let observe := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin («D».beforePulse+1) => ℝ) j).comp readings).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin («D».beforePulse+1))) Q)
  have observed := observe.hasFDerivAt.comp_hasDerivAt 0 (mapAt.comp_hasDerivAt 0 dline)
  let actual (t : ℝ) := originalIntegerHeld (I := IM) («D» := «D») (code := code) raw z m ρ θ d ds δ C ε
    (x,torusLine (fun i => (a i : Real.Angle)) w t,p) (originalStressFrame (I := IM) b c x hx Q) j
  have val (t : ℝ) : observe (H₀ (line t)) = actual t := by
    have ident := nativeIntegerHeldChart_original (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
      hf hs x hx (a+t • w) p Q j
    have torus : (fun i => (((a+t • w) i:ℝ):Real.Angle))=torusLine (fun i => (a i:Real.Angle)) w t :=
      funext fun i => Real.Angle.coe_add _ _
    rw [torus] at ident
    exact ident
  have first : HasDerivAt actual (observe (fderiv ℝ H₀ (u,a,p.val) v)) 0 :=
    observed.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (val t).symm)
  exact first.unique (hasDerivAt_pi.mp
    (fastHeldRows_hasDerivAt «D» raw z m ρ θ d ds ε δ C code ord x p (originalStressFrame (I := IM) b c x hx Q)
      (fun i => (a i:Real.Angle)) w) j)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
