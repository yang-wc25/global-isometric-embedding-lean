import CriticalEmbedding.Coefficients.NativeTerminalElection
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull

/-! At a fixed material point and pulse the entire torus is tested against one
normal parameter. The lifted angular variables and a nonzero normal left
vector have smaller total dimension than the held kernel. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Par" => NormalCoefficientParameters n
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Nrm" => normalSpace (I := Iₘ) f

theorem fourHarmonic_real_smooth : ContDiff ℝ ∞ (fun t : ℝ => fourHarmonicColumn (t : Real.Angle)) := by
  let g : ℝ → Fin 4 → ℝ := fun t => ![Real.cos t,Real.sin t,Real.cos (2*t),Real.sin (2*t)]
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> dsimp [g] <;> fun_prop
  have two (s : ℝ) : (2 : ℕ) • (s : Real.Angle)=((2*s : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_nsmul,two_nsmul,two_mul]
  let toColumn : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have same : (fun t : ℝ => fourHarmonicColumn (t : Real.Angle)) = toColumn ∘ g := by
    funext t
    apply PiLp.ext
    intro j
    fin_cases j <;> simp only [Function.comp_apply,toColumn,g,fourHarmonicColumn,
      two,Real.Angle.cos_coe,Real.Angle.sin_coe,PiLp.coe_symm_continuousLinearEquiv] <;> rfl
  rw [same]
  exact toColumn.contDiff.comp hg

theorem integerEnergyValue_lift_smooth (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (i : OldLine n) :
    ContDiff ℝ ∞ (fun v : Ang => integerEnergyValue A (fun j => (v j : Real.Angle)) i) := by
  let h (v : Ang) := markedIntegerRate (A i) v
  have smooth : ContDiff ℝ ∞ h := ContDiff.sum (fun j _ => contDiff_const.mul (contDiff_apply ℝ _ j))
  have angle (v : Ang) : markedIntegerAngle (A i) (fun j => (v j : Real.Angle)) = (h v : Real.Angle) := by
    simpa [markedIntegerAngle,h] using markedIntegerAngle_line (A i) 0 v 1
  simp only [integerEnergyValue,angle]
  exact accelerationEnergyCoordinates.toContinuousLinearEquiv.contDiff.comp (fourHarmonic_real_smooth.comp smooth)

def energyColumnOperator {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    EnergyColumnSpace V →L[ℝ] (FourEnergy →L[ℝ] V) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp energyColumnEquiv.symm.toLinearMap).toContinuousLinearMap

theorem energyColumnOperator_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (H : FourEnergy →ₗ[ℝ] V) (u : FourEnergy) : energyColumnOperator (fourEnergyColumns H) u = H u :=
  congrArg (fun B : FourEnergy →ₗ[ℝ] V => B u) (energyColumnEquiv.symm_apply_apply H)

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
  {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)

local notation "Src" => (Fin k → ℝ) × (Ang × Nrm x)

def fixedSlowEquation (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M) {k : ℕ}
    (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (R : OldLine n → (Fin (n/20) → ℝ) → (Fin (2*n-1) → ℝ) →L[ℝ] ℝ)
    (z : (Fin k → ℝ) × ((Fin (n/20) → ℝ) × normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) :
    Fin (2*n-1) → ℝ :=
  fun w => ∑ i : OldLine n, R i z.2.1 (Pi.single w 1) * inner ℝ z.2.2
    (seed.parameterNormal x (coord z.1 i) (integerEnergyValue A (fun j => (z.2.1 j : Real.Angle)) i))

include seed x coord A in
theorem fixedSlowEquation_smooth (R : OldLine n → Ang → Frm →L[ℝ] ℝ) (U : Set Ang)
    (hR : ∀ i,ContDiffOn ℝ ∞ (R i) U) :
    ContDiffOn ℝ ∞ (fixedSlowEquation seed x coord A R : Src → Frm)
      ((univ : Set (Fin k → ℝ)) ×ˢ (U ×ˢ (univ : Set (Nrm x)))) := by
  letI : NormedSpace ℝ (EnergyColumnSpace (Nrm x)) :=
    PiLp.normedSpace (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => Nrm x)
  let v : Src → Ang := fun z => z.2.1
  have hv : ContDiff ℝ ∞ v := contDiff_fst.comp contDiff_snd
  have hl : ContDiff ℝ ∞ (fun z : Src => z.2.2) := contDiff_snd.comp contDiff_snd
  apply contDiffOn_pi.mpr
  intro w
  change ContDiffOn ℝ ∞ (fun z : Src => ∑ i : OldLine n, R i z.2.1 (Pi.single w 1) *
    inner ℝ z.2.2 (seed.parameterNormal x (coord z.1 i) (integerEnergyValue A (fun j => (z.2.1 j : Real.Angle)) i)))
    ((univ : Set (Fin k → ℝ)) ×ˢ (U ×ˢ (univ : Set (Nrm x))))
  apply ContDiffOn.sum
  intro i _
  letI : NormedAddCommGroup (FourEnergy →L[ℝ] Nrm x) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := FourEnergy) (F := Nrm x)
  let op : EnergyColumnSpace (Nrm x) →L[ℝ] (FourEnergy →L[ℝ] Nrm x) := energyColumnOperator
  have hop : ContDiff ℝ ∞ (fun h : EnergyColumnSpace (Nrm x) => op h) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := EnergyColumnSpace (Nrm x))
      (F := FourEnergy →L[ℝ] Nrm x) (n := ∞) op
  have hparam : ContDiff ℝ ∞ (fun y : Src => coord y.1 i) :=
    (contDiff_apply ℝ (fun _ : OldLine n => FourEnergy →L[ℝ] ReferenceAmbient n) i).fun_comp
      (coord.contDiff.fun_comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Src → (Fin k → ℝ))))
  have hcolumns : ContDiff ℝ ∞ (fun y : Src => seed.parameterColumns x (coord y.1 i)) :=
    (seed.parameterColumns_contDiff x).fun_comp hparam
  have hcoef : ContDiff ℝ ∞ (fun y : Src => op (seed.parameterColumns x (coord y.1 i))) :=
    hop.fun_comp hcolumns
  have hval := hcoef.clm_apply ((integerEnergyValue_lift_smooth A i).comp hv)
  have maps : MapsTo v ((univ : Set (Fin k → ℝ)) ×ˢ (U ×ˢ (univ : Set (Nrm x)))) U := fun _ hz => hz.2.1
  have hfac := ((hR i).comp hv.contDiffOn maps).clm_apply
    (contDiffOn_const (c := (Pi.single w 1 : Frm)))
  simpa only [v,op,Function.comp_apply,UnitReferenceSeed.parameterColumns,energyColumnOperator_apply] using
    hfac.mul (hl.inner ℝ hval).contDiffOn

include seed x coord A in
theorem fixedSlowEquation_submersive (R : OldLine n → Ang → Frm →L[ℝ] ℝ) (z : Src)
    (hd : DifferentiableAt ℝ (fixedSlowEquation seed x coord A R : Src → Frm) z)
    (rank : ∀ i,3 ≤ Module.finrank ℝ (seed.deformed (coord z.1) i x).toLinearMap.range)
    (hn : z.2.2 ≠ 0) (detect : ∀ w : Frm,(∀ i,R i z.2.1 w=0) → w=0) :
    Surjective (fderiv ℝ (fixedSlowEquation seed x coord A R : Src → Frm) z) := by
  intro t
  let F : Module.Dual ℝ Frm := (Pi.basisFun ℝ (Fin (2*n-1))).constr ℝ t
  let row (i : OldLine n) := (R i z.2.1).toLinearMap
  let read := integerEnergyValue A (fun j => (z.2.1 j : Real.Angle))
  obtain ⟨c,hc⟩ := exists_tensor_sum_of_detects row detect F
  choose H hh hr using fun i => exists_rank_three_scalar_reading (seed.parameterNormal x (coord z.1 i)) z.2.2 hn (read i)
    ((fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _) (seed.moved_normal_rank (coord z.1) x i (rank i)) (c i)
  obtain ⟨u,hu⟩ := seed.normalVelocity_lifts (coord z.1) x H (fun i _ => hh i)
  have target (w : Fin (2*n-1)) : seed.movedReading (coord z.1) x row z.2.2 read u (Pi.single w 1) = t w := by
    change scalarIncidenceVariation row z.2.2 read (seed.normalVelocity (coord z.1) x u) (Pi.single w 1)=_
    rw [hu,scalarIncidenceVariation_apply]
    calc
      _ = ∑ i,row i (Pi.single w 1)*c i := Finset.sum_congr rfl fun i _ => congrArg (fun d : ℝ => row i (Pi.single w 1)*d) (hr i)
      _ = F (Pi.single w 1) := hc _
      _ = t w := by
        simpa only [F,Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin (2*n-1))).constr_basis ℝ t w
  let direction : Src := (coord.symm u,0)
  let ray (s : ℝ) := z+s•direction
  have h0 : ray 0=z := by simp [ray]
  have dr : HasDerivAt ray direction 0 := by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun s => ?_
    change (0 : Src) = (z+s•direction) - (z+(0:ℝ)•direction) - (s-0)•direction
    simp
  have hj : HasFDerivAt (fixedSlowEquation seed x coord A R) (fderiv ℝ (fixedSlowEquation seed x coord A R) z) (ray 0) := by
    simpa only [h0] using hd.hasFDerivAt
  have jac := hj.comp_hasDerivAt 0 dr
  refine ⟨direction,funext fun w => ?_⟩
  let ev : Frm →L[ℝ] ℝ := ContinuousLinearMap.proj w
  have eval := ev.hasFDerivAt.comp_hasDerivAt 0 jac
  have obs := seed.movedReading_hasDerivAt (coord z.1) u x row z.2.2 read (Pi.single w 1)
  have eq (s : ℝ) : fixedSlowEquation seed x coord A R (ray s) w =
      ∑ i,row i (Pi.single w 1) * inner ℝ z.2.2.val (seed.deformed (coord z.1+s•u) i x (read i)) := by
    change (∑ i,R i (z.2.1+s•(0 : Ang)) (Pi.single w 1) * inner ℝ (z.2.2+s•(0 : Nrm x))
      (seed.parameterNormal x (coord (z.1+s•coord.symm u) i)
        (integerEnergyValue A (fun j => ((z.2.1+s•(0 : Ang)) j : Real.Angle)) i))) = _
    simp only [smul_zero,add_zero,map_add,map_smul,coord.apply_symm_apply] <;> rfl
  exact (eval.unique (obs.congr_of_eventuallyEq (Filter.Eventually.of_forall eq))).trans (target w)

private local instance fixedSlowCompressionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Y" => StressCoordinateModel n
variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

/-- Original compression in the material chart at x, restricted to the
actual kernel of the measured held map at this specific old torus lift. -/
def fixedSlowCompression (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
    (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (lo hi ε δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (pulse : Icc lo hi) (a : NormalCoefficientParameters n) (v : Fin (n/20) → ℝ) :
    let y : Host := (extChartAt Iₘ x x,v,pulse.val)
    let H := nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b x D raw z m ρ θ d ds δ C ε
    (H y).ker →ₗ[ℝ] Nrm x :=
  let y : Host := (extChartAt Iₘ x x,v,pulse.val)
  let H := nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) b x D raw z m ρ θ d ds δ C ε
  (∑ i : OldLine n, (chartOptionalRow (I := Iₘ) D raw z sf ds b x i y).toLinearMap.smulRight
    (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i))).domRestrict (H y).ker

theorem fixedSlowCompression_apply (pulse : Icc lo hi) (a : Par) (v : Ang)
    (Q : ((nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b x D raw z m ρ θ d ds δ C ε) (extChartAt Iₘ x x,v,pulse.val)).ker) :
    fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse a v Q =
      ∑ i, (chartOptionalRow (I := Iₘ) D raw z sf ds b x i (extChartAt Iₘ x x,v,pulse.val) Q.val) •
        seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i) := by
  simp only [fixedSlowCompression,LinearMap.domRestrict_apply,LinearMap.sum_apply,LinearMap.smulRight_apply] <;> rfl

theorem fixedSlowCompression_bad_null (hn : 100≤n) (hinj : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ) (pulse : Icc lo hi) :
    volume {p : Fin k → ℝ | coord p∈Metric.closedBall (0 : Par) r ∧ ∃ v : Ang,
      ¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse (coord p) v)}=0 := by
  let slow (v : Ang) : Host := (extChartAt Iₘ x x,v,pulse.val)
  let H := nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) b x D raw z m ρ θ d ds δ C ε
  let T (p : Fin k → ℝ) (v : Ang) : (H (slow v)).ker →ₗ[ℝ] Nrm x :=
    fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse (coord p) v
  let bad : Set Src := {s | coord s.1∈Metric.closedBall (0 : Par) r ∧ s.2.2≠0 ∧ ∀ Q, inner ℝ s.2.2 (T s.1 s.2.1 Q)=0}
  apply measure_mono_null (t := Prod.fst '' bad)
  · rintro p ⟨hp,v,fail⟩
    obtain ⟨y,hy⟩ : ∃ y : Nrm x, y∉(T p v).range := by
      by_contra! full
      exact fail (fun u => full u)
    let L := (T p v).range
    let l := y-L.starProjection y
    have hl : l≠0 := fun h => hy (L.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
    have ho : l∈Lᗮ := Submodule.sub_starProjection_mem_orthogonal (K := L) y
    exact ⟨(p,v,l),⟨hp,hl,fun Q => (L.mem_orthogonal' l).mp ho _ ⟨Q,rfl⟩⟩,rfl⟩
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume bad Prod.fst
  intro s hs
  obtain ⟨hp,hl,hzero⟩ := hs
  obtain ⟨U,ho,hy,_,fr,_,ker,hr,_,span,_,_,_⟩ := frames x x (mem_extChartAt_source (I := Iₘ) x) s.2.1 pulse
  let R (i : OldLine n) (v : Ang) : Frm →L[ℝ] ℝ := frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (slow v)
  let O := slow ⁻¹' U
  have hc : ContDiff ℝ ∞ slow := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hopen : IsOpen O := ho.preimage hc.continuous
  let W := (univ : Set (Fin k → ℝ)) ×ˢ (O ×ˢ (univ : Set (Nrm x)))
  have hW : IsOpen W := isOpen_univ.prod (hopen.prod isOpen_univ)
  have hsW : s∈W := ⟨mem_univ _,hy,mem_univ _⟩
  let eqn : Src → Frm := fixedSlowEquation seed x coord z.oldRows R
  have smooth : ContDiffOn ℝ ∞ eqn W := fixedSlowEquation_smooth seed x coord z.oldRows R O
    (fun i => (hr i).comp hc.contDiffOn (fun _ h => h))
  have eq0 (t : Src) (ht : t∈W) (hbad : t∈bad) : eqn t=0 := by
    funext j
    let u := (Pi.single j 1 : Frm)
    let y := slow t.2.1
    let q := ∑ i, u i • fr i y
    have hker : q∈(H y).ker := by
      rw [← (ker y ht.2.1).2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    have hz := hbad.2.2 (⟨q,hker⟩ : (H y).ker)
    change inner ℝ t.2.2 (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse (coord t.1) t.2.1 ⟨q,hker⟩)=0 at hz
    rw [fixedSlowCompression_apply,inner_sum] at hz
    let coefficient (i : OldLine n) := chartOptionalRow (I := Iₘ) D raw z sf ds b x i y q
    let column (i : OldLine n) : Nrm x :=
      seed.parameterNormal x (coord t.1 i) (integerEnergyValue z.oldRows (fun l => (t.2.1 l : Real.Angle)) i)
    have scalar : (∑ i, coefficient i * inner ℝ t.2.2 (column i)) = 0 := calc
      _ = ∑ i, inner ℝ t.2.2 (coefficient i • column i) :=
        Finset.sum_congr rfl fun i _ => (real_inner_smul_right t.2.2 (column i) (coefficient i)).symm
      _ = 0 := hz
    change eqn t j = (0 : ℝ)
    simpa only [eqn,fixedSlowEquation,R,frameOptionalRow,rowInFrame_apply,coefficient,column,u,q,y,slow] using scalar
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have sur := fixedSlowEquation_submersive seed x coord z.oldRows R s
    ((smooth.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)) (rank _ hp) hl
    (fun w hw => detect_of_span (fun i => (R i s.2.1).toLinearMap) Finset.univ (span _ count) w (fun i => hw i.val))
  have hdimN : Module.finrank ℝ (Nrm x)=n-1 :=
    referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hinj
  have dim : Module.finrank ℝ Src < k + Module.finrank ℝ (fderiv ℝ eqn s).toLinearMap.range := by
    rw [LinearMap.range_eq_top.mpr sur,finrank_top]
    simp only [Module.finrank_prod,Module.finrank_fin_fun,hdimN]
    omega
  obtain ⟨V₀,hV,hsv,_,null⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    (A := Src) (F := Frm) (p := k) (f := eqn) (α := (Prod.fst : Src → Fin k → ℝ)) (x := s)
    hW smooth contDiff_fst.contDiffOn hsW (eq0 s hsW ⟨hp,hl,hzero⟩) dim
  refine ⟨V₀∩W,hV.inter hW,⟨hsv,hsW⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨hb,ht⟩,rfl⟩
  exact ⟨t,⟨ht.1,eq0 t ht.2 hb⟩,rfl⟩

/-- One parameter in every prescribed positive-volume part of the normal ball
works at all old angles for this fixed slow material-pulse point. -/
theorem elect_fixedSlowCompression (hn : 100≤n) (hinj : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ) (pulse : Icc lo hi)
    (P : Set (Fin k → ℝ)) (hP : 0<volume P) (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P,∀ v : Ang,Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse (coord p) v) := by
  by_contra h
  let bad : Set (Fin k → ℝ) := {p | coord p ∈ Metric.closedBall (0 : Par) r ∧ ∃ v : Ang,
    ¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse (coord p) v)}
  have hz : volume bad = 0 := fixedSlowCompression_bad_null (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed x coord D raw z m ρ sf θ d ds b g lo hi ε δ C hn hinj r κ rank frames pulse
  have sub : P ⊆ bad := by
    intro p hp
    exact ⟨hsub p hp,not_forall.mp (fun all => h ⟨p,hp,all⟩)⟩
  exact (ne_of_gt hP) (measure_mono_null sub hz)

#print axioms fixedSlowCompression_bad_null
#print axioms elect_fixedSlowCompression

end CriticalEmbedding.Coefficients.FlagStarRows

