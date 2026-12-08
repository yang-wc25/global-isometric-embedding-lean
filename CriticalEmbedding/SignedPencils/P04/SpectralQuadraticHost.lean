import CriticalEmbedding.SignedPencils.P03.QuadraticHostTest
import CriticalEmbedding.SignedPencils.P04.PhysicalShapeSpectralTime

/-! # The ambient quadratic host at the very same ordinary spectral hit

The analytic high-node chart fixes the angular neighborhood before the
ordinary spectral branch is opened. Its actual hitting point therefore
carries both the physical Gaussian and the analytic n−5 dimensional
ambient host with its uniform finite derivative menu.
-/

noncomputable section
open Set Filter Module Topology GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.SignedPencils.P03
open scoped InnerProductSpace ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P K ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A true projective ordinary host, together with the finite family of
directional derivatives paid for before the ambient quadratic is nominated. -/
def AmbientOrdinaryJetHost (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ) (x : P) : Prop :=
  let ξ := fun p : P => chart (1,p)
  let A := {p : P | finrank ℝ (mixedStressPencil j C (ξ p)).ker = 2}
  ∃ d : ℕ, ∃ H : OpenPartialHomeomorph (RectPivotData (r-2) 2 2 × (Fin d → ℝ)) A,
    ∃ z : RectPivotData (r-2) 2 2 × (Fin d → ℝ), ∃ rad : ℝ,
    ∃ menu : Finset (ℕ × (RectPivotData (r-2) 2 2 × (Fin d → ℝ))), ∃ n : ℕ, ∃ c : ℝ,
      finrank ℝ (RectPivotData (r-2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ V ∧
      0 < rad ∧ z ∈ H.source ∧ (H z).val = x ∧ IsCompact (Metric.closedBall z rad) ∧
      Metric.closedBall z rad ⊆ H.source ∧ AnalyticOnNhd ℝ (fun w => (H w).val) H.source ∧
      (∀ w ∈ Metric.closedBall z rad, 0 < sign * mixedStressPencil j C (ξ (H w).val) (ξ (H w).val) σ) ∧
      0 < c ∧ ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp chart.toLinearMap) = 1 →
        ∀ w ∈ Metric.closedBall z rad, ∃ h ∈ menu, h.1 ≤ n ∧
          c < |iteratedFDeriv ℝ h.1 (fun v => Q (ξ (H v).val)) w (fun _ => h.2)|

/-- The signed open ambient neighborhood simultaneously supports the single
and mixed quadratic tests and an analytic ordinary chart at each of its
ordinary points, with a closed ball on which the stress sign is retained. -/
theorem exists_signed_angular_jet_host_neighborhood {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    let ξ := fun p : P => chart (1,p)
    let A := {p : P | finrank ℝ (mixedStressPencil j C (ξ p)).ker = 2}
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧ (∀ x ∈ U ∩ A, AmbientOrdinaryJetHost r j C chart σ sign x) ∧
      (∀ O : Set P, IsOpen O → (O ∩ (U ∩ A)).Nonempty → ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 →
        ∃ p ∈ O ∩ (U ∩ A), Q (ξ p) ≠ 0) ∧
      ∀ O T : Set P, IsOpen O → IsOpen T → (O ∩ (U ∩ A)).Nonempty → (T ∩ (U ∩ A)).Nonempty →
        ∀ B : QuadraticMap ℝ (StrongDual ℝ V) (QuadraticForm ℝ (StrongDual ℝ V)), B ≠ 0 →
          ∃ p ∈ O ∩ (U ∩ A), ∃ q ∈ T ∩ (U ∩ A), B (ξ p) (ξ q) ≠ 0 := by
  obtain ⟨G,hG,hG₀,hsg,_,hquad,hpair⟩ := exists_signed_ordinary_quadratic_host hr j C hC hdim chart σ sign hsign hcor hn
  obtain ⟨d,V',hV',hV₀,hsize,_,hosts⟩ := exists_physical_mixed_stress_host_jet_floor hr j C hC hdim chart hcor hn
  let U := V' ∩ G
  refine ⟨U,hV'.inter hG,⟨hV₀,hG₀⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨H,z,rad,menu,n,c,hrad,hz,hxz,_,hsub,_,han,hc,hf⟩ := hosts x hx.1.1 hx.2
    have hr := continuous_subtype_val.continuousAt.comp (H.continuousAt hz)
    have hzG : (H z).val ∈ G := by
      rw [hxz]
      exact hx.1.2
    have hpre := hr.eventually (hG.mem_nhds hzG)
    obtain ⟨ε,hε,hg⟩ := Metric.mem_nhds_iff.mp hpre
    let rad' := min rad ε / 2
    have hrad' : 0 < rad' := half_pos (lt_min hrad hε)
    have hle : rad' ≤ rad := (half_le_self (lt_min hrad hε).le).trans (min_le_left _ _)
    have hlt : rad' < ε := (half_lt_self (lt_min hrad hε)).trans_le (min_le_right _ _)
    have hball := Metric.closedBall_subset_closedBall (x := z) hle
    refine ⟨d,H,z,rad',menu,n,c,hsize,hrad',hz,hxz,isCompact_closedBall z _,hball.trans hsub,
      han,fun w hw => hsg _ (hg (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hlt))),
      hc,fun Q hQ w hw => hf Q hQ w (hball hw)⟩
  · rintro O hO ⟨x,hx,hxu,hxa⟩ Q hQ
    obtain ⟨p,hp,hv⟩ := hquad (O ∩ V') (hO.inter hV') ⟨x,⟨hx,hxu.1⟩,hxu.2,hxa⟩ Q hQ
    exact ⟨p,⟨hp.1.1,⟨hp.1.2,hp.2.1⟩,hp.2.2⟩,hv⟩
  · rintro O T hO hT ⟨x,hx,hxu,hxa⟩ ⟨y,hy,hyu,hya⟩ B hB
    obtain ⟨p,hp,q,hq,hv⟩ := hpair (O ∩ V') (T ∩ V') (hO.inter hV') (hT.inter hV')
      ⟨x,⟨hx,hxu.1⟩,hxu.2,hxa⟩ ⟨y,⟨hy,hyu.1⟩,hyu.2,hya⟩ B hB
    exact ⟨p,⟨hp.1.1,⟨hp.1.2,hp.2.1⟩,hp.2.2⟩,q,⟨hq.1.1,⟨hq.1.2,hq.2.1⟩,hq.2.2⟩,hv⟩

def affineAngularSlice (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) :
    K →L[ℝ] StrongDual ℝ V :=
  chart.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ ℝ P).comp slice)

theorem affineAngularSlice_add (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (k : K) :
    chart (1,0) + affineAngularSlice chart slice k = chart (1,slice k) := by
  change chart (1,0) + chart (0,slice k) = _
  rw [← map_add]
  simp

/-- The actual complete jet, the ambient host and the Gaussian at the
point selected by the unique hitting time all use the displayed angle. -/
def OrdinarySpectralSeed (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ) (x : P)
    (right : Fin 2 → StrongDual ℝ V) (left : Fin 2 → S) (g : ℂ) (H : Matrix ι ι ℂ) (q : ℚ) : Prop :=
    let ξ := chart (1,x)
    let tab := fun ν => fullShapeJetTable j metric e (C,dC) ξ (right ν) left
    let U := rightChartColumns (openedRightTable (fun ν => (tab ν).1)) g
    let F := rightChartColumns (openedRightTable (fun ν => (tab ν).2)) g
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
    let d : ℂ := ((-4 * (phaseRowGram U F 0 1).im : ℝ) : ℂ)
    AmbientOrdinaryJetHost r j C chart σ sign x ∧ finrank ℝ (mixedStressPencil j C ξ).ker = 2 ∧
    0 < sign * mixedStressPencil j C ξ ξ σ ∧ (∀ i, mixedStressPencil j C ξ (right i) = 0) ∧
    (∀ i, left i ∈ C.ker ∧ ∀ β, mixedStressCovector j ξ β (left i) = 0) ∧
    ‖g‖ < 1 ∧ phaseCompatibilityMatrix U F = 0 ∧ (phaseRowGram U F).PosDef ∧
    HasDerivAt (physicalCompatibilityCurve U F) d 0 ∧ d ≠ 0 ∧
    spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q ∧
    OpenedScalarCorrection e ξ H U F

def OrdinarySpectralQuadraticHit (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ) (x : P) : Prop :=
  ∃ right : Fin 2 → StrongDual ℝ V, ∃ left : Fin 2 → S, ∃ g : ℂ, ∃ H : Matrix ι ι ℂ, ∃ q : ℚ,
    OrdinarySpectralSeed r j metric C dC e chart σ sign x right left g H q

/-- Elect a genuine spectral hitting point on the prescribed angular slice,
with the uniform ambient finite jet test and the true Gaussian at that very
point. Both ambient labels for a mixed determinant may subsequently be
restricted to arbitrary nonempty open patches. -/
theorem exists_spectral_quadratic_host_of_rank_and_readings {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC e u b₁ row
      let B := materialShapeTables j metric C dC e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h)) :
    let ξ := fun x : P => chart (1,x)
    let A := {x : P | finrank ℝ (mixedStressPencil j C (ξ x)).ker = 2}
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧
      (∃ k : K, slice k ∈ U ∧ OrdinarySpectralQuadraticHit r j metric C dC e chart σ sign (slice k)) ∧
      (∀ O : Set P, IsOpen O → (O ∩ (U ∩ A)).Nonempty → ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 →
        ∃ x ∈ O ∩ (U ∩ A), Q (ξ x) ≠ 0) ∧
      ∀ O T : Set P, IsOpen O → IsOpen T → (O ∩ (U ∩ A)).Nonempty → (T ∩ (U ∩ A)).Nonempty →
        ∀ B : QuadraticMap ℝ (StrongDual ℝ V) (QuadraticForm ℝ (StrongDual ℝ V)), B ≠ 0 →
          ∃ p ∈ O ∩ (U ∩ A), ∃ q ∈ T ∩ (U ∩ A), B (ξ p) (ξ q) ≠ 0 := by
  let u := chart (1,0)
  let D := affineAngularSlice chart slice
  have hnfull : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      (mixedStressRieszPencil j C)) := by
    intro Y
    obtain ⟨p,hp⟩ := hn Y
    exact ⟨D p,hp⟩
  obtain ⟨U,hU,hU₀,hhost,hquad,hmix⟩ :=
    exists_signed_angular_jet_host_neighborhood hr j C hC hdim chart σ sign hsign hcor hnfull
  let guard := (fun v : StrongDual ℝ V => (chart.symm v).2) ⁻¹' U
  have hopen : IsOpen guard := hU.preimage (continuous_snd.comp chart.symm.continuous)
  have hmem : u ∈ guard := by simpa [guard,u] using hU₀
  obtain ⟨_,_,p,right,left,g,H,τ,q,L,R,η,ρ,μ,c,_,_,_,_,_,hρ,_,_,window⟩ :=
    exists_full_shape_spectral_time_of_rank_and_readings_in j metric hm e C dC hC hdim u D σ sign hsign hn
      b₁ b₂ target hgood zero_lt_one guard (hopen.mem_nhds hmem)
  let s := ρ/2
  let y := ((C,dC),s)
  let z := (y,τ y)
  obtain ⟨_,_,_,_,_,_,hpoint,hτ,hhit,_,_,_,hgauss⟩ :=
    window (C,dC) (by simpa using hρ.le) s (half_pos hρ) (half_le_self hρ.le)
  obtain ⟨_,_,_,hrank,hsg,hkr,hkl,_,hg,hΩ,hd,hdne,_,_,_,_,hG,_,_,_,_,hguard⟩ :=
    hpoint (τ y) ⟨hτ.1.le,hτ.2.le⟩
  have hang : u + D (p z) = chart (1,slice (p z)) := affineAngularSlice_add _ _ _
  have hp : slice (p z) ∈ U := by
    change (chart.symm (u+D (p z))).2 ∈ U at hguard
    simpa only [hang,ContinuousLinearEquiv.symm_apply_apply] using hguard
  have hrank' : finrank ℝ (mixedStressPencil j C (chart (1,slice (p z)))).ker = 2 := hang ▸ hrank
  have atHit := hhost _ ⟨hp,hrank'⟩
  have hsg' : 0 < sign * mixedStressPencil j C (u + D (p z)) (u + D (p z)) σ := by
    obtain ⟨_,H',z',rad',_,_,_,_,radPos,_,atCenter,_,_,_,signed,_⟩ := atHit
    rw [hang]
    have retain := signed z' (Metric.mem_closedBall_self radPos.le)
    simpa only [atCenter] using retain
  refine ⟨U,hU,hU₀,⟨p z,hp,?_⟩,hquad,hmix⟩
  refine ⟨right z,left z,g z,H z,q,?_⟩
  unfold OrdinarySpectralSeed
  dsimp only
  rw [← hang]
  exact ⟨atHit,hrank,hsg',hkr,hkl,hg,hΩ,hG,
    hd,hdne,hhit,hgauss⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_signed_angular_jet_host_neighborhood
#print axioms CriticalEmbedding.SignedPencils.P04.exists_spectral_quadratic_host_of_rank_and_readings
