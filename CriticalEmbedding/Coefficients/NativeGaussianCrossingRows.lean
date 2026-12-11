import CriticalEmbedding.NewBatch06.PhysicalLeftRestriction
import CriticalEmbedding.NewBatch06.PhysicalCrossingCertificate
import CriticalEmbedding.NewBatch06.CrossingSpectralInputs
import CriticalEmbedding.NewBatch06.PhysicalRootDivisors

/-! Moving the elected physical Gaussian matrices along a true ordinary
opening. The central real left columns have the prescribed affine
dependence on crossing time, and the right orientation is elected from
the same physical matrix pair. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Module Filter CriticalEmbedding.SignedPencils.P04
  CriticalEmbedding.NewBatch06
open scoped Classical BigOperators ContDiff Topology Matrix ComplexOrder Matrix.Norms.Elementwise

section Tables

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {Y A : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup A] [NormedSpace ℝ A]

local notation "Two" => (Fin 2 → ℝ)
local notation "Pair" => (ℝ×ℝ)

/-- Form the two measured output columns in their nominated order. -/
def openingReadTable (B : I → A →L[ℝ] Y →L[ℝ] ℝ) (r : Fin 2 → A) (l : K → Y) :
    Two →ₗ[ℝ] Matrix I K ℝ :=
  (Pi.basisFun ℝ (Fin 2)).constr ℝ (fun ν => Matrix.of (fun i k => B i (r ν) (l k)))

private theorem openingReadTable_basis (B : I → A →L[ℝ] Y →L[ℝ] ℝ) (r : Fin 2 → A) (l : K → Y)
    (ν : Fin 2) : openingReadTable B r l (Pi.single ν 1)=fun i k => B i (r ν) (l k) :=
  by
    let T : Fin 2 → Matrix I K ℝ := fun j => Matrix.of (fun i k => B i (r j) (l k))
    change (Pi.basisFun ℝ (Fin 2)).constr ℝ T (Pi.single ν 1) = T ν
    simpa only [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin 2)).constr_basis ℝ T ν

private theorem openingReadTable_restrict (B : I → A →L[ℝ] Y →L[ℝ] ℝ) (r : Fin 2 → A)
    (v : K → Y) (a c : K → ℝ) (b : Fin 2 → Two) :
    let row (s : K → ℝ) := ∑ i,s i • v i
    physicalRightColumns (openingReadTable B r ![row a,row c]) b =
      columnsOfRealImag (openingReadTable B r v (b 0)) (openingReadTable B r v (b 1)) * realPairColumns a c := by
  intro row
  have maps : openingReadTable B r ![row a,row c] = restrictPhysicalLeftPair (openingReadTable B r v) a c := by
    apply (Pi.basisFun ℝ (Fin 2)).ext
    intro ν
    rw [Pi.basisFun_apply]
    let L : Matrix K (Fin 2) ℝ := fun k i => ![a,c] i k
    change openingReadTable B r ![row a,row c] (Pi.single ν 1)=
      openingReadTable B r v (Pi.single ν 1) * L
    rw [openingReadTable_basis,openingReadTable_basis]
    apply Matrix.ext
    intro i h
    change B i (r ν) (![row a,row c] h)=∑ k,B i (r ν) (v k)*![a,c] h k
    have side : ![row a,row c] h=row (![a,c] h) := by fin_cases h <;> rfl
    rw [side]
    simp only [row,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [maps]
  exact physicalRightColumns_restrictPhysicalLeftPair _ _ _ _

/-- Recover the two-parameter input to the ordinary ratio theorem on
any original opening. Only the values on its central line and the
smoothness of its actual frames are used. -/
theorem opening_gaussian_germs
    (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (F : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ)
    (u : Pair → A) (r : Pair → Fin 2 → A) (l : Pair → Fin 2 → Y)
    (u₀ : A) (r₀ : Fin 2 → A) (v : K → Y) (a c₀ c₁ : K → ℝ)
    (atCenter : ∀ t,u (0,t)=u₀ ∧ r (0,t)=r₀ ∧
      l (0,t)=![∑ i,a i • v i,∑ i,(c₀+t • c₁) i • v i])
    (smooth : ∀ᶠ y in 𝓝 ((0,0):Pair),ContDiffAt ℝ ∞ u y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ ∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y)
    (b : Fin 2 → Two) :
    let P₀ := openingReadTable X r₀ v
    let V₀ := openingReadTable (fun i => F i u₀) r₀ v
    let P := fun y => openingReadTable X (r y) (l y)
    let V := fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)
    (∀ ν,∀ᶠ y in 𝓝 ((0,0):Pair),ContDiffAt ℝ ∞ (fun z => P z (b ν)) y) ∧
    (∀ ν,∀ᶠ y in 𝓝 ((0,0):Pair),ContDiffAt ℝ ∞ (fun z => V z (b ν)) y) ∧
    ∀ t,physicalRightColumns (P (0,t)) b=columnsOfRealImag (P₀ (b 0)) (P₀ (b 1)) * realPairColumns a (c₀+t • c₁) ∧
      physicalRightColumns (V (0,t)) b=columnsOfRealImag (V₀ (b 0)) (V₀ (b 1)) * realPairColumns a (c₀+t • c₁) := by
  intro P₀ V₀ P V
  have evaluate (L : Pair → Two →ₗ[ℝ] Matrix I (Fin 2) ℝ) (e : Two) (y : Pair)
      (h : ∀ j,ContDiffAt ℝ ∞ (fun z => L z (Pi.single j 1)) y) :
      ContDiffAt ℝ ∞ (fun z => L z e) y := by
    have expand : e = e 0 • Pi.single (0 : Fin 2) (1 : ℝ) + e 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
      funext j
      fin_cases j <;> simp
    rw [expand]
    simp only [map_add,map_smul]
    have scalar (j : Fin 2) : ContDiffAt ℝ ∞ (fun _ : Pair => e j) y := contDiffAt_const
    exact ((scalar 0).smul (h 0)).add ((scalar 1).smul (h 1))
  constructor
  · intro ν
    filter_upwards [smooth] with y hy
    apply evaluate P (b ν) y
    intro j
    dsimp only [P]
    simp_rw [openingReadTable_basis]
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    have hr : ContDiffAt ℝ ∞ (fun z => X i (r z j)) y :=
      (X i).contDiff.contDiffAt.comp (f := fun z => r z j) y (hy.2.1 j)
    exact hr.clm_apply (hy.2.2 k)
  constructor
  · intro ν
    filter_upwards [smooth] with y hy
    apply evaluate V (b ν) y
    intro j
    dsimp only [V]
    simp_rw [openingReadTable_basis]
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    letI : SeminormedAddCommGroup (StrongDual ℝ Y) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Y) (F := ℝ)
    letI : NormedAddCommGroup (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    letI : SeminormedAddCommGroup (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    letI : NormedSpace ℝ (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    have hF : ContDiff ℝ ∞ (F i) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := A) (F := A →L[ℝ] Y →L[ℝ] ℝ) (F i)
    have hu : ContDiffAt ℝ ∞ (fun z => F i (u z)) y := hF.contDiffAt.comp (f := u) y hy.1
    exact (hu.clm_apply (hy.2.1 j)).clm_apply (hy.2.2 k)
  · intro t
    obtain ⟨hu,hr,hl⟩ := atCenter t
    dsimp only [P,V,P₀,V₀]
    rw [hu,hr,hl]
    exact ⟨openingReadTable_restrict X r₀ v a (c₀+t • c₁) b,
      openingReadTable_restrict (fun i => F i u₀) r₀ v a (c₀+t • c₁) b⟩

/-- The spectral sign can reverse the second physical right vector.
The left rows used by the angular opening are exactly those selected
by the compatibility and Gram tests on that orientation. -/
theorem elect_original_crossing_rows (P V : Two →ₗ[ℝ] Matrix I K ℝ)
    (good : let e : Fin 2 → Two := fun ν => Pi.single ν (1:ℝ)
      let X := columnsOfRealImag (P (e 0)) (P (e 1))
      let F := columnsOfRealImag (V (e 0)) (V (e 1))
      9≤((phaseRowGram X F).map Complex.re).rank ∧ ∃ v : K → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X F i v)) :
    ∃ d : Two,(d=Pi.single 1 1 ∨ d= -Pi.single 1 1) ∧ ∃ a c₀ c₁ : K → ℝ,
      LinearIndependent ℝ ![a,c₀] ∧
      let b := ![Pi.single 0 (1:ℝ),d]
      let X := columnsOfRealImag (P (b 0)) (P (b 1))
      let F := columnsOfRealImag (V (b 0)) (V (b 1))
      0<physicalRealForm X F a a ∧ 0<physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀=0 ∧
      ∀ t : ℝ,physicalCompatibilityRealForm X F a (c₀+t • c₁)=0 ∧
        physicalCompatibilityImagForm X F a (c₀+t • c₁)=0 ∧ physicalImagForm X F a (c₀+t • c₁)=t := by
  let e : Fin 2 → Two := fun ν => Pi.single ν (1:ℝ)
  obtain ⟨d,hd,_,a,c₀,c₁,_,hc⟩ := exists_physical_right_crossing_certificate P V (e 0) (e 1) good.1 good.2
  let b := ![e 0,d]
  let S := physicalRealForm (columnsOfRealImag (P (b 0)) (P (b 1))) (columnsOfRealImag (V (b 0)) (V (b 1)))
  have ha : 0<S a a := hc.1
  have hb : 0<S c₀ c₀ := hc.2.1
  have orth : S a c₀=0 := hc.2.2.1
  have ind : LinearIndependent ℝ ![a,c₀] := by
    apply linearIndependent_fin2.mpr
    change c₀≠0 ∧ ∀ t : ℝ,t • c₀≠a
    constructor
    · rintro rfl
      simpa using hb
    · intro t ht
      have linked : S (t • c₀) c₀=0 := by rw [ht]; exact orth
      have h : t*S c₀ c₀=0 := by simpa using linked
      have z := (mul_eq_zero.mp h).resolve_right hb.ne'
      have a0 : a=0 := by simpa [z] using ht.symm
      exact ha.ne' (by simp [a0])
  exact ⟨d,hd,a,c₀,c₁,ind,hc⟩

end Tables

section Spectrum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "T" => (ℝ×ℝ)
local notation "D₂" => (Fin 2 → ℝ)

/-- Positive opening and an interior crossing time on the same
two-parameter physical table. The simple-root branch, Hessian,
positive weighted Gram, two speed floors and the transverse irrational
ratio all refer to the two columns at this point. -/
def OriginalOpeningSpectrum (P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → D₂)
    (whereGood : T → Prop) (δ : ℝ) : Prop :=
  ∃ (p t c : ℝ) (d : ℚ) (root : T → ℂ) (H : T → Matrix ι ι ℂ),
    let U := fun s => rightChartColumns (physicalRightColumns (P s) b) (root s)
    let A := fun s => rightChartColumns (physicalRightColumns (V s) b) (root s)
    let Z := fun s => sqrtWeightedColumns (phaseImaginaryWeight (H s)) (U s)
    let ratio := fun s => spectralRatio (gramCross (Z s)) (gramDet (Z s))
    let y := (p,t)
    0<p ∧ p<δ ∧ 0<t ∧ t<δ ∧ whereGood y ∧ 0<c ∧
      ContDiffAt ℝ ∞ root y ∧ ‖root y‖<1 ∧ phaseCompatibilityMatrix (U y) (A y)=0 ∧
      ContDiffAt ℝ ∞ H y ∧ (H y).transpose=H y ∧ H y*U y=A y ∧ (phaseImaginaryWeight (H y)).PosDef ∧
      (phaseRowGram (U y) (A y)).PosDef ∧ twoColumnGram (Z y)=phaseRowGram (U y) (A y) ∧
      c<spectralPlus (gramCross (Z y)) (gramDet (Z y)) ∧
      c < |spectralMinus (gramCross (Z y)) (gramDet (Z y))| ∧
      0<deriv (fun t' => ratio (p,t')) t ∧ ratio y=quadraticSurd d ∧ Irrational (ratio y)

/-- Select the opening parameter *after* purchasing the ratio reserve,
inside the same angular geometry neighborhood as all physical rows. -/
theorem buy_original_opened_spectrum (P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → D₂)
    (X F : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (δ : ℝ) (hδ : 0<δ)
    (good : T → Prop) (geometry : ∀ᶠ z in 𝓝 ((0,0):T),z.1≠0 → good z)
    (certificate : 0<physicalRealForm X F a a ∧ 0<physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀=0 ∧
      ∀ t : ℝ,physicalCompatibilityRealForm X F a (c₀+t • c₁)=0 ∧
        physicalCompatibilityImagForm X F a (c₀+t • c₁)=0 ∧ physicalImagForm X F a (c₀+t • c₁)=t)
    (positions : ∀ i,∀ᶠ y in 𝓝 ((0,0):T),ContDiffAt ℝ ∞ (fun z => P z (b i)) y)
    (velocities : ∀ i,∀ᶠ y in 𝓝 ((0,0):T),ContDiffAt ℝ ∞ (fun z => V z (b i)) y)
    (central : ∀ᶠ t in 𝓝 (0:ℝ),physicalRightColumns (P (0,t)) b=X*realPairColumns a (c₀+t • c₁) ∧
      physicalRightColumns (V (0,t)) b=F*realPairColumns a (c₀+t • c₁)) :
    OriginalOpeningSpectrum P V b good δ := by
  obtain ⟨ε,hε,window⟩ := Metric.eventually_nhds_iff.mp geometry
  let bound := min ε δ
  have hbound : 0<bound := lt_min hε hδ
  obtain ⟨q,l,t₀,r,μ,hl,hlt,htr,hr,hμ,hP,hV,matchRows,hzero,hbase,him,hfloor,hcenter⟩ :=
    exists_spectral_inputs_of_physical_crossing P V b 0 X F a c₀ c₁ bound hbound
      certificate.1 certificate.2.1 certificate.2.2.1 certificate.2.2.2 positions velocities central
  obtain ⟨root,H,_,_,_,_,L,R,η,c,C,ρ,ε',τ,hlL,hLt,htR,hRr,_,hc,_,hρ,_,_,_,all⟩ :=
    exists_uniform_physical_shifted_divisor_reserve P V b 0 X F a c₀ c₁ q
      hlt htr hμ hP hV matchRows hzero hbase him hfloor hcenter
  let p := min bound ρ/2
  have hp : 0<p := half_pos (lt_min hbound hρ)
  have pb : p<bound := (half_lt_self (lt_min hbound hρ)).trans_le (min_le_left _ _)
  have pr : dist p (0:ℝ)≤ρ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (half_le_self (lt_min hbound hρ).le).trans (min_le_right _ _)
  obtain ⟨_,_,_,family,ht,hit,_,_,_⟩ := all p pr
  have htpos := hl.trans (hlL.trans ht.1)
  have tb := ht.2.trans (hRr.trans hr)
  have near : dist (p,τ p) ((0,0):T) < ε := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos htpos] using
      max_lt (pb.trans_le (min_le_left _ _)) (tb.trans_le (min_le_left _ _))
  obtain ⟨ph,cp,_,cn,_⟩ := family (τ p) ⟨ht.1.le,ht.2.le⟩
  obtain ⟨derivative,_,smoothRoot,smallRoot,_,_,compat,smoothH,sym,graph,imag,_,gram,eq,_,_,_,_,_,_,_⟩ := ph
  refine ⟨p,τ p,c,q,root,H,hp,pb.trans_le (min_le_right _ _),htpos,tb.trans_le (min_le_right _ _),
    window near hp.ne',hc,smoothRoot,smallRoot,compat,smoothH,sym,graph,imag,gram,eq,cp,cn,
    (half_pos hμ).trans derivative,hit,?_⟩
  rw [hit]
  exact quadraticSurd_irrational q

end Spectrum

#print axioms opening_gaussian_germs
#print axioms elect_original_crossing_rows
#print axioms buy_original_opened_spectrum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
