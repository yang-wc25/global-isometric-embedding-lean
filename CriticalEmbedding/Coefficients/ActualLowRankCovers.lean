import CriticalEmbedding.Coefficients.ExceptionalMarkCovers

/-! Low-rank charts in the original positive energy product and in the
original nonpolar first incidence, with the norm floor obtained from the
actual span of each finite set in the chosen local frame. -/
noncomputable section
open Set Bundle Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances Matrix.Norms.Elementwise

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow (I := I₀) D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)


local notation "root" => originalNominatedRoot (n := n) (M := M) (f := f) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

section Floors

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A finite table of spanning subsets has one strictly positive norm
floor. Empty unit spheres and empty eligible subset menus are included. -/
theorem finite_spanning_floors (row : OldLine n → W →L[ℝ] ℝ) (k : ℕ)
    (sp : ∀ t : Finset (OldLine n),t.card=k → Submodule.span ℝ (range fun i : t => (row i.val).toLinearMap)=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ t : Finset (OldLine n),t.card=k → ∀ v,κ*‖v‖^2≤∑ i∈t,(row i v)^2 := by
  classical
  let f (t : Finset (OldLine n)) (v : W) := ∑ i∈t,(row i v)^2
  have each (t : Finset (OldLine n)) (ht : t.card=k) : ∃ κ : ℝ,0<κ ∧ ∀ v∈Metric.sphere (0:W) 1,κ≤f t v := by
    by_cases live : (Metric.sphere (0:W) 1).Nonempty
    · have cont : Continuous (f t) := continuous_finset_sum _ fun i _ => (row i).continuous.pow 2
      obtain ⟨v,hv,lowest⟩ := (isCompact_sphere (0:W) 1).exists_isMinOn live cont.continuousOn
      have pos : 0<f t v := by
        have nonneg : 0≤f t v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        apply lt_of_le_of_ne nonneg
        intro eq
        have annih (i : t) : row i.val v=0 := by
          have term : (row i.val v)^2≤f t v := Finset.single_le_sum (fun j _ => sq_nonneg (row j v)) i.property
          rw [← eq] at term
          exact (sq_eq_zero_iff).mp (le_antisymm term (sq_nonneg _))
        have zero := detect_of_span (fun i => (row i).toLinearMap) t (sp t ht) v annih
        simpa [zero] using hv
      exact ⟨f t v,pos,fun y hy => lowest hy⟩
    · exact ⟨1,zero_lt_one,fun v hv => (live ⟨v,hv⟩).elim⟩
  have merge (L : Finset (Finset (OldLine n))) : ∃ κ : ℝ,0<κ ∧
      ∀ t∈L,t.card=k → ∀ v∈Metric.sphere (0:W) 1,κ≤f t v := by
    induction L using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert t L ht ih =>
      obtain ⟨κ,hκ,lower⟩ := ih
      by_cases eligible : t.card=k
      · obtain ⟨c,hc,this⟩ := each t eligible
        refine ⟨min c κ,lt_min hc hκ,?_⟩
        intro t' ht' hm v hv
        rcases Finset.mem_insert.mp ht' with rfl | old
        · exact (min_le_left _ _).trans (this v hv)
        · exact (min_le_right _ _).trans (lower _ old hm v hv)
      · exact ⟨κ,hκ,fun t' ht' hm => lower t' ((Finset.mem_insert.mp ht').resolve_left (fun eq => eligible (eq ▸ hm))) hm⟩
  obtain ⟨κ,hκ,all⟩ := merge Finset.univ
  refine ⟨κ,hκ,?_⟩
  intro t ht v
  by_cases zero : v=0
  · simp [zero]
  let V := ‖v‖⁻¹•v
  have unit : V∈Metric.sphere (0:W) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    unfold V
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr zero)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr zero)]
  have pos := all t (Finset.mem_univ _) ht V unit
  have rescaleRow (i) : row i v=‖v‖*row i V := by simp [V,map_smul,smul_eq_mul,← mul_assoc,norm_ne_zero_iff.mpr zero]
  calc
    κ*‖v‖^2≤f t V*‖v‖^2 := mul_le_mul_of_nonneg_right pos (sq_nonneg _)
    _ = ∑ i∈t,(row i v)^2 := by
      unfold f
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [rescaleRow]; ring

theorem nonpolar_riesz_not_in_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {l : E} {r : FourEnergy} {a : EnergyColumnSpace E} (hl : l≠0) (hr : r≠0) (np : a-physicalAxis l r a≠0) :
    heightRieszColumns l r∉Submodule.span ℝ {a} := by
  intro him
  let u := heightRieszColumns l r
  have nu : u≠0 := riesz_ne_zero l r hl hr
  obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp him
  have nt : t≠0 := fun zero => nu (by simpa only [zero,zero_smul] using eq.symm)
  have fix : lineMap u u=u := by rw [lineMap_apply,div_self (real_inner_self_pos.mpr nu).ne',one_smul]
  change t • a = u at eq
  have aeq : a=t⁻¹•u := by rw [← eq,smul_smul,inv_mul_cancel₀ nt,one_smul]
  apply np
  change a-lineMap u a=0
  rw [aeq,map_smul,fix,sub_self]

theorem isOpen_nonpolar_chart {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (l : X → E) (θ : X → AngularPolynomial.Torus (n/20)) (a : X → FourColumnFamily n E)
    (hl : Continuous l) (hr : ∀ x,l x≠0) (hθ : Continuous θ) (ha : Continuous a) :
    IsOpen {x | ∀ i,a x i-physicalAxis (l x) (integerEnergyValue A (θ x) i) (a x i)≠0} := by
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  let v x := heightRieszColumns (l x) (integerEnergyValue A (θ x) i)
  have hv : Continuous v := riesz_continuous.comp (hl.prodMk ((angular_column_continuous A i).comp hθ))
  have hp : Continuous (fun x => lineMap (v x)) := continuous_iff_continuousAt.mpr fun x =>
    (lineMap_continuousAt (v x) (riesz_ne_zero _ _ (hr x) (angular_column_nonzero A (θ x) i))).comp (f := v) hv.continuousAt
  have hh := (continuous_apply i).comp ha
  exact isOpen_ne_fun (hh.sub (hp.clm_apply hh)) continuous_const

end Floors

section Ambient

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (R : OldLine n → ℝ)

def originalLowRankSet : Set (HostCoeffs × P) := {a | (∀ i,‖a.1 i‖^2=(R i)^2) ∧
  ∃ i,Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.1 i)).range≤2}

private theorem smoothImagesIn_of_charts {A T : Type*} [Countable A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {S U : Set T} {fee : ℕ → Prop} (k : A → ℕ) (W : ∀ i,Set (Fin (k i) → ℝ)) (g : ∀ i,(Fin (k i) → ℝ) → T)
    (each : ∀ i,fee (k i) ∧ IsOpen (W i) ∧ ContDiffOn ℝ ∞ (g i) (W i) ∧ g i '' W i ⊆ U) (inc : S⊆⋃ i,g i '' W i) :
    smoothImagesIn S U fee := by
  let record (i : A) : Σ j : ℕ,Set (Fin j → ℝ) × ((Fin j → ℝ) → T) := ⟨k i,W i,g i⟩
  refine ⟨range record,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact each i
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (inc hx)
    exact mem_iUnion₂.mpr ⟨record i,mem_range_self i,hi⟩

/-- The low-rank parameters in either the small or enlarged product have
codimension at least 2(h−2). All the domain dimensions count the separate
energy equations, and the other coefficients and polynomial have their
original unrestricted coordinates. -/
theorem original_low_rank_parameter_cover (hn : 100≤n) (hR : ∀ i,0<R i) :
    let total := Module.finrank ℝ HostCoeffs+Module.finrank ℝ P
    smoothImagesIn (originalLowRankSet (P := P) (f := f) x R) {z : HostCoeffs × P | ∀ i,‖z.1 i‖^2=(R i)^2}
      (fun k => k+Fintype.card (OldLine n)+2*((n-1)-2)≤total) := by
  intro total
  let h := Module.finrank ℝ (Nrm x)
  let normalBasis : Module.Basis (Fin h) ℝ (Nrm x) := Module.finBasis ℝ (Nrm x)
  have hfloor : n-1 ≤ h := by
    let deriv := ((tangentSpaceCastModel 𝓘(ℝ,Amb) (f x)).toContinuousLinearMap.comp
      (mfderiv I₀ 𝓘(ℝ,Amb) f x)).toLinearMap
    have rankNull := deriv.finrank_range_add_finrank_ker
    have domainDim : Module.finrank ℝ (TangentSpace I₀ x) = n :=
      (tangentSpaceCastModel I₀ x).toLinearEquiv.finrank_eq.trans (by simp [CriticalEmbedding.E])
    rw [domainDim] at rankNull
    have split := deriv.range.finrank_add_finrank_orthogonal
    change Module.finrank ℝ deriv.range + h =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*n-1))) at split
    rw [finrank_euclideanSpace_fin] at split
    omega
  let row (_ : P) (_ : OldLine n) : Module.Dual ℝ (Fin 0 → ℝ) := 0
  let l (_ : P) : Nrm x := 0
  let r (_ : P) (_ : OldLine n) : FourEnergy := 0
  let add (_ : P) : Fin 0 → ℝ := 0
  let S (i : OldLine n) (j : Fin 2 ↪ Fin 4) : Set (HostCoeffs × P) :=
    {z | (∀ i,‖z.1 i‖^2=(R i)^2) ∧ ∃ T : FourKernelGraph,
      fourKernelPlaneRead normalBasis (completeFirstPivot j).choose T ((energyColumnEquiv (V := Nrm x)).symm (z.1 i))=0}
  have one (i : OldLine n) (j : Fin 2 ↪ Fin 4) :
      smoothImagesIn (S i j) {z : HostCoeffs × P | ∀ i,‖z.1 i‖^2=(R i)^2}
        (fun k => k+Fintype.card (OldLine n)+2*((n-1)-2)≤total) := by
    let G := fourGraphEquations R row l r add i normalBasis (completeFirstPivot j).choose
    let proj (t : FourGraphSource n (Nrm x) P) := (t.1,t.2.1)
    let k := total+4-(Fintype.card (OldLine n)+0+2*h)
    have hrow (j : OldLine n) (a : Fin 0) : ContDiffOn ℝ ∞ (fun x => row x j (Pi.single a 1)) univ := Fin.elim0 a
    obtain ⟨t,ht,W,g,hg,inc⟩ := countable_low_rank_energy_charts R hR row l r add univ isOpen_univ hrow
      contDiffOn_const (fun _ => contDiffOn_const) contDiffOn_const i normalBasis j univ isOpen_univ
    letI : Countable t := ht.to_subtype
    by_cases empty : (S i j).Nonempty
    · obtain ⟨a,en,T,ker⟩ := empty
      have first : dualEntries 0 (scalarIncidenceVariation (row a.2) (l a.2) (r a.2)
          (fun j => (energyColumnEquiv (V := Nrm x)).symm (a.1 j)))+add a.2=0 := Subsingleton.elim _ _
      have dim := (fourKernelPlane_local_chart_at R hR row l r add univ isOpen_univ hrow contDiffOn_const
        (fun _ => contDiffOn_const) contDiffOn_const i normalBasis (fun j => (energyColumnEquiv (V := Nrm x)).symm (a.1 j))
        a.2 (mem_univ _) (fun j => by simpa only [show fourEnergyColumns ((energyColumnEquiv (V := Nrm x)).symm (a.1 j))=a.1 j
          from (energyColumnEquiv (V := Nrm x)).apply_symm_apply _] using en j) first j T ker (Or.inl rfl)).1
      have fits : Fintype.card (OldLine n)+0+2*h ≤ total+4 := by
        dsimp only [total]
        omega
      have chartDim : k + (Fintype.card (OldLine n)+0+2*h) = total+4 :=
        Nat.sub_add_cancel fits
      have fee : k+Fintype.card (OldLine n)+2*((n-1)-2)≤total := by omega
      refine smoothImagesIn_of_charts (fun _ : t => k) W g ?_ ?_
      · intro z
        refine ⟨fee,(hg z).1,(hg z).2.1,?_⟩
        intro y hy j'
        obtain ⟨_,t,eq,he⟩ := (hg z).2.2 hy
        subst y
        have er := congrFun (congrArg Prod.fst eq) j'
        change inner ℝ (t.1 j') (t.1 j')-(R j')^2=0 at er
        rwa [real_inner_self_eq_norm_sq,sub_eq_zero] at er
      · intro y hy
        obtain ⟨energy,T,ht⟩ := hy
        let z' : FourGraphSource n (Nrm x) P := (y.1,y.2,T)
        apply inc
        refine ⟨z',⟨?_,mem_univ _,mem_univ _,Or.inl rfl⟩,rfl⟩
        apply Prod.ext
        · ext j'
          change inner ℝ (y.1 j') (y.1 j')-(R j')^2=0
          rw [real_inner_self_eq_norm_sq,energy j',sub_self]
        exact Prod.ext (Subsingleton.elim _ _) ht
    · exact ⟨∅,Set.countable_empty,by simp,fun y hy => (empty ⟨y,hy⟩).elim⟩
  have cover := smoothImagesIn.iUnion (fun i : OldLine n => smoothImagesIn.iUnion (one i))
  apply cover.mono _ subset_rfl (fun _ h => h)
  intro y hy
  obtain ⟨en,i,low⟩ := hy
  obtain ⟨j,T,ker⟩ := rank_two_has_fourKernelPlane normalBasis ((energyColumnEquiv (V := Nrm x)).symm (y.1 i)) low
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,en,T,ker⟩⟩

end Ambient

/-- Convert a kernel chart to Euclidean coordinates after restricting
its image to an open set. The dimension and the entire projected image
are retained. This argument does not unfold the graph equations. -/
private theorem projected_kernel_chart {X T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (K : Submodule ℝ X) (a : X) (Z O : Set X) (hO : IsOpen O)
    (pr : X → T) (proj : ContDiff ℝ ∞ pr) (count w h total : ℕ)
    (charts : Module.finrank ℝ K + count + w + 2*h = total+4 ∧
      ∃ (U : Set X) (W : Set K) (g : K → X), IsOpen U ∧ a∈U ∧
        IsOpen W ∧ (0:K)∈W ∧ ContDiffOn ℝ ∞ g W ∧ g '' W = U ∩ Z) :
    ∃ (U : Set X) (d : ℕ) (W : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → T),
      IsOpen U ∧ a∈U ∧ d + count + w + 2*h = total+4 ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ g W ∧ g '' W = pr '' ((U ∩ O) ∩ Z) := by
  obtain ⟨dim,U,W,g,hU,ha,hW,_,hg,im⟩ := charts
  let e : (Fin (Module.finrank ℝ K) → ℝ) ≃L[ℝ] K :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  let V := W ∩ g ⁻¹' O
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hW hO
  have smooth : ContDiffOn ℝ ∞ (pr ∘ g) V :=
    (proj.comp_contDiffOn hg).mono inter_subset_left
  refine ⟨U,Module.finrank ℝ K,e ⁻¹' V,fun y => pr (g (e y)),hU,ha,dim,
    hV.preimage e.continuous,smooth.comp e.contDiff.contDiffOn (mapsTo_preimage _ _),?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y,⟨hy,ho⟩,rfl⟩
    have hz : g (e y) ∈ U ∩ Z := by rw [← im]; exact mem_image_of_mem _ hy
    exact ⟨g (e y),⟨⟨hz.1,ho⟩,hz.2⟩,rfl⟩
  · rintro _ ⟨t,⟨⟨ht,ho⟩,hz⟩,rfl⟩
    have mem : t ∈ g '' W := by rw [im]; exact ⟨ht,hz⟩
    obtain ⟨y,hy,rfl⟩ := mem
    refine ⟨e.symm y,?_,?_⟩
    · change e (e.symm y) ∈ V
      rw [e.apply_symm_apply]
      exact ⟨hy,ho⟩
    · change pr (g (e (e.symm y))) = pr (g y)
      rw [e.apply_symm_apply]

section First

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 900000

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (R : OldLine n → ℝ) (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (pol : P →L[ℝ] (J → (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) →L[ℝ] (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)))

def nonpolarOriginal (v : Ang) (l : Nrm x) (a : HostCoeffs) : Prop :=
  ∀ i,a i-physicalAxis l (integerEnergyValue z.oldRows (AngleLift v) i) (a i)≠0

abbrev FirstLowSource (P : Type*) {n : ℕ} (j : Fin (n-1)) := P × ((Fin (n/20) → ℝ) × PencilWitnessCoordinates j)

def lowFirstDiagram (j : Fin (n-1)) (i : OldLine n) (k : Fin 2 ↪ Fin 4) :
    Set (FourGraphSource n (Nrm x) (FirstLowSource P j)) :=
  {a | let v := a.2.1.2.1
    let L := projectiveLeftChart basis j a.2.1.2.2
    (∀ i,‖a.1 i‖^2=(R i)^2) ∧ nonpolarOriginal z x v L a.1 ∧ root v L (pol a.2.1.1) a.1 ∧
      fourKernelPlaneRead basis (completeFirstPivot k).choose a.2.2 ((energyColumnEquiv (V := Nrm x)).symm (a.1 i))=0}

def lowFirstProject (j : Fin (n-1)) (a : FourGraphSource n (Nrm x) (FirstLowSource P j)) : (HostCoeffs × P) × Mark :=
  ((a.1,a.2.1.1),a.2.1.2.1,projectiveLeftChart basis j a.2.1.2.2)

def originalLowFirstImages : Set ((HostCoeffs × P) × Mark) :=
  ⋃ j : Fin (n-1),⋃ i : OldLine n,⋃ k : Fin 2 ↪ Fin 4,
    lowFirstProject x basis j '' lowFirstDiagram D raw z m ρ sf θ d ds δ C code ε x s c R basis pol j i k

/-- Inside the actual nonpolar incidence, graph constraints on any issued
coefficient carry their complete 2(h−2) codimension. In these charts
the low coefficient and all the other positive-energy coefficients vary;
the nominated first root and polynomial are retained. -/
theorem original_low_first_cover (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    let total := Module.finrank ℝ HostCoeffs+Module.finrank ℝ P
    let cod := n+1-n/20
    let J : Set ((HostCoeffs × P) × Mark) := {a | (∀ i,‖a.1.1 i‖^2=(R i)^2) ∧ a.2.2≠0 ∧
      nonpolarOriginal z x a.2.1 a.2.2 a.1.1 ∧ root a.2.1 a.2.2 (pol a.1.2) a.1.1}
    smoothImagesIn (originalLowFirstImages D raw z m ρ sf θ d ds δ C code ε x s c R basis pol)
      J (fun k => k+2*((n-1)-2)+cod+Fintype.card (OldLine n)≤total) := by
  intro total cod J
  apply smoothImagesIn.iUnion
  intro j
  apply smoothImagesIn.iUnion
  intro i
  apply smoothImagesIn.iUnion
  intro k
  let X := FirstLowSource P j
  let Src := FourGraphSource n (Nrm x) X
  let S := lowFirstDiagram D raw z m ρ sf θ d ds δ C code ε x s c R basis pol j i k
  let pr := lowFirstProject (P := P) x basis j
  let v (z : X) := z.2.1
  let L (z : X) := projectiveLeftChart basis j z.2.2
  let y (a : X) := yAt (v a)
  have hv : ContDiff ℝ ∞ v := contDiff_fst.comp contDiff_snd
  have hl : ContDiff ℝ ∞ L := (projectiveLeftChart_smooth basis j).comp (contDiff_snd.comp contDiff_snd)
  have hL a : L a≠0 := by
    intro zero
    have h := projectiveLeftChart_coeff basis j a.2.2
    change basis.equivFun (L a) j=1 at h
    simp [zero] at h
  have hy : ContDiff ℝ ∞ y := contDiff_const.prodMk (hv.prodMk contDiff_const)
  let mark (z : Src) := z.2.1
  have hmark : ContDiff ℝ ∞ mark := contDiff_fst.comp contDiff_snd
  have proj : ContDiff ℝ ∞ pr := (contDiff_fst.prodMk (contDiff_fst.comp hmark)).prodMk ((hv.comp hmark).prodMk (hl.comp hmark))
  let nonpol : Set Src := {a | nonpolarOriginal z x (v (mark a)) (L (mark a)) a.1}
  have hnp : IsOpen nonpol := isOpen_nonpolar_chart z.oldRows (L ∘ mark) (fun a => AngleLift (v (mark a))) Prod.fst
    (hl.comp hmark).continuous (fun a => hL (mark a)) (continuous_pi fun t =>
      Real.Angle.continuous_coe.comp ((continuous_apply t).comp (hv.comp hmark).continuous)) continuous_fst
  have chart (a : S) : ∃ U : Set Src,IsOpen U ∧ a.val∈U ∧ ∃ (d : ℕ) (W : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → (HostCoeffs × P) × Mark),
      d+2*((n-1)-2)+cod+Fintype.card (OldLine n)≤total ∧ IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧ g '' W ⊆ J ∧ pr '' (S∩U)⊆g '' W := by
    let a₀ := a.val
    let B (i : OldLine n) := (energyColumnEquiv (V := Nrm x)).symm (a₀.1 i)
    have coeff : (fun i => fourEnergyColumns (B i))=a₀.1 := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply (a₀.1 i)
    obtain ⟨energy,np,hit,low⟩ := a.property
    obtain ⟨O,op,here,_,fr,smooth,span,rd,_,sp,_,_,_⟩ := frames x x (mem_extChartAt_source (I := I₀) x) (v (mark a₀)) s
    let V := y ⁻¹' O
    have openV : IsOpen V := op.preimage hy.continuous
    let row (t : X) (i : OldLine n) := (Row fr i (y t)).toLinearMap
    let reading (t : X) := integerEnergyValue z.oldRows (AngleLift (v t))
    let add (t : X) := Offset fr (v t) (L t) (pol t.1)
    let G := fourGraphEquations R row L reading add i basis (completeFirstPivot k).choose
    have hr (i t) : ContDiffOn ℝ ∞ (fun y : X => row y i (Pi.single t 1)) V :=
      ((rd i).comp hy.contDiffOn (mapsTo_preimage _ _)).clm_apply contDiffOn_const
    have hv' (i) : ContDiffOn ℝ ∞ (fun a : X => reading a i) V := ((integerEnergyValue_lift_smooth z.oldRows i).comp hv).contDiffOn
    have hp := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P) (F := Pol) (n := ∞) pol
    have hoff : ContDiffOn ℝ ∞ add V := originalNominatedOffset_smooth x s c b V v L (fun t : X => pol t.1) fr hv.contDiffOn hl.contDiffOn
      (hp.comp (show ContDiff ℝ ∞ (fun t : X => t.1) from contDiff_fst)).contDiffOn (fun i => (smooth i).comp hy.contDiffOn (mapsTo_preimage _ _))
    have frameEq (t : Src) (ht : mark t ∈ V) :
        columnFirstRead (row (mark t)) (L (mark t)) (reading (mark t)) t.1 + add (mark t) = 0 ↔
          root (v (mark t)) (L (mark t)) (pol (mark t).1) t.1 := by
      exact root_frame_iff (n := n) (M := M) (f := f) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr
        (v (mark t)) (L (mark t)) (pol (mark t).1) t.1 (span _ ht).2
    have hod (t : Src) (ht : mark t∈V) :
        (fun j => (∑ i,row (mark t) i (Pi.single j 1) * inner ℝ (L (mark t)) (energyColumnOperator (t.1 i) (reading (mark t) i)))+
          add (mark t) j) =0 ↔ root (v (mark t)) (L (mark t)) (pol (mark t).1) t.1 := by
      refine Iff.trans ?_ (frameEq t ht)
      constructor <;> intro hz <;> funext j <;>
        simpa only [Pi.add_apply, columnFirstRead_eval, Pi.zero_apply] using congrFun hz j
    have first : dualEntries _ (scalarIncidenceVariation (row (mark a₀)) (L (mark a₀)) (reading (mark a₀)) B)+add (mark a₀)=0 := by
      rw [← columnFirstRead_on_columns (row (mark a₀)) (L (mark a₀)) (reading (mark a₀)) B, coeff]
      exact (frameEq a₀ here).mpr hit
    let cost := (31*n+9)/10
    have cap : cost≤Fintype.card (OldLine n)-1 := by
      simp only [cost,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
      omega
    obtain ⟨κ',hκ',floor⟩ := finite_spanning_floors (fun i => Row fr i (y (mark a₀))) cost
      (fun t ht => sp t ht.ge)
    have eligible (i' : OldLine n) : heightRieszColumns (L (mark a₀)) (reading (mark a₀) i')∉Submodule.span ℝ {fourEnergyColumns (B i')} := by
      rw [congrFun coeff i']
      exact nonpolar_riesz_not_in_span (hL (mark a₀)) (angular_column_nonzero z.oldRows _ i') (np i')
    have energyB (q : OldLine n) : ‖fourEnergyColumns (B q)‖^2 = (R q)^2 := by
      rw [show fourEnergyColumns (B q) = a₀.1 q from congrFun coeff q]
      exact energy q
    have orig : (((fun q => fourEnergyColumns (B q)), mark a₀, a₀.2.2) : Src) = a₀ :=
      Prod.ext coeff rfl
    have charts := fourKernelPlane_local_chart_at (V := Nrm x) (X := X) (n := n)
      (w := 2*n-1) (h := n-1) R hR row L reading add V openV hr hl.contDiffOn hv' hoff
      i basis B (mark a₀) here energyB first k a₀.2.2 low
      (Or.inr ⟨cost, κ', cap, hκ', floor, fun q _ => eligible q⟩)
    dsimp only at charts
    rw [orig] at charts
    let restrict := nonpol ∩ mark ⁻¹' V
    have hRestrict : IsOpen restrict := hnp.inter (openV.preimage hmark.continuous)
    obtain ⟨U,d₀,W,g,hU,inU,dim,hW,hg,im⟩ :=
      projected_kernel_chart (X := Src) (fderiv ℝ G a₀).ker a₀ (G ⁻¹' {0})
        restrict hRestrict pr proj (Fintype.card (OldLine n)) (2*n-1) (n-1)
        (Module.finrank ℝ HostCoeffs+Module.finrank ℝ X) charts
    refine ⟨U∩restrict,hU.inter hRestrict,⟨inU,np,here⟩,d₀,W,g,?_,hW,hg,?_,?_⟩
    · have dx : Module.finrank ℝ X=Module.finrank ℝ P+n/20+(n-1-1) := by
        simp only [X,FirstLowSource,Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank,Nat.add_assoc]
      dsimp only [cod,total]
      omega
    · rw [im]
      rintro _ ⟨t,⟨⟨_,hnp⟩,zeroG⟩,rfl⟩
      change G t = 0 at zeroG
      refine ⟨?_,hL (mark t),hnp.1,(hod t hnp.2).mp (congrArg (fun q : (OldLine n → ℝ) × FC × Matrix (Fin (n-1)) (Fin 2) ℝ => q.2.1) zeroG)⟩
      intro j
      have en := congrFun (congrArg Prod.fst zeroG) j
      change inner ℝ (t.1 j) (t.1 j)-(R j)^2=0 at en
      rwa [real_inner_self_eq_norm_sq,sub_eq_zero] at en
    · rw [im]
      rintro _ ⟨t,⟨good,ht⟩,rfl⟩
      obtain ⟨energy,_,rootHit,low⟩ := good
      have zero : G t=0 := by
        apply Prod.ext
        · ext p
          change inner ℝ (t.1 p) (t.1 p)-(R p)^2=0
          rw [real_inner_self_eq_norm_sq,energy p,sub_self]
        exact Prod.ext ((hod t ht.2.2).mpr rootHit) low
      exact ⟨t,⟨ht,zero⟩,rfl⟩
  choose U hU hu d W g fee hW hg hJ contains using chart
  have cover : S⊆⋃ a : S,U a := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hu ⟨p,hp⟩⟩
  let euclid : Src ≃L[ℝ] (Fin (Module.finrank ℝ Src) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  letI : SecondCountableTopology (FourGraphSource n (Nrm x) (FirstLowSource P j)) :=
    euclid.toHomeomorph.secondCountableTopology
  obtain ⟨t,ht,tcover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU cover
  letI : Countable t := ht.to_subtype
  apply smoothImagesIn_of_charts (fun a : t => d a.val) (fun a => W a.val) (fun a => g a.val)
    (fun a => ⟨fee _,hW _,hg _,hJ _⟩)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨a,ha,inU⟩ := mem_iUnion₂.mp (tcover hp)
  exact mem_iUnion.mpr ⟨⟨a,ha⟩,contains a ⟨p,⟨hp,inU⟩,rfl⟩⟩

/-- Every nonpolar nominated root over a low-rank parameter occurs in one
of the finite source diagrams with its original projector record. -/
theorem every_low_first_root_in_cover {a : HostCoeffs} {p : P} {v : Ang} {L : Nrm x}
    (en : ∀ i,‖a i‖^2=(R i)^2) (low : ∃ i,Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a i)).range≤2)
    (hl : L≠0) (np : nonpolarOriginal z x v L a) (hit : root v L (pol p) a) :
    ∃ l',((a,p),v,l')∈originalLowFirstImages D raw z m ρ sf θ d ds δ C code ε x s c R basis pol ∧
      record z.oldRows (AngleLift v) l'=record z.oldRows (AngleLift v) L := by
  obtain ⟨j,u,α,hα,pivot⟩ := exists_projectiveLeftChart basis hl
  obtain ⟨i,low⟩ := low
  obtain ⟨k,T,plane⟩ := rank_two_has_fourKernelPlane basis ((energyColumnEquiv (V := Nrm x)).symm (a i)) low
  let t : FourGraphSource n (Nrm x) (FirstLowSource P j) := (a,(p,v,u),T)
  have member : t∈lowFirstDiagram D raw z m ρ sf θ d ds δ C code ε x s c R basis pol j i k := by
    refine ⟨en,?_,?_,plane⟩
    · intro h
      change a h-physicalAxis (projectiveLeftChart basis j u) (integerEnergyValue z.oldRows (AngleLift v) h) (a h)≠0
      rw [pivot,physicalAxis_scale L _ α hα hl (angular_column_nonzero z.oldRows _ h)]
      exact np h
    · change root v (projectiveLeftChart basis j u) (pol p) a
      rw [pivot]
      exact (originalRoot_rescale (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c hα).mpr hit
  refine ⟨projectiveLeftChart basis j u,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,t,member,rfl⟩⟩⟩,?_⟩
  rw [pivot,record_scale_left x z.oldRows v α hα L hl]

theorem smoothImagesIn.union {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b t : Set T} {fee : ℕ → Prop}
    (ha : smoothImagesIn a t fee) (hb : smoothImagesIn b t fee) : smoothImagesIn (a∪b) t fee := by
  obtain ⟨A,cA,hA,lA⟩ := ha
  obtain ⟨B,cB,hB,lB⟩ := hb
  refine ⟨A∪B,cA.union cB,fun e he => he.elim (hA e) (hB e),?_⟩
  rintro x (hx | hx)
  · obtain ⟨e,he,mem⟩ := mem_iUnion₂.mp (lA hx)
    exact mem_iUnion₂.mpr ⟨e,Or.inl he,mem⟩
  · obtain ⟨e,he,mem⟩ := mem_iUnion₂.mp (lB hx)
    exact mem_iUnion₂.mpr ⟨e,Or.inr he,mem⟩

local notation "direction" => originalNominatedDirection (n := n) (M := M) (f := f) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "LoH" => originalLowRankSet (P := P) (f := f) x R
local notation "LoJ" => originalLowFirstImages D raw z m ρ sf θ d ds δ C code ε x s c R basis pol
local notation "EH" => exceptionalParameterImages D raw z m ρ sf θ d ds δ C code ε x s c basis pol R
local notation "EJ" => exceptionalFirstMarkImages D raw z m ρ sf θ d ds δ C code ε x s c basis pol R

def exceptionalOriginalSet : Set (HostCoeffs × P) := {p | (∀ i,‖p.1 i‖^2=(R i)^2) ∧
  (p∈LoH ∨ ∃ v l,l≠0 ∧ root v l (pol p.2) p.1 ∧
    ((∃ w m',m'≠0 ∧ root w m' (pol p.2) p.1 ∧ (AngleLift v≠AngleLift w ∨ Submodule.span ℝ {l}≠Submodule.span ℝ {m'})) ∨
     ∃ «ω» dl,direction v «ω» l dl (pol p.2) p.1 ∧ («ω»≠0 ∨ dl∉Submodule.span ℝ {l})))}

local notation "Bad" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R pol

/-- The complete exceptional set is covered in parameter codimension at
least n+6. Over the original nonpolar incidence, every marked lift over
that set is represented in the smooth chart images of codimension at least
n+6−c. In particular low coefficients have been included on both sides. -/
theorem original_exceptional_parameter_and_mark_covers (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    let total := Module.finrank ℝ HostCoeffs+Module.finrank ℝ P
    let cod := n+1-n/20
    let energy : Set (HostCoeffs × P) := {a | ∀ i,‖a.1 i‖^2=(R i)^2}
    let J : Set ((HostCoeffs × P) × Mark) := {a | a.1∈energy ∧ a.2.2≠0 ∧
      nonpolarOriginal z x a.2.1 a.2.2 a.1.1 ∧ root a.2.1 a.2.2 (pol a.1.2) a.1.1}
    smoothImagesIn Bad energy (fun k => k+Fintype.card (OldLine n)+(n+6)≤total) ∧
    smoothImagesIn (LoJ∪EJ) J (fun k => k+(n+6-cod)+Fintype.card (OldLine n)+cod≤total) ∧
    ∀ p∈Bad,∀ v l,l≠0 → nonpolarOriginal z x v l p.1 → root v l (pol p.2) p.1 →
      ∃ v' l',(p,v',l')∈LoJ∪EJ ∧ record z.oldRows (AngleLift v') l'=record z.oldRows (AngleLift v) l := by
  intro total cod energy J
  have loH := original_low_rank_parameter_cover (P := P) (f := f) x R hn hR
  have loJ := original_low_first_cover D raw z m ρ sf θ d ds δ C code ε x s c b metric R basis pol hn hR κ frames hf hsol
  have upper := original_exceptional_chart_covers D raw z m ρ sf θ d ds δ C code ε x s c b metric basis pol R hn hR κ frames hf hsol
  have lift (p : HostCoeffs × P) (hp : p∈Bad) (nlow : p∉LoH) :
      p∈EH ∧ ∀ v l,l≠0 → root v l (pol p.2) p.1 →
        ∃ v' l',(p,v',l')∈EJ ∧ record z.oldRows (AngleLift v') l'=record z.oldRows (AngleLift v) l := by
    have rank : allFourRankThree p.1 := by
      intro i
      by_contra! low
      exact nlow ⟨hp.1,i,by omega⟩
    exact every_original_root_over_exceptional_in_cover D raw z m ρ sf θ d ds δ C code ε x s c basis pol R hp.1 rank (hp.2.resolve_left nlow)
  have h1 := loH.mono subset_rfl subset_rfl (q := fun k => k+Fintype.card (OldLine n)+(n+6)≤total) (by intro k h; omega)
  have h2 : smoothImagesIn EH energy (fun k => k+Fintype.card (OldLine n)+(n+6)≤total) :=
    upper.1.mono subset_rfl (fun _ h => h.2) (fun _ h => h)
  refine ⟨(h1.union h2).mono (fun p hp => by by_cases h : p∈LoH; exact Or.inl h; exact Or.inr (lift p hp h).1) subset_rfl (fun _ h => h),?_,?_⟩
  · apply smoothImagesIn.union
    · exact loJ.mono subset_rfl subset_rfl (by intro k hk; dsimp only [cod] at hk ⊢; omega)
    · apply upper.2.mono subset_rfl _ (fun _ h => h)
      rintro ⟨⟨a,p⟩,v,l⟩ ⟨⟨rank,en⟩,hl,hit⟩
      refine ⟨en,hl,?_,hit⟩
      intro i
      let B := (energyColumnEquiv (V := Nrm x)).symm (a i)
      have hB : fourEnergyColumns B=a i := (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
      have h := nonpolar_of_rank l hl (integerEnergyValue z.oldRows (AngleLift v) i) B (rank i)
      rwa [hB] at h
  · intro p hp v l hl np rootHit
    by_cases h : p∈LoH
    · obtain ⟨l',mem,eq⟩ := every_low_first_root_in_cover D raw z m ρ sf θ d ds δ C code ε x s c R basis pol h.1 h.2 hl np rootHit
      exact ⟨v,l',Or.inl mem,eq⟩
    · obtain ⟨w,l',mem,eq⟩ := (lift p hp h).2 v l hl rootHit
      exact ⟨w,l',Or.inr mem,eq⟩

end First

#print axioms original_exceptional_parameter_and_mark_covers
#print axioms every_low_first_root_in_cover
#print axioms original_low_first_cover
#print axioms finite_spanning_floors
#print axioms original_low_rank_parameter_cover
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
