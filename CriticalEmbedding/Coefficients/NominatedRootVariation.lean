import CriticalEmbedding.Coefficients.MovedTwoMarkRank
import CriticalEmbedding.Coefficients.MixedRootTranslation

/-! Tangent directions with a nominated first root retained in the incidence.
The matrix of each sphere coefficient is allowed an independent center. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function MeasureTheory Matrix Manifold Stress GlobalEmbedding.Paper Incidence Incidence.OldRows Incidence.OldClassification
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

section Rank

variable {P V W : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Subtracting the rank of the first scalar system is exact, because the
second equation restricted to the first kernel has precisely the joint kernel. -/
theorem retained_first_rank (F : P →ₗ[ℝ] V) (G : P →ₗ[ℝ] W) :
    Module.finrank ℝ (G.domRestrict F.ker).range + Module.finrank ℝ F.range =
      Module.finrank ℝ (F.prod G).range := by
  let H := G.domRestrict F.ker
  let eq : H.ker ≃ₗ[ℝ] (F.prod G).ker := {
    toFun u := ⟨u.val.val,Prod.ext u.val.property u.property⟩
    invFun u := ⟨⟨u.val,congrArg Prod.fst u.property⟩,congrArg Prod.snd u.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have one := F.finrank_range_add_finrank_ker
  have two := H.finrank_range_add_finrank_ker
  have three := (F.prod G).finrank_range_add_finrank_ker
  have ker := eq.finrank_eq
  change Module.finrank ℝ H.range + Module.finrank ℝ F.range = _
  omega

theorem retained_first_onto (F : P →ₗ[ℝ] V) (G : P →ₗ[ℝ] W) (onto : Surjective (F.prod G)) :
    Surjective (G.domRestrict F.ker) := by
  intro w
  obtain ⟨u,hu⟩ := onto (0,w)
  exact ⟨⟨u,congrArg Prod.fst hu⟩,congrArg Prod.snd hu⟩

end Rank

section Spheres

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (B : OldLine n → FourEnergy →ₗ[ℝ] V) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)

def energySphereReading (row : OldLine n → Module.Dual ℝ W) (l : V) (r : OldLine n → FourEnergy) :
    sphereCoefficientTangents B →ₗ[ℝ] Module.Dual ℝ W :=
  (scalarIncidenceVariation row l r).domRestrict (sphereCoefficientTangents B)

def energySphereMixed (row dr : OldLine n → Module.Dual ℝ W) (l dl : V) (θ : Fin (n/20) → Real.Angle)
    (ω : Fin (n/20) → ℝ) : sphereCoefficientTangents B →ₗ[ℝ] Module.Dual ℝ W :=
  energySphereReading B dr l (integerEnergyValue A θ) + energySphereReading B row dl (integerEnergyValue A θ) +
    energySphereReading B row l (integerEnergyVelocity A θ ω)

theorem energySphereReading_onto (row : OldLine n → Module.Dual ℝ W) (l : V) (hl : l≠0) (r : OldLine n → FourEnergy)
    (hr : ∀ i,r i≠0) (detect : ∀ w : W,(∀ i,row i w=0) → w=0) (rank : ∀ i,3≤Module.finrank ℝ (B i).range) :
    Surjective (energySphereReading B row l r) := by
  intro h
  obtain ⟨d,hd⟩ := exists_tensor_sum_of_detects row detect h
  choose K ht he using fun i => exists_rank_three_scalar_reading (B i) l hl (r i) (hr i) (rank i) (d i)
  refine ⟨⟨K,fun i _ => ht i⟩,?_⟩
  ext w
  change (∑ i,row i w * inner ℝ l (K i (r i)))=h w
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun u : ℝ => row i w*u) (he i)).trans (hd w)

/-- After retaining the entire first system, distinct left lines still pay
the full second system, while a shared line pays the distinguishing rank at
the actual second angle and in its own held frame. -/
theorem energySphere_retained_two (tests : ElectedOldRowTests n A) (θ φ : Fin (n/20) → Real.Angle)
    (row row' : OldLine n → Module.Dual ℝ W) (detect : ∀ w : W,(∀ i,row i w=0) → w=0)
    (detect' : ∀ w : W,(∀ i,row' i w=0) → w=0) (rank : ∀ i,3≤Module.finrank ℝ (B i).range) :
    let F (l : V) := energySphereReading B row l (integerEnergyValue A θ)
    let G (l : V) := energySphereReading B row' l (integerEnergyValue A φ)
    (∀ l m : V,l≠0 → m∉Submodule.span ℝ {l} → Surjective ((G m).domRestrict (F l).ker)) ∧
    (θ≠φ → ∃ s : Finset (OldLine n),s.card=7*n/5 ∧ ∀ l : V,l≠0 →
      markedRowSpan row' s ≤ ((G l).domRestrict (F l).ker).range) := by
  intro F G
  let r := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
  have hr (i : OldLine n) (j : Fin 2) : r i j≠0 := by
    fin_cases j <;> exact (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _
  constructor
  · intro l m hl hm
    exact retained_first_onto (F l) (G m) (distinct_left_incidence_surjective row row' detect detect' B l m hl hm r hr rank)
  · intro ne
    obtain ⟨s,hs,hgood⟩ := distinguishing_four_columns A tests (fun _ => accelerationEnergyCoordinates) θ φ ne
    refine ⟨s,hs,?_⟩
    intro l hl
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let e (j : OldLine n) : ℝ := if j=i then 1 else 0
    have off (j) (hj : j∉s) : e j=0 := by
      have ne : j≠i := fun he => hj (he.symm ▸ hi)
      simp [e,ne]
    obtain ⟨K,hk,h₀,h₁⟩ := exists_shared_left_vertical_incidence row row' B l hl r s
      (fun j hj => (hgood j hj).2) (fun j _ => rank j) e off
    refine ⟨⟨⟨K,hk⟩,h₀⟩,?_⟩
    change scalarIncidenceVariation row' l (fun j => r j 1) K=row' i
    rw [h₁]
    simp [e,ite_smul]

/-- The second, differentiated system in the kernel of the first has full
range at arbitrary independent rank-three sphere centers. Every first vector
is fixed, so that moving frame and moving left-vector terms vanish. -/
theorem energySphere_retained_mixed (row dr : OldLine n → Module.Dual ℝ W) (l dl : V) (hl : l≠0)
    (θ : Fin (n/20) → Real.Angle) (ω : Fin (n/20) → ℝ)
    (span : Submodule.span ℝ (range fun i : varyingTorusRows A ω => row i.val)=⊤)
    (rank : ∀ i,3≤Module.finrank ℝ (B i).range) :
    let F := energySphereReading B row l (integerEnergyValue A θ)
    let G := energySphereMixed B A row dr l dl θ ω
    Surjective (G.domRestrict F.ker) := by
  intro F G target
  let s := varyingTorusRows A ω
  obtain ⟨e,he⟩ := exists_tensor_sum_of_detects (fun i : s => row i.val) (detect_of_span row s span) target
  let d (i : OldLine n) := if h : i∈s then e ⟨i,h⟩ else 0
  let y (i : OldLine n) := (d i/‖l‖^2) • l
  have hy (i) : inner ℝ l (y i) = d i := by
    rw [y,real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hl))]
  obtain ⟨J,hJ,zero,velocity⟩ := varying_four_harmonic_variations A (fun _ => accelerationEnergyCoordinates) θ ω B rank y
  have first (i) : J i (integerEnergyValue A θ i)=0 := zero i
  have second (i) : inner ℝ l (J i (integerEnergyVelocity A θ ω i))=d i := by
    by_cases hi : i∈s
    · have h := (J i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A θ ω i)
      rw [h.unique (velocity i hi),hy]
    · have hzero : markedIntegerRate (A i) ω=0 := by
        by_contra hz
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hz⟩)
      simp [integerEnergyVelocity,hzero,d,hi]
  have hold : F ⟨J,hJ⟩=0 := by
    ext w
    change (∑ i,row i w * inner ℝ l (J i (integerEnergyValue A θ i)))=0
    simp only [first,inner_zero_right,mul_zero,Finset.sum_const_zero]
  refine ⟨⟨⟨J,hJ⟩,hold⟩,?_⟩
  ext w
  change scalarIncidenceVariation dr l (integerEnergyValue A θ) J w +
    scalarIncidenceVariation row dl (integerEnergyValue A θ) J w +
    scalarIncidenceVariation row l (integerEnergyVelocity A θ ω) J w = _
  simp only [scalarIncidenceVariation_apply,first,inner_zero_right,mul_zero,Finset.sum_const_zero,zero_add,second]
  exact (weighted_extension s e (fun i => row i w)).trans (he w)

/-- On the nonpolar incidence, keeping the first equations fixed still
permits every tangent change at a nominated coefficient. Applying a rank
stratum at that coefficient accordingly costs the same inside the incidence. -/
theorem retained_nonpolar_coefficient_onto (row : OldLine n → Module.Dual ℝ W) (l : V) (r : OldLine n → FourEnergy)
    (j : OldLine n) (k : ℕ) (hk : k≤Fintype.card (OldLine n)-1) (κ : ℝ) (hκ : 0<κ)
    (floor : ∀ s : Finset (OldLine n),s.card=k → ∀ w,κ*‖w‖^2≤∑ i∈s,(row i w)^2)
    (nonpolar : ∀ i,i≠j → heightRieszColumns l (r i)∉Submodule.span ℝ {fourEnergyColumns (B i)}) :
    let F := energySphereReading B row l r
    ∀ H : FourEnergy →ₗ[ℝ] V,coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (B j) H=0 →
      ∃ u : F.ker,u.val.val j=H := by
  intro F H hH
  obtain ⟨K,atJ,htan,zero⟩ := exists_nonpolar_readings_with_fixed_coefficient row j k hk κ hκ floor B l r nonpolar H hH 0
  exact ⟨⟨⟨K,fun i _ => htan i⟩,LinearMap.ext (fun w => zero w)⟩,atJ⟩

/-- These tangent vectors are velocities of paths through the very matrices
at the marked point, preserving the independently prescribed radii exactly. -/
theorem retained_energySphere_paths (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (energy : ∀ i,(∑ j : Fin 4,‖B i (EuclideanSpace.single j 1)‖^2)=(R i)^2)
    (H : sphereCoefficientTangents B) :
    ∃ path : ℝ → OldLine n → FourEnergy →ₗ[ℝ] V,path 0=B ∧
      (∀ t i,(∑ j : Fin 4,‖path t i (EuclideanSpace.single j 1)‖^2)=(R i)^2) ∧
      (∀ i r,ContDiff ℝ ∞ (fun t => path t i r)) ∧ ∀ i r,HasDerivAt (fun t => path t i r) (H.val i r) 0 := by
  refine ⟨fun t i => coefficientSpherePath (R i) (B i) (H.val i) t,funext (fun i => coefficientSpherePath_zero (hR i) _ _),
    fun t i => coefficientSpherePath_energy (hR i) _ _ (energy i) (H.property i (Finset.mem_univ _)) t,
    fun i r => coefficientSpherePath_contDiff_apply (hR i) _ _ r ∞,fun i r => coefficientSpherePath_hasDerivAt (hR i) _ _ r⟩

end Spheres

section ActualFrames

open Bundle Filter Continuation Incidence.FundedBaseline Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory
  Incidence.PhysicalRegister Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters
  DenseRewrittenFunding Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "Nrm" => normalSpace (I := Iₘ) f

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable (D : NativeInventory Iₘ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

/-- These bounds are on the tangent to the first incidence itself. The
same two material frames are used for all independent sphere centers, and
all costs retain the first projective mark. -/
theorem NativeOptionalFramesOn.retained_root_variations (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (x : M) (pulse : Icc lo hi) (v w : Fin (n/20) → ℝ) :
    let y (v : Fin (n/20) → ℝ) : Host := (extChartAt Iₘ x x,v,pulse.val)
    let H := nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε
    let frameAt (v : Fin (n/20) → ℝ) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) :=
      ∃ U : Set Host,IsOpen U ∧ y v∈U ∧ (∀ j,ContDiffOn ℝ ∞ (fr j) U) ∧
        (∀ s∈U,LinearIndependent ℝ (fun j => fr j s) ∧ Submodule.span ℝ (range fun j => fr j s)=(H s).ker) ∧
        ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b x fr i) U
    ∃ f₀ f₁,frameAt v f₀ ∧ frameAt w f₁ ∧
      let row (fr : Fin (2*n-1) → Host → StressCoordinateModel n) v i := (frameOptionalRow D raw z sf ds b x fr i (y v)).toLinearMap
      let R₀ := row f₀ v
      let R₁ := row f₁ w
      let θ₀ := fun j => (v j : Real.Angle)
      let θ₁ := fun j => (w j : Real.Angle)
      ∀ B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x,(∀ i,3≤Module.finrank ℝ (B i).range) →
        let F (l : Nrm x) := energySphereReading B R₀ l (integerEnergyValue z.oldRows θ₀)
        let G (l : Nrm x) := energySphereReading B R₁ l (integerEnergyValue z.oldRows θ₁)
        (∀ l l' : Nrm x,l≠0 → l'∉Submodule.span ℝ {l} → Surjective ((G l').domRestrict (F l).ker)) ∧
        (θ₀≠θ₁ → ∀ l : Nrm x,l≠0 → 2*(n/20)+8 < Module.finrank ℝ ((G l).domRestrict (F l).ker).range) ∧
        ∀ ω : Fin (n/20) → ℝ,ω≠0 → ∀ l dl : Nrm x,l≠0 →
          let dr (i : OldLine n) := (fderiv ℝ (frameOptionalRow D raw z sf ds b x f₀ i) (y v) (0,ω,0)).toLinearMap
          Surjective ((energySphereMixed B z.oldRows R₀ dr l dl θ₀ ω).domRestrict (F l).ker) := by
  intro y H frameAt
  let hx := mem_extChartAt_source (I := Iₘ) x
  obtain ⟨U₀,o₀,h₀,_,f₀,s₀,k₀,r₀,_,sp₀,ang₀,_,_⟩ := frames x x hx v pulse
  obtain ⟨U₁,o₁,h₁,_,f₁,s₁,k₁,r₁,_,sp₁,_,_,small⟩ := frames x x hx w pulse
  refine ⟨f₀,f₁,⟨U₀,o₀,h₀,s₀,k₀,r₀⟩,⟨U₁,o₁,h₁,s₁,k₁,r₁⟩,?_⟩
  intro row R₀ R₁ θ₀ θ₁ B rank F G
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have two := energySphere_retained_two B z.oldRows z.primeTests θ₀ θ₁ R₀ R₁
    (fun u h => detect_of_span _ _ (sp₀ _ count) u (fun i => h i.val))
    (fun u h => detect_of_span _ _ (sp₁ _ count) u (fun i => h i.val)) rank
  refine ⟨two.1,?_,?_⟩
  · intro ne l hl
    obtain ⟨S,hc,hpay⟩ := two.2 ne
    exact (small S hc).trans_le (Submodule.finrank_mono (hpay l hl))
  · intro ω hω l dl hl dr
    exact energySphere_retained_mixed B z.oldRows R₀ dr l dl hl θ₀ ω (ang₀ _ hω) rank

/-- The unpaid marking variables after the first incidence have been
retained are m, p and m-1 in the three branches. Even allowing the
unprojectivized extra radial real coordinate, each branch still
exceeds the degrees required by the relative Thom comparison. -/
theorem retained_root_dimension_budget {n : ℕ} (hn : 100≤n) :
    let p := n/20
    let h := n-1
    let w := 2*n-1
    let m := p+h-1
    let c := w-m
    let cover := n+3-c
    cover+m+1 < w ∧ cover+p < 2*p+9 ∧ cover+m < w ∧ cover < 2*(h-2) := by
  dsimp
  omega

end ActualFrames

#print axioms NativeOptionalFramesOn.retained_root_variations
#print axioms retained_nonpolar_coefficient_onto
#print axioms retained_first_rank
#print axioms energySphere_retained_two
#print axioms energySphere_retained_mixed
end CriticalEmbedding.Coefficients.FlagStarRows
