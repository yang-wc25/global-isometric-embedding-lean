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
  let H : F.ker →ₗ[ℝ] W := G.domRestrict F.ker
  let eq : H.ker ≃ₗ[ℝ] (F.prod G).ker := {
    toFun u := ⟨u.val.val,show (F u.val.val,G u.val.val)=(0,0) from Prod.ext u.val.property u.property⟩
    invFun u := by
      have h : (F u.val,G u.val)=(0,0) := u.property
      exact ⟨⟨u.val,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩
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
  have pair : (F u,G u)=(0,w) := hu
  exact ⟨⟨u,congrArg Prod.fst pair⟩,congrArg Prod.snd pair⟩

end Rank

section Spheres

open Incidence.FundedGraph (OldLine)
open Continuation (ElectedOldRowTests)

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (B : OldLine n → FourEnergy →ₗ[ℝ] V) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)

def energySphereReading (row : OldLine n → Module.Dual ℝ W) (l : V) (r : OldLine n → FourEnergy) :
    sphereCoefficientTangents B →ₗ[ℝ] Module.Dual ℝ W :=
  (scalarIncidenceVariation row l r).domRestrict (sphereCoefficientTangents B)

def energySphereMixed (row dr : OldLine n → Module.Dual ℝ W) (l dl : V) (θ : Fin (n/20) → Real.Angle)
    («ω» : Fin (n/20) → ℝ) : sphereCoefficientTangents B →ₗ[ℝ] Module.Dual ℝ W :=
  energySphereReading B dr l (integerEnergyValue A θ) + energySphereReading B row dl (integerEnergyValue A θ) +
    energySphereReading B row l (integerEnergyVelocity A θ «ω»)

theorem energySphereReading_onto (row : OldLine n → Module.Dual ℝ W) (l : V) (hl : l≠0) (r : OldLine n → FourEnergy)
    (hr : ∀ i,r i≠0) (detect : ∀ w : W,(∀ i,row i w=0) → w=0) (rank : ∀ i,3≤Module.finrank ℝ (B i).range) :
    Surjective (energySphereReading B row l r) := by
  intro h
  obtain ⟨d,hd⟩ := exists_tensor_sum_of_detects row detect h
  choose K ht he using fun i => exists_rank_three_scalar_reading (B i) l hl (r i) (hr i) (rank i) (d i)
  have tangent : K∈sphereCoefficientTangents B := fun i _ => ht i
  refine ⟨⟨K,tangent⟩,?_⟩
  apply LinearMap.ext
  intro w
  change scalarIncidenceVariation row l r K w = h w
  rw [scalarIncidenceVariation_apply]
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
  let r : OldLine n → Fin 2 → FourEnergy := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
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
    have off (j : OldLine n) (hj : j∉s) : e j=0 := by
      have ne : j≠i := by rintro rfl; exact hj hi
      simp [e,ne]
    obtain ⟨K,hk,h₀,h₁⟩ := exists_shared_left_vertical_incidence row row' B l hl r s
      (fun j hj => (hgood j hj).2) (fun j _ => rank j) e off
    let tangent : sphereCoefficientTangents B := ⟨K,hk⟩
    have held : F l tangent=0 := h₀
    refine ⟨⟨tangent,held⟩,?_⟩
    change scalarIncidenceVariation row' l (fun j => r j 1) K=row' i
    rw [h₁]
    simp [e,ite_smul]

/-- The second, differentiated system in the kernel of the first has full
range at arbitrary independent rank-three sphere centers. Every first vector
is fixed, so that moving frame and moving left-vector terms vanish. -/
theorem energySphere_retained_mixed (row dr : OldLine n → Module.Dual ℝ W) (l dl : V) (hl : l≠0)
    (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ)
    (span : Submodule.span ℝ (range fun i : varyingTorusRows A «ω» => row i.val)=⊤)
    (rank : ∀ i,3≤Module.finrank ℝ (B i).range) :
    let F := energySphereReading B row l (integerEnergyValue A θ)
    let G := energySphereMixed B A row dr l dl θ «ω»
    Surjective (G.domRestrict F.ker) := by
  intro F G target
  let s : Finset (OldLine n) := varyingTorusRows A «ω»
  obtain ⟨e,he⟩ := exists_tensor_sum_of_detects (fun i : s => row i.val) (detect_of_span row s span) target
  let d (i : OldLine n) : ℝ := if h : i∈s then e ⟨i,h⟩ else 0
  let y (i : OldLine n) : V := (d i/‖l‖^2) • l
  have hy (i) : inner ℝ l (y i) = d i := by
    calc
      _ = (d i / ‖l‖^2) * inner ℝ l l := real_inner_smul_right l l _
      _ = (d i / ‖l‖^2) * ‖l‖^2 := congrArg (fun q : ℝ => (d i / ‖l‖^2) * q) (real_inner_self_eq_norm_sq l)
      _ = d i := div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hl))
  obtain ⟨J,hJ,zero,velocity⟩ := varying_four_harmonic_variations A (fun _ => accelerationEnergyCoordinates) θ «ω» B rank y
  have first (i) : J i (integerEnergyValue A θ i)=0 := zero i
  have second (i) : inner ℝ l (J i (integerEnergyVelocity A θ «ω» i))=d i := by
    by_cases hi : i∈s
    · have h := (J i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A θ «ω» i)
      have hvel : J i (integerEnergyVelocity A θ «ω» i)=y i := h.unique (velocity i hi)
      exact (congrArg (fun v : V => inner ℝ l v) hvel).trans (hy i)
    · have hzero : markedIntegerRate (A i) «ω»=0 := by
        by_contra hz
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hz⟩)
      simp [integerEnergyVelocity,hzero,d,hi]
  let tangent : sphereCoefficientTangents B := ⟨J,hJ⟩
  have hold : F tangent=0 := by
    apply LinearMap.ext
    intro w
    change scalarIncidenceVariation row l (integerEnergyValue A θ) J w = 0
    rw [scalarIncidenceVariation_apply]
    simp only [first,inner_zero_right,mul_zero,Finset.sum_const_zero]
  refine ⟨⟨tangent,hold⟩,?_⟩
  apply LinearMap.ext
  intro w
  change scalarIncidenceVariation dr l (integerEnergyValue A θ) J w +
    scalarIncidenceVariation row dl (integerEnergyValue A θ) J w +
    scalarIncidenceVariation row l (integerEnergyVelocity A θ «ω») J w = _
  simp only [scalarIncidenceVariation_apply,first,inner_zero_right,mul_zero,Finset.sum_const_zero,zero_add,second]
  refine Eq.trans ?_ ((weighted_extension s e (fun i => row i w)).trans (he w))
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈s <;> simp [d,hi]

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
  obtain ⟨K,atJ,htan,zero⟩ := exists_nonpolar_readings_with_fixed_coefficient row j k hk κ hκ floor B l r nonpolar H hH
    (0 : Module.Dual ℝ W)
  let tangent : sphereCoefficientTangents B := ⟨K,fun i _ => htan i⟩
  have held : F tangent=0 := by
    apply LinearMap.ext
    intro w
    change scalarIncidenceVariation row l r K w = 0
    rw [scalarIncidenceVariation_apply]
    exact zero w
  exact ⟨⟨tangent,held⟩,atJ⟩

/-- These tangent vectors are velocities of paths through the very matrices
at the marked point, preserving the independently prescribed radii exactly. -/
theorem retained_energySphere_paths (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (energy : ∀ i,(∑ j : Fin 4,‖B i (EuclideanSpace.single j 1)‖^2)=(R i)^2)
    (H : sphereCoefficientTangents B) :
    ∃ path : ℝ → OldLine n → FourEnergy →ₗ[ℝ] V,path 0=B ∧
      (∀ t i,(∑ j : Fin 4,‖path t i (EuclideanSpace.single j 1)‖^2)=(R i)^2) ∧
      (∀ i r,ContDiff ℝ ∞ (fun t => path t i r)) ∧ ∀ i r,HasDerivAt (fun t => path t i r) (H.val i r) 0 := by
  let path (t : ℝ) (i : OldLine n) : FourEnergy →ₗ[ℝ] V := coefficientSpherePath (R i) (B i) (H.val i) t
  refine ⟨path,funext (fun i => coefficientSpherePath_zero (hR i) (B i) (H.val i)),?_,?_,?_⟩
  · intro t i
    exact coefficientSpherePath_energy (hR i) (B i) (H.val i) (energy i) (H.property i (Set.mem_univ i)) t
  · intro i r
    exact coefficientSpherePath_contDiff_apply (hR i) (B i) (H.val i) r ∞
  · intro i r
    exact coefficientSpherePath_hasDerivAt (hR i) (B i) (H.val i) r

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

private local instance nominatedRootVariationCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

private abbrev retainedReadingBounds {n : ℕ} (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (R₀ R₁ : OldLine n → Module.Dual ℝ (Fin (2*n-1) → ℝ))
    (θ₀ θ₁ : Fin (n/20) → Real.Angle)
    (directionRow : (Fin (n/20) → ℝ) → OldLine n → Module.Dual ℝ (Fin (2*n-1) → ℝ)) : Prop :=
  ∀ B : OldLine n → FourEnergy →ₗ[ℝ] V, (∀ i, 3 ≤ Module.finrank ℝ (B i).range) →
    let F (l : V) : sphereCoefficientTangents B →ₗ[ℝ] Module.Dual ℝ (Fin (2*n-1) → ℝ) :=
      energySphereReading B R₀ l (integerEnergyValue A θ₀)
    let G (l : V) : sphereCoefficientTangents B →ₗ[ℝ] Module.Dual ℝ (Fin (2*n-1) → ℝ) :=
      energySphereReading B R₁ l (integerEnergyValue A θ₁)
    (∀ l l' : V, l ≠ 0 → l' ∉ Submodule.span ℝ {l} → Surjective ((G l').domRestrict (F l).ker)) ∧
    (θ₀ ≠ θ₁ → ∀ l : V, l ≠ 0 → 2*(n/20)+8 < Module.finrank ℝ ((G l).domRestrict (F l).ker).range) ∧
    ∀ «ω» : Fin (n/20) → ℝ, «ω» ≠ 0 → ∀ l dl : V, l ≠ 0 →
      let dr (i : OldLine n) := directionRow «ω» i
      Surjective ((energySphereMixed B A R₀ dr l dl θ₀ «ω»).domRestrict (F l).ker)

private theorem retained_root_variations_core {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (tests : ElectedOldRowTests n A)
    (R₀ R₁ : OldLine n → Module.Dual ℝ (Fin (2*n-1) → ℝ))
    (θ₀ θ₁ : Fin (n/20) → Real.Angle)
    (sp₀ : ∀ S : Finset (OldLine n), (31*n+9)/10 ≤ S.card →
      Submodule.span ℝ (range fun i : S => R₀ i.val) = ⊤)
    (sp₁ : ∀ S : Finset (OldLine n), (31*n+9)/10 ≤ S.card →
      Submodule.span ℝ (range fun i : S => R₁ i.val) = ⊤)
    (ang₀ : ∀ «ω» : Fin (n/20) → ℝ, «ω» ≠ 0 →
      Submodule.span ℝ (range fun i : varyingTorusRows A «ω» => R₀ i.val) = ⊤)
    (small : ∀ S : Finset (OldLine n), S.card = 7*n/5 →
      2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan R₁ S))
    (directionRow : (Fin (n/20) → ℝ) → OldLine n → Module.Dual ℝ (Fin (2*n-1) → ℝ)) :
    retainedReadingBounds V A R₀ R₁ θ₀ θ₁ directionRow := by
  intro B rank F G
  have count : (31*n+9)/10 ≤ (Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ, OldLine, Fintype.card_sum, Fintype.card_fin]
    omega
  have detect₀ (u : Fin (2*n-1) → ℝ) (h : ∀ i, R₀ i u = 0) : u = 0 :=
    detect_of_span R₀ Finset.univ (sp₀ Finset.univ count) u (fun i => h i.val)
  have detect₁ (u : Fin (2*n-1) → ℝ) (h : ∀ i, R₁ i u = 0) : u = 0 :=
    detect_of_span R₁ Finset.univ (sp₁ Finset.univ count) u (fun i => h i.val)
  obtain ⟨h1, h2⟩ := energySphere_retained_two B A tests θ₀ θ₁ R₀ R₁ detect₀ detect₁ rank
  refine ⟨h1, ?_, ?_⟩
  · intro ne l hl
    obtain ⟨S, hc, hpay⟩ := h2 ne
    exact (small S hc).trans_le (Submodule.finrank_mono (hpay l hl))
  · intro «ω» hdirection l dl hl dr
    exact energySphere_retained_mixed B A R₀ dr l dl hl θ₀ «ω» (ang₀ «ω» hdirection) rank

include g in
private theorem retained_frame_at (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (x : M) (pulse : Icc lo hi) (v : Fin (n/20) → ℝ) :
    let y : Host := (extChartAt Iₘ x x,v,pulse.val)
    let H := nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b x D raw z m ρ θ d ds δ C ε
    ∃ fr : Fin (2*n-1) → Host → StressCoordinateModel n,
      (∃ U : Set Host, IsOpen U ∧ y∈U ∧ (∀ j, ContDiffOn ℝ ∞ (fr j) U) ∧
        (∀ s∈U, LinearIndependent ℝ (fun j => fr j s) ∧
          Submodule.span ℝ (range fun j => fr j s) = (H s).toLinearMap.ker) ∧
        ∀ i, ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) (M := M) (n := n)
          (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i) U) ∧
      let R (i : OldLine n) : Module.Dual ℝ FC := (frameOptionalRow (I := Iₘ) (M := M) (n := n)
        (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i y).toLinearMap
      (∀ S : Finset (OldLine n), (31*n+9)/10 ≤ S.card →
        Submodule.span ℝ (range fun i : S => R i.val) = ⊤) ∧
      (∀ «ω» : Fin (n/20) → ℝ, «ω» ≠ 0 →
        Submodule.span ℝ (range fun i : varyingTorusRows z.oldRows «ω» => R i.val) = ⊤) ∧
      (∀ S : Finset (OldLine n), S.card = 7*n/5 →
        2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan R S)) := by
  intro y H
  obtain ⟨U,hU,hy,_,fr,sm,ker,rows,_,span,angles,_,small⟩ :=
    frames x x (mem_extChartAt_source (I := Iₘ) x) v pulse
  refine ⟨fr,⟨U,hU,hy,sm,ker,rows⟩,?_⟩
  intro R
  exact ⟨span,angles,small⟩

include g in
/-- These bounds are on the tangent to the first incidence itself. The
same two material frames are used for all independent sphere centers, and
all costs retain the first projective mark. -/
theorem NativeOptionalFramesOn.retained_root_variations (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (x : M) (pulse : Icc lo hi) (v w : Fin (n/20) → ℝ) :
    let y (v : Fin (n/20) → ℝ) : Host := (extChartAt Iₘ x x,v,pulse.val)
    let H : HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
      nativeIntegerHeldChart (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
        (pos := pos) (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε
    let frameAt (v : Fin (n/20) → ℝ) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) :=
      ∃ U : Set Host,IsOpen U ∧ y v∈U ∧ (∀ j,ContDiffOn ℝ ∞ (fr j) U) ∧
        (∀ s∈U,LinearIndependent ℝ (fun j => fr j s) ∧ Submodule.span ℝ (range fun j => fr j s)= (H s).toLinearMap.ker) ∧
        ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) (M := M) (n := n) D raw z sf ds b x fr i) U
    ∃ f₀ f₁,frameAt v f₀ ∧ frameAt w f₁ ∧
      let row (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (v : Fin (n/20) → ℝ) (i : OldLine n) : Module.Dual ℝ FC := (frameOptionalRow (I := Iₘ) (M := M) (n := n) D raw z sf ds b x fr i (y v)).toLinearMap
      let R₀ := row f₀ v
      let R₁ := row f₁ w
      let θ₀ : Fin (n/20) → Real.Angle := fun j => (v j : Real.Angle)
      let θ₁ : Fin (n/20) → Real.Angle := fun j => (w j : Real.Angle)
      retainedReadingBounds (normalSpace (I := Iₘ) f x) z.oldRows R₀ R₁ θ₀ θ₁ (fun «ω» i =>
        (fderiv ℝ (frameOptionalRow (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          D raw z sf ds b x f₀ i) (y v) (0,«ω»,0)).toLinearMap) := by
  intro y H frameAt
  have one := retained_frame_at (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    D raw z m ρ sf θ d ds b g lo hi ε δ C κ frames x pulse
  obtain ⟨f₀,hf₀,sp₀,ang₀,_⟩ := one v
  obtain ⟨f₁,hf₁,sp₁,_,small⟩ := one w
  refine ⟨f₀,f₁,hf₀,hf₁,?_⟩
  intro row R₀ R₁ θ₀ θ₁
  exact retained_root_variations_core (n := n) (V := normalSpace (I := Iₘ) f x)
    z.oldRows z.primeTests R₀ R₁ θ₀ θ₁ sp₀ sp₁ ang₀ small (fun «ω» i =>
      (fderiv ℝ (frameOptionalRow (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        D raw z sf ds b x f₀ i) (y v) (0,«ω»,0)).toLinearMap)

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

#print axioms retained_first_rank
#print axioms retained_first_onto
#print axioms energySphereReading
#print axioms energySphereMixed
#print axioms energySphereReading_onto
#print axioms energySphere_retained_two
#print axioms energySphere_retained_mixed
#print axioms retained_nonpolar_coefficient_onto
#print axioms retained_energySphere_paths
#print axioms NativeOptionalFramesOn.retained_root_variations
#print axioms retained_root_dimension_budget
end CriticalEmbedding.Coefficients.FlagStarRows

