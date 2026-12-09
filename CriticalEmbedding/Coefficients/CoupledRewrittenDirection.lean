import CriticalEmbedding.Coefficients.NativeRewrittenDirectionSeed
import CriticalEmbedding.Coefficients.RewrittenDirectionBound

/-! # Directional kernel bounds on the solved positive-coupling interval

The equations are the actual held evaluations together with ordinary
complex matrix-vector multiplication on each specified direction.
Largest-minor charts give a compact family of direction bases. The
lower rank of this joint matrix is therefore open simultaneously over
all nonzero lines and all independent pairs. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.RewrittenPrefix

open Matrix Set Function Filter Manifold ComplexPrefix MaterialDirection Continuation
open scoped Classical BigOperators ContDiff Topology

section Algebra

variable {n k d : ℕ}

/-- Rows of the complex directional equations in the original symmetric
stress coordinates. -/
def directionEquations (A : Fin k → Ambient n) (U : Matrix (Fin d) (Fin n) ℂ) :
    Ambient n →ₗ[ℂ] (Fin k ⊕ (Fin d × Fin n) → ℂ) where
  toFun D := Sum.elim (fun i => pairing (A i) D) (fun p => D.mulVec (U p.1) p.2)
  map_add' D Y := by
    funext p
    rcases p with i | ⟨i,j⟩
    · exact map_add (pairing (A i)) _ _
    · exact congrFun (Matrix.add_mulVec D Y (U i)) j
  map_smul' s D := by
    funext p
    rcases p with i | ⟨i,j⟩
    · exact map_smul (pairing (A i)) s D
    · exact congrFun (Matrix.smul_mulVec s D (U i)) j

def directionTable (A : Fin k → Ambient n) (U : Matrix (Fin d) (Fin n) ℂ) :=
  LinearMap.toMatrix' ((directionEquations A U).comp (stressEntries n))

theorem directionTable_read (A : Fin k → Ambient n) (U : Matrix (Fin d) (Fin n) ℂ) (v : Fin (slots n) → ℂ) :
    (directionTable A U).mulVec v = directionEquations A U (stressEntries n v) :=
  LinearMap.toMatrix'_mulVec _ _

theorem directionTable_mem (A : Fin k → Ambient n) (U : Matrix (Fin d) (Fin n) ℂ) (v : Fin (slots n) → ℂ) :
    v ∈ (directionTable A U).mulVecLin.ker ↔ stressEntries n v ∈ held (Submodule.span ℂ (range U)) A := by
  rw [held_iff,Submodule.span_le]
  change (directionTable A U).mulVec v = 0 ↔ _
  rw [directionTable_read]
  constructor
  · intro h
    refine ⟨stressEntries_symm v,?_,fun i => congrFun h (.inl i)⟩
    rintro _ ⟨i,rfl⟩
    exact funext fun j => congrFun h (.inr (i,j))
  · rintro ⟨_,kill,zero⟩
    funext p
    rcases p with i | ⟨i,j⟩
    · exact zero i
    · exact congrFun (show (stressEntries n v).mulVec (U i) = 0 from kill ⟨i,rfl⟩) j

theorem directionTable_dimension (A : Fin k → Ambient n) (U : Matrix (Fin d) (Fin n) ℂ) :
    Module.finrank ℂ (held (Submodule.span ℂ (range U)) A) =
      Module.finrank ℂ (directionTable A U).mulVecLin.ker := by
  let K := (directionTable A U).mulVecLin.ker
  let H := held (Submodule.span ℂ (range U)) A
  let L := ((stressEntries n).comp K.subtype).codRestrict H (fun v => (directionTable_mem A U v.val).mp v.property)
  have bij : Bijective L := by
    constructor
    · intro u v h
      exact Subtype.ext (stressEntries_injective (congrArg Subtype.val h))
    · intro D
      obtain ⟨z,hz,_⟩ := coordinates_of_symmetric D.val ((held_iff _ _ _).mp D.property).1
      refine ⟨⟨z,(directionTable_mem A U z).mpr (hz ▸ D.property)⟩,Subtype.ext hz⟩
  exact (LinearEquiv.ofBijective L bij).finrank_eq.symm

private theorem range_rows_mul (B : Matrix (Fin d) (Fin d) ℂ) (T : Matrix (Fin d) (Fin n) ℂ) :
    Submodule.span ℂ (range (B*T)) ≤ Submodule.span ℂ (range T) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : (B*T) i = ∑ j, B i j • T j := by
    funext l
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

private theorem range_rows_basis (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.det ≠ 0) (T : Matrix (Fin d) (Fin n) ℂ) :
    Submodule.span ℂ (range (B*T)) = Submodule.span ℂ (range T) := by
  apply le_antisymm (range_rows_mul B T)
  have h := range_rows_mul B⁻¹ (B*T)
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mul] at h
  exact h

/-- A dimension bound on every full frame of the prescribed size. -/
def DirectionBound (d loss : ℕ) (A : Fin k → Ambient n) : Prop :=
  ∀ U : Matrix (Fin d) (Fin n) ℂ, U.rank=d →
    Module.finrank ℂ (held (Submodule.span ℂ (range U)) A) ≤ loss

private theorem continuous_directionTable {X : Type*} [TopologicalSpace X]
    (A : X → Fin k → Ambient n) (U : X → Matrix (Fin d) (Fin n) ℂ)
    (hA : Continuous A) (hU : Continuous U) :
    Continuous (fun x => directionTable (A x) (U x)) := by
  apply continuous_pi
  rintro (i | ⟨i,j⟩) <;> apply continuous_pi <;> intro t
  · let Q := stressEntries n (Pi.single t 1)
    change Continuous (fun x => ∑ j, ∑ l, A x i j l*Q j l)
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
      (((continuous_apply l).comp ((continuous_apply j).comp ((continuous_apply i).comp hA))).mul continuous_const)
  · let Q := stressEntries n (Pi.single t 1)
    change Continuous (fun x => ∑ l, Q j l * U x i l)
    exact continuous_finsetSum _ fun l _ => continuous_const.mul ((continuous_apply l).comp ((continuous_apply i).comp hU))

/-- Simultaneous upper semicontinuity in every complex direction
subspace. The stress test uses the same matrix for the held readings and
the annihilation equations, so no assumption on their separate ranks
enters the proof. -/
theorem isOpen_directionBound (d loss : ℕ) :
    IsOpen {A : Fin k → Ambient n | DirectionBound d loss A} := by
  let Cube : Type := ↥(materialGraphCube d (n-d))
  letI : CompactSpace Cube := isCompact_iff_compactSpace.mp (isCompact_materialGraphCube d (n-d))
  let X : Type := Fin k → Ambient n
  let G (j : Fin d ↪ Fin n) (y : Cube) := materialGraphPlane (completeFirstPivot j).choose y.val
  let table (j : Fin d ↪ Fin n) (z : X × Cube) := directionTable z.1 (G j z.2)
  let V (j : Fin d ↪ Fin n) := {z : X × Cube | slots n-loss ≤ (table j z).rank}
  have hV (j : Fin d ↪ Fin n) : IsOpen (V j) := by
    apply rectangularRankLowerOpen
    have hval : Continuous (fun z : X × Cube => z.2.val) :=
      (continuous_subtype_val : Continuous (fun y : Cube => y.val)).comp
        (continuous_snd : Continuous (Prod.snd : X × Cube → Cube))
    exact continuous_directionTable _ _ continuous_fst
      ((contDiff_complexGraph (completeFirstPivot j).choose).continuous.comp hval)
  let W (j : Fin d ↪ Fin n) : Set X := (Prod.fst '' (V j)ᶜ)ᶜ
  have hW j : IsOpen (W j) := (isClosedMap_fst_of_compactSpace _ (hV j).isClosed_compl).isOpen_compl
  have rank (A : X) (U : Matrix (Fin d) (Fin n) ℂ) :
      Module.finrank ℂ (held (Submodule.span ℂ (range U)) A) ≤ loss ↔ slots n-loss ≤ (directionTable A U).rank := by
    rw [directionTable_dimension]
    have hd := (directionTable A U).mulVecLin.finrank_range_add_finrank_ker
    change (directionTable A U).rank + _ = _ at hd
    rw [Module.finrank_fin_fun] at hd
    omega
  suffices hh : {A : X | DirectionBound d loss A} = ⋂ j, W j by
    rw [hh]
    exact isOpen_iInter_of_finite hW
  ext A
  constructor
  · intro h
    apply mem_iInter.mpr
    rintro j ⟨⟨B,y⟩,hy,hBA⟩
    change B = A at hBA
    subst B
    exact hy ((rank A (G j y)).mp (h _ (materialGraphPlane_fullRank _ _)))
  · intro h U hU
    obtain ⟨j,T,hT,hB,he⟩ := boundedMaterialGraphCover U hU
    let y : Cube := ⟨T,hT⟩
    have hv : (A,y) ∈ V j := by
      by_contra bad
      exact (mem_iInter.mp h j) ⟨(A,y),bad,rfl⟩
    have hg := (rank A (G j y)).mpr hv
    rw [he,range_rows_basis _ hB]
    exact hg

private theorem rows_independent (U : Matrix (Fin d) (Fin n) ℂ) :
    LinearIndependent ℂ U ↔ U.rank=d := by
  change LinearIndependent ℂ U.row ↔ U.rank = d
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change d = Module.finrank ℂ (Submodule.span ℂ (range U.row)) ↔ U.rank = d
  rw [← U.rank_eq_finrank_span_row, eq_comm]

def OneTwoBounds (A : Fin k → Ambient n) : Prop :=
  (∀ u : Fin n → ℂ, u ≠ 0 → Module.finrank ℂ (held (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) A) ≤
    n-1+13603*(Nat.sqrt n+1)) ∧
  ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
    Module.finrank ℂ (held (Submodule.span ℂ (range u)) A) ≤ 13603*(Nat.sqrt n+1)

theorem isOpen_oneTwoBounds : IsOpen {A : Fin k → Ambient n | OneTwoBounds A} := by
  let h := (isOpen_directionBound (n := n) (k := k) 1 (n-1+13603*(Nat.sqrt n+1))).inter
    (isOpen_directionBound (n := n) (k := k) 2 (13603*(Nat.sqrt n+1)))
  suffices heq :
      {A : Fin k → Ambient n | DirectionBound 1 (n-1+13603*(Nat.sqrt n+1)) A} ∩
        {A | DirectionBound 2 (13603*(Nat.sqrt n+1)) A} = {A | OneTwoBounds A} by
    rw [← heq]
    exact h
  ext A
  constructor
  · rintro ⟨one,two⟩
    refine ⟨fun u hu => ?_,fun u hu => two (Matrix.of u) ((rows_independent _).mp hu)⟩
    let U : Matrix (Fin 1) (Fin n) ℂ := fun _ => u
    have hr : range U = {u} := by ext x; simp [U,eq_comm]
    have hi : LinearIndependent ℂ U := by
      rw [Fintype.linearIndependent_iff]
      intro f hf j
      have h₀ : f 0 • u = 0 := by simpa [U,Fin.sum_univ_one] using hf
      rw [Subsingleton.elim j 0]
      exact (smul_eq_zero.mp h₀).resolve_right hu
    calc
      Module.finrank ℂ (held (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) A) =
          Module.finrank ℂ (held (Submodule.span ℂ (range U)) A) :=
        congrArg (fun T : Set (Fin n → ℂ) => Module.finrank ℂ (held (Submodule.span ℂ T) A)) hr.symm
      _ ≤ _ := one U ((rows_independent U).mp hi)
  · rintro ⟨one,two⟩
    refine ⟨fun U hU => ?_,fun U hU => two U ((rows_independent U).mpr hU)⟩
    have hi := (rows_independent U).mpr hU
    have hu (i : Fin 1) : U i ≠ 0 := hi.ne_zero i
    have hr : range U = {U 0} := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        rw [Subsingleton.elim i 0]
        exact mem_singleton _
      · rintro rfl
        exact ⟨0,rfl⟩
    calc
      Module.finrank ℂ (held (Submodule.span ℂ (range U)) A) =
          Module.finrank ℂ (held (Submodule.span ℂ ({U 0} : Set (Fin n → ℂ))) A) :=
        congrArg (fun T : Set (Fin n → ℂ) => Module.finrank ℂ (held (Submodule.span ℂ T) A)) hr
      _ ≤ _ := one _ (hu 0)

end Algebra

section Coupling

open Bundle Incidence FlagStarRows Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Incidence.MasterGroup Incidence.FundedInventory Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline
  Incidence.BaselineBlocks Incidence.FundedGraph Incidence.SharpBaseline Incidence.PhysicalRegister
open scoped AtlasParameterInstances

variable {Site Color E H M Mark : Type*} [Fintype Site] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] [CompactSpace Mark] {n m k q : ℕ}

/-- Pointwise complexification of the actual real covariant held rows
in a material tangent basis. -/
def complexHeldCoordinates {X : Type*} [AddCommGroup X] [Module ℝ X]
    (β : Module.Basis (Fin n) ℝ X) (Γ : Fin q → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : Fin q → Ambient n :=
  fun i => (bilinearCoordinates β (Γ i)).map (algebraMap ℝ ℂ)

def PlateauDirections (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (x : M)
    (Γ : Fin q → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (c : atlas.centers), atlas.bump c x = 1 → ∀ hx : x ∈ (extChartAt I (c : M)).source,
    OneTwoBounds (complexHeldCoordinates (materialChartBasis b hx) Γ)

/-- Compactness over every material mark, phase and closed pulse
parameter gives a single interval for the nonlinear measuring solution.
The only regularity used for the solved first is that of its local
joint inverse on the open set furnished by the small-coupling lemma. -/
theorem coupled_direction_interval (atlas : FiniteJetAtlas I M) (A : MeasuringLayout Site Color (Fin q))
    (sw : Site → M → ℝ) (hsw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sw i))
    (base : M → Fin q → ℝ) (hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base)
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (pub : Fin 2 → Fin k → Fin 2 → M → ℝ) (hpub : ∀ a g j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a g j))
    (recv : Fin q → Fin 2) (diag : Mark → Fin q → ℝ) (hd : ∀ i, Continuous (fun y => diag y i))
    (amp : Fin q → M → ℝ) (hamp : ∀ i, Continuous (amp i))
    (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)
    (angles : Fin 2 → Fin k → Fin 2 → Mark → Real.Angle) (ha : ∀ a g j, Continuous (angles a g j)) :
    let τ := fun y a g => (angles a g 0 y).toReal
    let φ := fun y a g => (angles a g 1 y).toReal
    let Γ := fun ε y => intrinsicMasterRows (I := I) (fun i x => solvedScalarFamily A sw base ε x i)
      pub recv (diag y) (fun i => amp i (foot y)) δ C code (τ y) (φ y) (foot y)
    (∀ y : Mark, PlateauDirections atlas b (foot y) (Γ 0 y)) →
    ∃ r : ℝ, 0<r ∧ ∀ ε : ℝ, |ε| ≤ r → ∀ y : Mark, PlateauDirections atlas b (foot y) (Γ ε y) := by
  intro τ φ Γ seed
  let L := A.operator sw
  have hL : ContMDiff I 𝓘(ℝ,(Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) ∞ L :=
    contMDiff_finsetSum fun s _ => (hsw s).smul contMDiff_const
  obtain ⟨r,hr,Ω,hΩ,hsl,_,_,hΦ,_⟩ := manifoldSmallCouplingOn L base univ univ isOpen_univ isCompact_univ
    (subset_refl _) hL.contMDiffOn hb.contMDiffOn
  obtain ⟨r',hr',hsol⟩ := A.exists_solved_material sw base hsw hb
  let good (c : atlas.centers) : Set (ℝ × Mark) := {z | atlas.bump c (foot z.2) = 1 →
    ∀ hx : foot z.2 ∈ (extChartAt I (c : M)).source,
      OneTwoBounds (complexHeldCoordinates (materialChartBasis b hx) (Γ z.1 z.2))}
  have interiorGood (c : atlas.centers) (y : Mark) : (0,y) ∈ interior (good c) := by
    by_cases hp : atlas.bump c (foot y) = 1
    swap
    · apply mem_interior_iff_mem_nhds.mpr
      have hcont : Continuous (fun z : ℝ × Mark => atlas.bump c (foot z.2)) :=
        (atlas.bump c).continuous.comp (hfoot.comp continuous_snd)
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hp] with z hz
      exact fun h => (hz h).elim
    let e := extChartAt I (c : M)
    have hy : foot y ∈ e.source := (atlas.bump c).tsupport_subset_extChartAt_source
      (subset_tsupport _ (show atlas.bump c (foot y) ≠ 0 by rw [hp]; norm_num))
    let rd (f : ℝ × M → ℝ) (z : ℝ × Mark) (s : Fin n) :=
      fderiv ℝ (fun v => f (z.1,e.symm v)) (e (foot z.2)) (b s)
    let F (i : Fin q) (z : ℝ × M) := solvedScalarFamily A sw base z.1 z.2 i
    let G (a : Fin 2) (g : Fin k) (j : Fin 2) (z : ℝ × M) := pub a g j z.2
    let B (z : ℝ × Mark) : Matrix (Fin n × Fin n) (Fin q) ℝ := fun j i =>
      diag z.2 i * (rd (F i) z j.1 * rd (F i) z j.2) +
      (δ * amp i (foot z.2)) * ∑ g, C.mulVec (code i) g * ∑ p, ∑ l,
        primaryHessian (τ z.2 (recv i) g) (φ z.2 (recv i) g) p l *
          (rd (G (recv i) g p) z j.1 * rd (G (recv i) g l) z j.2)
    have hΩ₀ : (0,foot y) ∈ Ω := hsl ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,mem_univ _⟩
    have hF i s : ContinuousAt (fun z => rd (F i) z s) (0,y) :=
      continuous_chart_partial b (c : M) foot hfoot y hy (F i) Ω hΩ hΩ₀
        ((ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hΦ) s
    have hG a g j s : ContinuousAt (fun z => rd (G a g j) z s) (0,y) :=
      continuous_chart_partial b (c : M) foot hfoot y hy (G a g j) univ isOpen_univ (mem_univ _)
        ((hpub a g j).comp contMDiff_snd).contMDiffOn s
    have hB : ContinuousAt B (0,y) := by
      apply continuousAt_pi.mpr
      intro j
      apply continuousAt_pi.mpr
      intro i
      apply ContinuousAt.add (((hd i).comp continuous_snd).continuousAt.mul ((hF i j.1).mul (hF i j.2)))
      apply ContinuousAt.mul (continuousAt_const.mul (((hamp i).comp (hfoot.comp continuous_snd)).continuousAt))
      apply tendsto_finsetSum
      intro g _
      apply ContinuousAt.mul continuousAt_const
      apply tendsto_finsetSum
      intro p _
      apply tendsto_finsetSum
      intro l _
      exact ((primaryHessian_circle_continuous _ _ (ha _ g 0) (ha _ g 1) p l).comp continuous_snd).continuousAt.mul
        ((hG _ g p j.1).mul (hG _ g l j.2))
    let rows (z : ℝ × Mark) (i : Fin q) : Ambient n := Matrix.of fun s t => ((B z (s,t) i : ℝ) : ℂ)
    have hrows : ContinuousAt rows (0,y) := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro s
      apply continuousAt_pi.mpr
      intro t
      exact Complex.continuous_ofReal.continuousAt.comp (((continuous_apply i).continuousAt.comp
        ((continuous_apply (s,t)).continuousAt.comp hB)))
    have actual (z : ℝ × Mark) (hc : foot z.2 ∈ e.source) (he : z.1 ∈ Icc (-r') r') :
        rows z = complexHeldCoordinates (materialChartBasis b hc) (Γ z.1 z.2) := by
      let β := materialChartBasis b hc
      have hpot i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => F i (z.1,x)) :=
        (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp (hsol _ he).1
      have oldRead (i s) : rd (F i) z s =
          intrinsicScalarFirst (I := I) (fun x => F i (z.1,x)) (foot z.2) (β s) :=
        (materialChartBasis_first b hc _ (hpot i) s).symm
      have pubRead a g j s : rd (G a g j) z s = intrinsicScalarFirst (I := I) (pub a g j) (foot z.2) (β s) :=
        (materialChartBasis_first b hc _ (hpub a g j) s).symm
      funext i
      ext s t
      apply congrArg ((↑) : ℝ → ℂ)
      change B z (s,t) i = Γ z.1 z.2 i (β s) (β t)
      simp only [B,Γ,intrinsicMasterRows,intrinsicScalarSquare,groupTensor,LinearMap.add_apply,LinearMap.sum_apply,
        LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,oldRead,pubRead,F,bilinearCoordinates]
    have baseGood : OneTwoBounds (rows (0,y)) := by
      rw [actual (0,y) hy ⟨neg_nonpos.mpr hr'.le,hr'.le⟩]
      exact seed y c hp hy
    have around := hrows.preimage_mem_nhds (isOpen_oneTwoBounds.mem_nhds baseGood)
    have chart := ((hfoot.comp (continuous_snd : Continuous (@Prod.snd ℝ Mark))).continuousAt (x := ((0:ℝ),y))).preimage_mem_nhds
      ((isOpen_extChartAt_source (c : M)).mem_nhds hy)
    have slab := (continuous_fst : Continuous (@Prod.fst ℝ Mark)).continuousAt (x := (0,y))
    have he : ∀ᶠ z : ℝ × Mark in 𝓝 (0,y), z.1 ∈ Ioo (-r') r' :=
      slab.preimage_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr') hr')
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [around,chart,he] with z hz hchart hslab
    intro _ hc
    rw [← actual z hc ⟨hslab.1.le,hslab.2.le⟩]
    exact hz
  obtain ⟨r₀,hr₀,ball⟩ := compactChartParameterNeighborhood (univ : Set Mark) isCompact_univ
    (fun c => interior (good c)) (fun _ => isOpen_interior) (0 : ℝ) (fun c y _ => interiorGood c y)
  refine ⟨r₀,hr₀,?_⟩
  intro ε hε y c hp hx
  exact (interior_subset (ball c ⟨by simpa [Metric.mem_closedBall,Real.dist_eq] using hε,mem_univ y⟩) :
    (ε,y) ∈ good c) hp hx

end Coupling

end CriticalEmbedding.Coefficients.RewrittenPrefix

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding RewrittenPrefix MaterialDirection Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {pos : 0<n} (D : NativeInventory I M n pos)

private local instance coupledRewrittenDirectionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

def NativeDirectionalHeldWindow {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let ren := D.name.trans expandName
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm
  PaidPhysicalWindow (I := I)
    (fun ε => (CoupledQuint.Returns (I := I) pos D.name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ (∀ mark : PaidMark n M lo hi,
        LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      HeldStressInertia foot σ B (n/8) ε ∧
      ∀ mark : PaidMark n M lo hi, NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark) ∧
      ∀ mark : PaidMark n M lo hi, PlateauDirections D.atlas b mark.1
        (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark))
    A ds base B
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

/-- Adjoin both directional bounds to the positive coupling interval
while retaining the genuine held kernel dimension, scalar measuring
inverse, two inertia bounds and prescribed-metric floor. -/
theorem NativeExactHeldWindow.withDirections (hn : 9 ≤ n) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (hraw : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ) (hlo : 0<lo)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hds : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds s))
    (hactive : ∀ x, (activeSiteNames d x).card ≤ siteColorBound (oldDegree n))
    (initial : plateauInitialBound pos D.name D.reserve D.atlas b (restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw))
    («prefix» : RestoredPrefixPass 35 pos D.name D.reserve D.atlas b (restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw))
    (paid : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    NativeDirectionalHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code := by
  let axis := fundedTorusAxis n
  let name := D.name
  let recv := fundedReceiver name
  let detector := restoredMasterCode z name recv (rowCode code)
  let pulse := Fin.last D.beforePulse
  let X := PaidMark n M lo hi
  let foot : X → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let diag := fun y : X => pulseDiagonal pulse y.2.2.val
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m name ρ θ raw i x
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let sup (j : Edge (oldIncidence pos)) (x : M) := oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) x
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (x : M) := (z.masterScale a : ℝ) * raw (.inr (.inr (a,j))) x
  let angles (a l i) (y : X) := publicAngle axis z.elementary a l i y.2.1
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have hb : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ base :=
    CoupledQuint.baseFields_smooth pos name (layout m) z.actualShift G ρ sup θ bank hG hρ
      (fun _ => contMDiff_const.mul (hraw _)) hθ (fun _ _ => contMDiff_const.mul (hraw _))
  have hdiag (i : Fin (D.beforePulse+1)) : Continuous (fun y => diag y i) := by
    by_cases hp : i = pulse <;> simp only [diag,pulseDiagonal,hp,if_true,if_false] <;> fun_prop
  have ha (a l i) : Continuous (angles a l i) :=
    (continuous_publicAngle axis z.elementary a l i).comp (continuous_fst.comp continuous_snd)
  let F := restoredScalarList pos axis z m name ρ θ raw
  have hF i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i) :=
    (ContinuousLinearMap.proj i : (Fin (D.beforePulse+1) → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hb
  have hsite : siteColorBound (oldDegree n) ≤ 35*(Nat.sqrt n+1) := by
    have h := order_le_sqrt pos
    unfold siteColorBound oldDegree
    omega
  have seed (y : X) : PlateauDirections D.atlas b y.1 (nativeGammaRows D raw z m ρ θ d δ C code y) := by
    intro c hp hx
    let β := materialChartBasis b hx
    let Γ := nativeGammaRows D raw z m ρ θ d δ C code y
    let rows := complexHeldCoordinates β Γ
    let del := (activeSiteNames d y.1).image upperSiteLabel
    have hdrop : del.card ≤ 35*(Nat.sqrt n+1) := Finset.card_image_le.trans ((hactive _).trans hsite)
    let sc (i : Fin (D.beforePulse+1)) : ℂ := diag y i
    apply plateau_held_one_two hn D.heldCount pos name D.reserve D.atlas b F initial «prefix» c y.1 hx hp del hdrop
      rows id sc
    · intro i _
      change (↑(pulseDiagonal pulse y.2.2.val i) : ℂ) ≠ 0
      intro hzero
      exact (pulseDiagonal_pos pulse (hlo.trans_le y.2.2.property.1) i).ne' (congrArg Complex.re hzero)
    · intro i hi'
      have hzero := siteAmplitude_eq_zero_off_targets upperSiteLabel d y.1 i hi'
      have he (j : Fin n) : intrinsicScalarFirst (I := I) (F i) y.1 (β j) =
          atlasScalarFirst D.atlas b (F i) y.1 (c,j) := by
        change mvfderiv I (F i) y.1 (materialChartBasis b hx j) = _
        rw [materialChartBasis_first b hx (F i) (hF i) j]
        simp only [atlasScalarFirst,hp,one_mul]
      ext s t
      change ((diag y i * (intrinsicScalarFirst (I := I) (F i) y.1 (β s) *
        intrinsicScalarFirst (I := I) (F i) y.1 (β t)) +
        (δ*siteAmplitude upperSiteLabel d i y.1)*_ : ℝ) : ℂ) = _
      rw [hzero,mul_zero,zero_mul,add_zero,he,he]
      simp only [sc,Matrix.smul_apply,smul_eq_mul,ordinaryRow,Matrix.of_apply,Complex.ofReal_mul] <;> rfl
  let dirs (ε : ℝ) := ∀ y : X, PlateauDirections D.atlas b y.1
    (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε y)
  have first : dirs 0 := by
    intro y
    rw [nativeCoupledGammaRows_zero]
    exact seed y
  have keep : ∃ r : ℝ, 0 < r ∧ ∀ ε, |ε| ≤ r → dirs ε :=
    coupled_direction_interval D.atlas A ds hds base hb b foot continuous_fst (publicScalar axis z raw)
      (fun a l i => hG _) recv diag hdiag (siteAmplitude upperSiteLabel d)
      (fun i => (siteAmplitude_contMDiff upperSiteLabel d hd i).continuous) δ C detector angles ha first
  unfold NativeExactHeldWindow at paid
  unfold NativeDirectionalHeldWindow
  exact paid_window_add_rank (I := I) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    _ dirs A ds base _ _ _ paid keep

def NativeDirectionalHeldFiber (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeDirectionalHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b held

theorem NativeRewrittenDirectionFiber.coupled (hn : 9 ≤ n) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (lib : BankCutoffLibrary (I := I) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (hlo : 0<lo)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeRewrittenDirectionFiber D 35 Nmin f₀ t b g old bank w region lo hi C) :
    NativeDirectionalHeldFiber D Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeDirectionalHeldFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  have hsite (x : M) : (activeSiteNames d x).card ≤ siteColorBound (oldDegree n) := by
    simpa only [Fintype.card_fin] using colored_site_tsupport_card_le K d upperSiteColor sites.separate
      (fun j => (sites.layout.donor_incidence j).mpr) x
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,«prefix»⟩ := choose δ hδ J hJ hbase
  have hrows := NativeExactHeldWindow.withDirections D hn raw (fun i => (hf i).add (finiteJetField_contMDiff _ _ _))
    z m ρ sf θ d ds b g lo hi δ hlo C code prog.smooth (fun a => (lib.1 _ hθ a).1)
    sites.layout.donor_smooth sites.layout.selector_smooth hsite initial «prefix» paid
  exact ⟨z,m,hm,cand,hrows,initial,«prefix»⟩

theorem NativeInventory.elect_coupled_directions
    (hn : max (nativeCoefficientThreshold 35) (FundedInertia.fundedInertiaThreshold 35) ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeDirectionalHeldFiber D Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  obtain ⟨C,hC,dist,old,ho,bank,hb,lib,w,hw',t,seed,full⟩ :=
    D.elect_rewritten_direction_seed 35 hn hd g f₀ hf Nmin lo hi hl W hW hw
  have h9 : 9 ≤ n := by
    have h := (le_max_left _ _).trans hn
    dsimp only [nativeCoefficientThreshold] at h
    omega
  exact ⟨C,hC,dist,old,ho,bank,hb,lib,w,hw',t,seed,fun region hreg =>
    NativeRewrittenDirectionFiber.coupled D h9 Nmin f₀ hf t b g old bank lib w region lo hi hl C (full region hreg)⟩


#print axioms RewrittenPrefix.isOpen_directionBound
#print axioms RewrittenPrefix.coupled_direction_interval
#print axioms NativeExactHeldWindow.withDirections
#print axioms NativeInventory.elect_coupled_directions

end CriticalEmbedding.Coefficients.FlagStarRows
