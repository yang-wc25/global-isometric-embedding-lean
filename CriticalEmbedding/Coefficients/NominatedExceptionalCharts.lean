import CriticalEmbedding.Coefficients.LowRankEnergyCharts

/-! Euclidean charts retaining every sphere radius and the complete first
incidence before projecting the independent second equations. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter Matrix Module Submodule GlobalEmbedding.Paper Stress Incidence Incidence.OldRows Incidence.OldClassification
open Incidence.FundedGraph (OldLine)
open Continuation (ElectedOldRowTests)
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

variable {V X T : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {n w : ℕ}

private def sphereColumnInclusion (B : OldLine n → FourEnergy →ₗ[ℝ] V) :
    sphereCoefficientTangents B →ₗ[ℝ] FourColumnFamily n V :=
  (LinearEquiv.piCongrRight fun _ : OldLine n => (energyColumnEquiv (V := V))).toLinearMap.comp
    (sphereCoefficientTangents B).subtype

def sphereSectionDerivative (B : OldLine n → FourEnergy →ₗ[ℝ] V)
    (F : FourColumnFamily n V →L[ℝ] (Fin w → ℝ)) : sphereCoefficientTangents B →ₗ[ℝ] (Fin w → ℝ) :=
  F.toLinearMap.comp (sphereColumnInclusion B)

theorem sphereSectionDerivative_physical (B : OldLine n → FourEnergy →ₗ[ℝ] V)
    (rows : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V) (r : OldLine n → FourEnergy) :
    sphereSectionDerivative B (columnFirstRead rows l r)=(dualEntries w).toLinearMap.comp (energySphereReading B rows l r) :=
  LinearMap.ext fun u => columnFirstRead_on_columns rows l r u.val

def nominatedSphereEquations (R : OldLine n → ℝ)
    (F G : X → FourColumnFamily n V →L[ℝ] (Fin w → ℝ)) (off add : X → Fin w → ℝ)
    (p : (Fin w → ℝ) →L[ℝ] T) (z : FourColumnFamily n V × X) :
    (OldLine n → ℝ) × (Fin w → ℝ) × T :=
  (fun i => inner ℝ (z.1 i) (z.1 i)-(R i)^2,F z.2 z.1+off z.2,p (G z.2 z.1+add z.2))

private theorem marked_sphere_smooth (R : OldLine n → ℝ)
    (F G : X → FourColumnFamily n V →L[ℝ] (Fin w → ℝ)) (off add : X → Fin w → ℝ)
    (p : (Fin w → ℝ) →L[ℝ] T) (O : Set (FourColumnFamily n V × X))
    (hF : ContDiffOn ℝ ∞ (fun z : FourColumnFamily n V × X => F z.2 z.1+off z.2) O)
    (hG : ContDiffOn ℝ ∞ (fun z : FourColumnFamily n V × X => G z.2 z.1+add z.2) O) :
    ContDiffOn ℝ ∞ (nominatedSphereEquations R F G off add p) O := by
  apply ContDiffOn.prodMk _ (hF.prodMk (p.contDiff.comp_contDiffOn hG))
  apply contDiffOn_pi.mpr
  intro i
  have height : ContDiff ℝ ∞ (fun z : FourColumnFamily n V × X => z.1 i) :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : FourColumnFamily n V → FourColumnFamily n V)) i).comp contDiff_fst
  exact ((height.inner ℝ height).sub contDiff_const).contDiffOn

private theorem marked_sphere_vertical (R : OldLine n → ℝ)
    (F G : X → FourColumnFamily n V →L[ℝ] (Fin w → ℝ)) (off add : X → Fin w → ℝ)
    (p : (Fin w → ℝ) →L[ℝ] T) (z : FourColumnFamily n V × X) (a : FourColumnFamily n V)
    (hs : DifferentiableAt ℝ (nominatedSphereEquations R F G off add p) z) :
    fderiv ℝ (nominatedSphereEquations R F G off add p) z (a,0)=
      (fun i => 2*inner ℝ (z.1 i) (a i),F z.2 a,p (G z.2 a)) := by
  let γ (s : ℝ) : FourColumnFamily n V × X := (z.1+s•a,z.2)
  have curve : HasDerivAt (fun s : ℝ => z.1+s•a) a 0 := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : FourColumnFamily n V) = (z.1 + t • a) - (z.1 + (0:ℝ) • a) - (t-0) • a
    simp
  have ray : HasDerivAt γ (a,0) 0 := curve.prodMk (hasDerivAt_const _ z.2)
  have hd : HasFDerivAt (nominatedSphereEquations R F G off add p)
      (fderiv ℝ (nominatedSphereEquations R F G off add p) z) (γ 0) := by
    have eq : γ 0=z := by simp [γ]
    rw [eq]
    exact hs.hasFDerivAt
  apply (hd.comp_hasDerivAt 0 ray).unique
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro i
    have hi := hasDerivAt_pi.mp curve i
    convert (hi.inner ℝ hi).sub_const ((R i)^2) using 1
    all_goals simp only [γ,Pi.add_apply,Pi.smul_apply,zero_smul,Pi.zero_apply,add_zero,real_inner_comm (a i) (z.1 i),two_mul]
  apply HasDerivAt.prodMk
  · exact ((F z.2).hasFDerivAt.comp_hasDerivAt 0 curve).add_const (off z.2)
  · exact p.hasFDerivAt.comp_hasDerivAt 0 (((G z.2).hasFDerivAt.comp_hasDerivAt 0 curve).add_const (add z.2))

/-- Inside the first incidence only the range of the second system on its
tangent is selected. The complete first equation and every prescribed
energy are preserved on the resulting containing manifold. -/
theorem nominated_second_local_chart (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (F G : X → FourColumnFamily n V →L[ℝ] (Fin w → ℝ)) (off add : X → Fin w → ℝ)
    (O : Set (FourColumnFamily n V × X)) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ (fun z : FourColumnFamily n V × X => F z.2 z.1+off z.2) O)
    (hG : ContDiffOn ℝ ∞ (fun z : FourColumnFamily n V × X => G z.2 z.1+add z.2) O)
    (B : OldLine n → FourEnergy →ₗ[ℝ] V) (x : X)
    (hz : ((fun i => fourEnergyColumns (B i)),x)∈O) (energy : ∀ i,‖fourEnergyColumns (B i)‖^2=(R i)^2)
    (first : F x (fun i => fourEnergyColumns (B i))+off x=0)
    (second : G x (fun i => fourEnergyColumns (B i))+add x=0)
    (onto : Surjective (sphereSectionDerivative B (F x))) :
    let z := ((fun i => fourEnergyColumns (B i)),x)
    let A := sphereSectionDerivative B (F x)
    let S := (sphereSectionDerivative B (G x)).domRestrict A.ker
    let full := nominatedSphereEquations R F G off add (ContinuousLinearMap.id ℝ (Fin w → ℝ))
    ∃ (d : ℕ) (U : Set (FourColumnFamily n V × X)) (W : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → FourColumnFamily n V × X),
      d+Fintype.card (OldLine n)+w+Module.finrank ℝ S.range = Module.finrank ℝ (FourColumnFamily n V)+Module.finrank ℝ X ∧
      IsOpen U ∧ z∈U ∧ U⊆O ∧ IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧ U∩full ⁻¹' {0}⊆g '' W ∧
      ∀ y∈g '' W,y∈O ∧ (∀ i,‖y.1 i‖^2=(R i)^2) ∧ F y.2 y.1+off y.2=0 := by
  intro z A S full
  let C := S.range
  obtain ⟨N,hN⟩ := C.exists_isCompl
  let p : (Fin w → ℝ) →L[ℝ] C := (C.projectionOnto N hN).toContinuousLinearMap
  let eqn := nominatedSphereEquations R F G off add p
  have sm := marked_sphere_smooth R F G off add p O hF hG
  have hdiff := (sm.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have verify : eqn z=0 := by
    apply Prod.ext
    · ext i
      change inner ℝ (fourEnergyColumns (B i)) (fourEnergyColumns (B i))-(R i)^2=0
      rw [real_inner_self_eq_norm_sq,energy i,sub_self]
    apply Prod.ext first
    change p (G x (fun i => fourEnergyColumns (B i))+add x)=0
    rw [second,map_zero]
  have sub : Surjective (fderiv ℝ eqn z) := by
    intro y
    let t i := y.1 i/(2*(R i)^2)
    let rad i := t i • fourEnergyColumns (B i)
    obtain ⟨u,hu⟩ := onto (y.2.1-F x rad)
    let col := sphereColumnInclusion B
    let rem : C := y.2.2-p (G x (rad+col u))
    obtain ⟨v,hv⟩ := rem.property
    have hp : p (S v)=rem := (congrArg p hv).trans (Submodule.projectionOnto_apply_left hN rem)
    let a := rad+col u+col v.val
    refine ⟨(a,0),?_⟩
    rw [marked_sphere_vertical R F G off add p z a hdiff]
    apply Prod.ext
    · ext i
      have tangent (H : sphereCoefficientTangents B) : inner ℝ (fourEnergyColumns (B i)) (col H i)=0 := by
        change coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (B i) (H.val i) = 0
        exact H.property i (Set.mem_univ i)
      have tu := tangent u
      have tv := tangent v.val
      change 2*inner ℝ (fourEnergyColumns (B i)) (rad i+col u i+col v.val i)=y.1 i
      rw [inner_add_right,inner_add_right,tu,tv,add_zero,add_zero]
      change 2*inner ℝ (fourEnergyColumns (B i)) (t i • fourEnergyColumns (B i))=_
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,energy i]
      dsimp [t]
      field_simp [(hR i).ne'] <;> ring
    apply Prod.ext
    · change F x (rad+col u+col v.val)=y.2.1
      have keep : F x (col v.val)=0 := v.property
      change F x (col u)=y.2.1-F x rad at hu
      rw [map_add,map_add,keep,hu,add_zero]
      abel
    · change p (G x ((rad+col u)+col v.val))=y.2.2
      change p (G x (col v.val))=rem at hp
      rw [map_add,map_add,hp]
      dsimp [rem]
      abel
  obtain ⟨dim,U,W,g,hU,hzU,hUO,hW,_,hg,im⟩ := regular_level_local_graph hO sm hz verify sub
  let K := (fderiv ℝ eqn z).ker
  let d := Module.finrank ℝ K
  let c : (Fin d → ℝ) ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  have image : (g ∘ c) '' (c ⁻¹' W)=U∩eqn ⁻¹' {0} := by
    rw [Set.image_comp,Set.image_preimage_eq _ c.surjective,im]
  refine ⟨d,U,c ⁻¹' W,g ∘ c,?_,hU,hzU,hUO,hW.preimage c.continuous,
    hg.comp c.contDiff.contDiffOn (mapsTo_preimage _ _),?_,?_⟩
  · change d+Module.finrank ℝ ((OldLine n → ℝ) × (Fin w → ℝ) × C) = Module.finrank ℝ (FourColumnFamily n V × X) at dim
    simpa only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Nat.add_assoc] using dim
  · rw [image]
    rintro y ⟨hy,zero⟩
    change full y = 0 at zero
    have radial := congrArg (fun v : (OldLine n → ℝ) × (Fin w → ℝ) × (Fin w → ℝ) => v.1) zero
    have hfirst := congrArg (fun v : (OldLine n → ℝ) × (Fin w → ℝ) × (Fin w → ℝ) => v.2.1) zero
    have hsecond : G y.2 y.1 + add y.2 = 0 :=
      congrArg (fun v : (OldLine n → ℝ) × (Fin w → ℝ) × (Fin w → ℝ) => v.2.2) zero
    refine ⟨hy,Prod.ext radial (Prod.ext hfirst ?_)⟩
    change p (G y.2 y.1 + add y.2) = 0
    rw [hsecond,map_zero]
  · rw [image]
    rintro y ⟨hy,eq⟩
    refine ⟨hUO hy,?_,congrArg (fun z => z.2.1) eq⟩
    intro i
    have he := congrFun (congrArg Prod.fst eq) i
    change inner ℝ (y.1 i) (y.1 i)-(R i)^2=0 at he
    rwa [real_inner_self_eq_norm_sq,sub_eq_zero] at he

/-- One countable family covers the exceptional points in any chart of the
first and second marks. Its image retains the first incidence throughout.
The dimension bound records only the independent second equations on the
first kernel, so discarded equations never need to be regular. -/
theorem countable_nominated_second_charts (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (F G : X → FourColumnFamily n V →L[ℝ] (Fin w → ℝ)) (off add : X → Fin w → ℝ)
    (O : Set (FourColumnFamily n V × X)) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ (fun z : FourColumnFamily n V × X => F z.2 z.1+off z.2) O)
    (hG : ContDiffOn ℝ ∞ (fun z : FourColumnFamily n V × X => G z.2 z.1+add z.2) O) (q : ℕ) :
    let S : Set (FourColumnFamily n V × X) := {z | z∈O ∧ (∀ i,‖z.1 i‖^2=(R i)^2) ∧
      F z.2 z.1+off z.2=0 ∧ G z.2 z.1+add z.2=0 ∧
      let B i := (energyColumnEquiv (V := V)).symm (z.1 i)
      let A := sphereSectionDerivative B (F z.2)
      Surjective A ∧ q≤Module.finrank ℝ ((sphereSectionDerivative B (G z.2)).domRestrict A.ker).range}
    ∃ (t : Set S),t.Countable ∧ ∃ (d : t → ℕ) (W : ∀ a : t,Set (Fin (d a) → ℝ))
      (g : ∀ a : t,(Fin (d a) → ℝ) → FourColumnFamily n V × X),
      (∀ i,d i+Fintype.card (OldLine n)+w+q≤Module.finrank ℝ (FourColumnFamily n V)+Module.finrank ℝ X ∧
        IsOpen (W i) ∧ ContDiffOn ℝ ∞ (g i) (W i) ∧
        ∀ y∈g i '' W i,y∈O ∧ (∀ i,‖y.1 i‖^2=(R i)^2) ∧ F y.2 y.1+off y.2=0) ∧ S⊆⋃ i,g i '' W i := by
  intro S
  let full := nominatedSphereEquations R F G off add (ContinuousLinearMap.id ℝ (Fin w → ℝ))
  have localChart (a : S) : ∃ (U : Set (FourColumnFamily n V × X)),IsOpen U ∧ a.val∈U ∧
      ∃ (d : ℕ) (W : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → FourColumnFamily n V × X),
      d+Fintype.card (OldLine n)+w+q≤Module.finrank ℝ (FourColumnFamily n V)+Module.finrank ℝ X ∧
      IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧ (∀ y∈g '' W,y∈O ∧ (∀ i,‖y.1 i‖^2=(R i)^2) ∧ F y.2 y.1+off y.2=0) ∧
      S∩U⊆g '' W := by
    let z := a.val
    rcases a.property with ⟨ho,energy,first,second,onto,rank⟩
    let B i := (energyColumnEquiv (V := V)).symm (z.1 i)
    have coeff : (fun i => fourEnergyColumns (B i))=z.1 := funext fun i => (energyColumnEquiv (V := V)).apply_symm_apply (z.1 i)
    obtain ⟨d,U,W,g,dim,hU,hzU,_,hW,hg,hin,hout⟩ :=
      nominated_second_local_chart R hR F G off add O hO hF hG B z.2 (by rw [coeff]; exact ho)
        (fun i => by simpa only [congrFun coeff i] using energy i)
        (by rw [coeff]; exact first) (by rw [coeff]; exact second) onto
    have rank' : q ≤ Module.finrank ℝ ((sphereSectionDerivative B (G z.2)).domRestrict
        (sphereSectionDerivative B (F z.2)).ker).range := rank
    have paid := (Nat.add_le_add_left rank' (d+Fintype.card (OldLine n)+w)).trans dim.le
    refine ⟨U,hU,by rw [coeff] at hzU; exact hzU,d,W,g,paid,hW,hg,hout,?_⟩
    intro y hy
    obtain ⟨_,en,f,g',_⟩ := hy.1
    apply hin
    refine ⟨hy.2,Prod.ext ?_ (Prod.ext f g')⟩
    ext i
    change inner ℝ (y.1 i) (y.1 i)-(R i)^2=0
    rw [real_inner_self_eq_norm_sq,en i,sub_self]
  choose U hU hu d W g hdim hW hg hout hsub using localChart
  have cover : S⊆⋃ a : S,U a := fun s hs => mem_iUnion.mpr ⟨⟨s,hs⟩,hu ⟨s,hs⟩⟩
  let euclid : (FourColumnFamily n V × X) ≃L[ℝ] (Fin (Module.finrank ℝ (FourColumnFamily n V × X)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  letI : SecondCountableTopology (FourColumnFamily n V × X) := euclid.toHomeomorph.secondCountableTopology
  obtain ⟨t,ht,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU cover
  refine ⟨t,ht,fun i => d i.val,fun i => W i.val,fun i => g i.val,fun i => ⟨hdim _,hW _,hg _,hout _⟩,?_⟩
  intro s hs
  obtain ⟨i,hi,hsi⟩ := mem_iUnion₂.mp (hcov hs)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hsub _ ⟨hs,hsi⟩⟩

/-- The coordinates of the dual preserve exactly the retained rank. -/
theorem retained_dual_entries_rank {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (F G : Z →ₗ[ℝ] Module.Dual ℝ (Fin w → ℝ)) :
    let e := (dualEntries w).toLinearMap
    Module.finrank ℝ ((e.comp G).domRestrict (e.comp F).ker).range=Module.finrank ℝ (G.domRestrict F.ker).range := by
  intro e
  let P := (G.domRestrict F.ker).range
  have eq : ((e.comp G).domRestrict (e.comp F).ker).range=P.map e := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      have hu : F u.val=0 := (dualEntries w).injective (u.property.trans (map_zero (dualEntries w)).symm)
      exact ⟨G u.val,⟨⟨u.val,hu⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      have hu : (e.comp F) u.val=0 := (congrArg e u.property).trans (map_zero e)
      exact ⟨⟨u.val,hu⟩,rfl⟩
  rw [eq]
  exact (P.equivMapOfInjective e (dualEntries w).injective).finrank_eq.symm

omit [FiniteDimensional ℝ X] in
theorem smooth_columnFirstRead {O : Set X} (a : X → FourColumnFamily n V)
    (row : OldLine n → X → (Fin w → ℝ) →L[ℝ] ℝ) (l : X → V) (r : OldLine n → X → FourEnergy)
    (ha : ContDiffOn ℝ ∞ a O) (hrow : ∀ i,ContDiffOn ℝ ∞ (row i) O) (hl : ContDiffOn ℝ ∞ l O)
    (hr : ∀ i,ContDiffOn ℝ ∞ (r i) O) :
    ContDiffOn ℝ ∞ (fun z => columnFirstRead (fun i => (row i z).toLinearMap) (l z) (fun i => r i z) (a z)) O := by
  apply contDiffOn_pi.mpr
  intro j
  simp_rw [columnFirstRead_eval]
  apply ContDiffOn.sum
  intro i _
  let op : EnergyColumnSpace V →L[ℝ] (FourEnergy →L[ℝ] V) := energyColumnOperator
  have clm : ContDiffOn ℝ ∞ (fun z => op (a z i)) O :=
    op.contDiff.comp_contDiffOn (contDiffOn_pi.mp ha i)
  exact ((hrow i).clm_apply (contDiffOn_const (c := (Pi.single j 1 : Fin w → ℝ)))).mul
    (hl.inner ℝ (clm.clm_apply (hr i)))

/-- Three smooth affine coefficient readings form the derivative in the
mixed angular and projective direction, using the very same matrices at
the nominated first root. -/
def columnMixedRead (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (row dr : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l dl : V)
    (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ) :
    FourColumnFamily n V →L[ℝ] (Fin w → ℝ) :=
  columnFirstRead dr l (integerEnergyValue A θ)+columnFirstRead row dl (integerEnergyValue A θ)+
    columnFirstRead row l (integerEnergyVelocity A θ «ω»)

theorem sphereSectionDerivative_mixed (B : OldLine n → FourEnergy →ₗ[ℝ] V)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (row dr : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l dl : V)
    (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ) :
    sphereSectionDerivative B (columnMixedRead A row dr l dl θ «ω»)=
      (dualEntries w).toLinearMap.comp (energySphereMixed B A row dr l dl θ «ω») := by
  apply LinearMap.ext
  intro u
  change
    columnFirstRead dr l (integerEnergyValue A θ) (fun i => fourEnergyColumns (u.val i)) +
        columnFirstRead row dl (integerEnergyValue A θ) (fun i => fourEnergyColumns (u.val i)) +
        columnFirstRead row l (integerEnergyVelocity A θ «ω») (fun i => fourEnergyColumns (u.val i)) =
      dualEntries w (scalarIncidenceVariation dr l (integerEnergyValue A θ) u.val +
        scalarIncidenceVariation row dl (integerEnergyValue A θ) u.val +
        scalarIncidenceVariation row l (integerEnergyVelocity A θ «ω») u.val)
  simp only [columnFirstRead_on_columns,map_add]

/-- The actual small second-row span is paid at the second mark. Distinct
lines and nontrivial angular velocities contribute the full remaining
system. The quantities here are the ranks used by the countable charts. -/
theorem nominated_physical_chart_ranks (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (tests : ElectedOldRowTests n A)
    (B : OldLine n → FourEnergy →ₗ[ℝ] V) (rank : ∀ i,3≤Module.finrank ℝ (B i).range)
    (row row' : OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (detect : ∀ v : Fin w → ℝ,(∀ i,row i v=0) → v=0)
    (detect' : ∀ v : Fin w → ℝ,(∀ i,row' i v=0) → v=0)
    (q : ℕ) (reserve : ∀ s : Finset (OldLine n),s.card=7*n/5 → q≤Module.finrank ℝ (markedRowSpan row' s))
    (θ φ : Fin (n/20) → Real.Angle) (l : V) (hl : l≠0) :
    let F := sphereSectionDerivative B (columnFirstRead row l (integerEnergyValue A θ))
    let G (l' : V) := sphereSectionDerivative B (columnFirstRead row' l' (integerEnergyValue A φ))
    Surjective F ∧
      (∀ l'∉Submodule.span ℝ {l},Module.finrank ℝ ((G l').domRestrict F.ker).range=w) ∧
      (θ≠φ → q≤Module.finrank ℝ ((G l).domRestrict F.ker).range) ∧
      ∀ «ω» : Fin (n/20) → ℝ,Submodule.span ℝ (range fun i : varyingTorusRows A «ω» => row i.val)=⊤ →
        ∀ dr dl,Module.finrank ℝ ((sphereSectionDerivative B (columnMixedRead A row dr l dl θ «ω»)).domRestrict F.ker).range=w := by
  intro F G
  have first := energySphereReading_onto B row l hl (integerEnergyValue A θ)
    (fun i => (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _) detect rank
  have a := energySphere_retained_two B A tests θ φ row row' detect detect' rank
  let D := energySphereReading B row l (integerEnergyValue A θ)
  let M (l' : V) := energySphereReading B row' l' (integerEnergyValue A φ)
  have eq (l' : V) : Module.finrank ℝ ((G l').domRestrict F.ker).range=Module.finrank ℝ ((M l').domRestrict D.ker).range := by
    change Module.finrank ℝ ((sphereSectionDerivative B (columnFirstRead row' l' _)).domRestrict
      (sphereSectionDerivative B (columnFirstRead row l _)).ker).range=_
    rw [sphereSectionDerivative_physical,sphereSectionDerivative_physical,retained_dual_entries_rank]
  refine ⟨?_,?_,?_,?_⟩
  · change Surjective (sphereSectionDerivative B (columnFirstRead row l _))
    rw [sphereSectionDerivative_physical]
    exact (dualEntries w).surjective.comp first
  · intro m hm
    rw [eq,LinearMap.range_eq_top.mpr (a.1 l m hl hm),finrank_top,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
  · intro ne
    obtain ⟨s,hs,sub⟩ := a.2 ne
    rw [eq]
    exact (reserve s hs).trans (Submodule.finrank_mono (sub l hl))
  · intro «ω» sp dr dl
    change Module.finrank ℝ ((sphereSectionDerivative B (columnMixedRead A row dr l dl θ «ω»)).domRestrict
      (sphereSectionDerivative B (columnFirstRead row l _)).ker).range=_
    rw [sphereSectionDerivative_mixed,sphereSectionDerivative_physical,retained_dual_entries_rank,
      LinearMap.range_eq_top.mpr (energySphere_retained_mixed B A row dr l dl hl θ «ω» sp rank),
      finrank_top,Subspace.dual_finrank_eq,Module.finrank_fin_fun]

#print axioms countable_nominated_second_charts
#print axioms nominated_physical_chart_ranks
end CriticalEmbedding.Coefficients.FlagStarRows
