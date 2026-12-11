import CriticalEmbedding.Coefficients.RelativeChartAvoidance
import CriticalEmbedding.Coefficients.EnergyProductHemisphere

/-! Relative avoidance across all hemispheres of the actual product of
energy spheres. Independent radii supply exactly one real variable per
label in the ambient count. Radial normalization returns the deformation
to the original prescribed energies and fixes every prescribed trace. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Module Filter
open scoped Topology ContDiff Classical BigOperators InnerProductSpace

private theorem imagesWithExtraVariables {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S T : Set X} {price fee : ℕ → Prop}
    (cover : smoothImagesIn S T price) (f : X×E → Y) (smooth : ContDiff ℝ ∞ f)
    (size : ∀ k,price k → fee (k+Module.finrank ℝ E)) :
    smoothImagesIn (f '' (S×ˢuniv)) univ fee := by
  obtain ⟨A,countable,charts,hits⟩ := cover
  let k (e : A) := e.val.1+Module.finrank ℝ E
  let coord (e : A) : (Fin (k e) → ℝ) ≃L[ℝ] ((Fin e.val.1 → ℝ)×E) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_fin_fun,Module.finrank_prod,Module.finrank_fin_fun])
  let W (e : A) := coord e ⁻¹' (e.val.2.1×ˢuniv)
  let g (e : A) (v : Fin (k e) → ℝ) := f (e.val.2.2 ((coord e v).1),(coord e v).2)
  let entry (e : A) : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → Y) := ⟨k e,W e,g e⟩
  letI : Countable A := countable.to_subtype
  refine ⟨range entry,countable_range _,?_,?_⟩
  · rintro _ ⟨e,rfl⟩
    obtain ⟨pay,o,sm,_⟩ := charts e.val e.property
    refine ⟨size _ pay,(o.prod isOpen_univ).preimage (coord e).continuous,?_,subset_univ _⟩
    have fstSmooth : ContDiff ℝ ∞ (fun v : Fin (k e) → ℝ => (coord e v).1) :=
      contDiff_fst.comp (coord e).contDiff
    have sndSmooth : ContDiff ℝ ∞ (fun v : Fin (k e) → ℝ => (coord e v).2) :=
      contDiff_snd.comp (coord e).contDiff
    have lands : MapsTo (fun v => (coord e v).1) (W e) e.val.2.1 := fun _ hv => hv.1
    exact smooth.comp_contDiffOn ((sm.comp fstSmooth.contDiffOn lands).prodMk sndSmooth.contDiffOn)
  · rintro _ ⟨⟨x,t⟩,⟨hx,_⟩,rfl⟩
    obtain ⟨e,he,u,hu,eq⟩ := mem_iUnion₂.mp (hits hx)
    let i : A := ⟨e,he⟩
    refine mem_iUnion₂.mpr ⟨entry i,mem_range_self _,(coord i).symm (u,t),?_,?_⟩
    · change coord i ((coord i).symm (u,t))∈e.2.1 ×ˢ (univ : Set E)
      rw [(coord i).apply_symm_apply]
      exact ⟨hu,mem_univ _⟩
    · change f (e.2.2 (coord i ((coord i).symm (u,t))).1,(coord i ((coord i).symm (u,t))).2)=_
      rw [(coord i).apply_symm_apply]
      exact congrArg (fun v => f (v,t)) eq

variable {I V P : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def liveRadialParameters : Set ((I → V)×P) := {q | ∀ i,q.1 i≠0}

theorem isOpen_liveRadialParameters : IsOpen (liveRadialParameters (I := I) (V := V) (P := P)) := by
  change IsOpen {q : (I → V)×P | ∀ i,q.1 i≠0}
  simp only [setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  have eval : Continuous (fun u : I → V => u i) := continuous_apply i
  have coord : Continuous (fun q : (I → V) × P => q.1 i) := eval.comp continuous_fst
  exact isOpen_ne_fun coord (continuous_const : Continuous (fun _ : (I → V) × P => (0 : V)))

variable (R : I → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := V) R
local notation "Raw" => ((I → V)×P)
local notation "Live" => (liveRadialParameters (I := I) (V := V) (P := P))

def radialProjection (q : Live) : Sphere×P :=
  (⟨fun i => (R i/‖q.val.1 i‖) • q.val.1 i,fun i => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hR i).le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (q.property i))]⟩,q.val.2)

theorem radialProjection_continuous : Continuous (radialProjection (V := V) (P := P) R hR) := by
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) (continuous_snd.comp continuous_subtype_val)
  have eval : Continuous (fun u : I → V => u i) := continuous_apply i
  have c : Continuous (fun q : Live => q.val.1 i) := eval.comp (continuous_fst.comp continuous_subtype_val)
  have factor : Continuous (fun q : Live => R i/‖q.val.1 i‖) :=
    continuous_const.div c.norm (fun q => norm_ne_zero_iff.mpr (q.property i))
  exact factor.smul c

def sphereToRaw (q : Sphere×P) : Raw := (q.1.val,q.2)

include hR in
theorem sphereToRaw_live (q : Sphere×P) : sphereToRaw R q∈Live := by
  intro i
  exact norm_ne_zero_iff.mp ((q.1.property i).trans_ne (hR i).ne')

theorem radialProjection_sphereToRaw (q : Sphere×P) :
    radialProjection R hR ⟨sphereToRaw R q,sphereToRaw_live R hR q⟩=q := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  change (R i/‖q.1.val i‖) • q.1.val i=q.1.val i
  rw [q.1.property i,div_self (hR i).ne',one_smul]

def radialBad (S : Set (Sphere×P)) : Set Raw :=
  {q | ∃ h : q∈Live,radialProjection R hR ⟨q,h⟩∈S}

theorem radialBad_open_complement {S : Set (Sphere×P)} (closed : IsClosed S) :
    IsOpen (Live \ radialBad R hR S) := by
  let project := radialProjection (V := V) (P := P) R hR
  have openSub := closed.isOpen_compl.preimage (radialProjection_continuous (V := V) (P := P) R hR)
  have eq : (Subtype.val '' (project ⁻¹' Sᶜ))=Live \ radialBad R hR S := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,fun ⟨_,bad⟩ => hz bad⟩
    · rintro ⟨live,h⟩
      refine ⟨⟨q,live⟩,fun bad => h ⟨live,bad⟩,rfl⟩
  rw [←eq]
  exact isOpen_liveRadialParameters.isOpenMap_subtype_val _ openSub

theorem energy_compact_hemisphere_cover :
    ∃ t : Finset Sphere,∀ a' : Sphere,∃ a∈t,a'∈(energyProductHemisphere R hR a).target := by
  have compact : IsCompact {u : I → V | ∀ i,‖u i‖=R i} := by
    convert isCompact_univ_pi (fun i => isCompact_sphere (0:V) (R i)) using 1
    ext u
    simp [Metric.mem_sphere,dist_zero_right,Set.mem_pi]
  letI : CompactSpace Sphere := isCompact_iff_compactSpace.mp compact
  let U (a : Sphere) := (energyProductHemisphere R hR a).target
  have center (a : Sphere) : a∈U a := by
    let e := energyProductHemisphere R hR a
    have hit : e 0∈e.target := e.map_source (show (0 : EnergyTangentProduct a.val)∈e.source from mem_univ _)
    have centerEq : e 0=a := energyChart_center R hR a
    rw [centerEq] at hit
    exact hit
  obtain ⟨t,cover⟩ := (isCompact_univ : IsCompact (univ : Set Sphere)).elim_finite_subcover U
    (fun a => (energyProductHemisphere R hR a).open_target) (fun a _ => mem_iUnion.mpr ⟨a,center a⟩)
  refine ⟨t,?_⟩
  intro a
  obtain ⟨i,hi,ha⟩ := mem_iUnion₂.mp (cover (mem_univ a))
  exact ⟨i,hi,ha⟩

include hR in
theorem energy_projection_dimension (a : Sphere) :
    Module.finrank ℝ (EnergyTangentProduct a.val×P)+Module.finrank ℝ (I → ℝ)=Module.finrank ℝ Raw := by
  have live (i : I) : a.val i≠0 := norm_ne_zero_iff.mp ((a.property i).trans_ne (hR i).ne')
  have dr : Module.finrank ℝ (I → ℝ)=Fintype.card I := by simp
  have dv : Module.finrank ℝ (I → V)=Fintype.card I*Module.finrank ℝ V := by
    rw [Module.finrank_pi_fintype]
    simp [nsmul_eq_mul]
  rw [Module.finrank_prod,Module.finrank_prod,energyTangentProduct_finrank a.val live,dr,dv]
  cases isEmpty_or_nonempty I with
  | inl empty =>
    letI : IsEmpty I := empty
    simp
  | inr inst =>
    let i := Classical.choice inst
    letI : Nontrivial V := ⟨⟨a.val i,0,live i⟩⟩
    have v := Module.finrank_pos (R := ℝ) (M := V)
    have count := congrArg (fun k => Fintype.card I*k) (show Module.finrank ℝ V-1+1=Module.finrank ℝ V by omega)
    simp only [Nat.mul_add,Nat.mul_one] at count
    omega

/-- The inverse radial image of the bad set has the original codimension
in the whole unconstrained parameter vector space. The finite hemisphere
cover is independent of the subsequent disk or simplex. -/
theorem radialBad_counted_cover (S : Set (Sphere×P)) (b : ℕ)
    (charts : ∀ a : Sphere,smoothImagesIn {v : EnergyTangentProduct a.val×P | (energyProductHemisphere R hR a v.1,v.2)∈S}
      univ (fun k => k+b≤Module.finrank ℝ (EnergyTangentProduct a.val×P))) :
    smoothImagesIn (radialBad R hR S) univ (fun k => k+b≤Module.finrank ℝ Raw) := by
  obtain ⟨t,cover⟩ := energy_compact_hemisphere_cover (V := V) R hR
  let rays (a : Sphere) (q : (EnergyTangentProduct a.val×P)×(I → ℝ)) : Raw :=
    (fun i => q.2 i • energyHemisphereFamily R a.val q.1.1 i,q.1.2)
  have sm (a : Sphere) : ContDiff ℝ ∞ (rays a) := by
    refine ContDiff.prodMk (contDiff_pi.mpr (fun i => ?_)) (contDiff_snd.comp contDiff_fst)
    exact ((contDiff_apply ℝ (fun _ : I => ℝ) i).comp contDiff_snd).smul
      (((contDiff_apply ℝ (fun _ : I => V) i).comp (energyHemisphere_smooth R hR a.val)).comp (contDiff_fst.comp contDiff_fst))
  let dom (a : Sphere) := {v : EnergyTangentProduct a.val×P | (energyProductHemisphere R hR a v.1,v.2)∈S}
  have piece (a : t) : smoothImagesIn (rays a.val '' (dom a.val ×ˢ univ)) univ
      (fun k => k+b≤Module.finrank ℝ Raw) := by
    apply imagesWithExtraVariables (charts a.val) (rays a.val) (sm a.val)
    intro k price
    have bill := energy_projection_dimension (P := P) R hR a.val
    omega
  refine (smoothImagesIn.iUnion piece).mono ?_ subset_rfl (fun _ h => h)
  rintro q ⟨live,bad⟩
  let y := radialProjection R hR ⟨q,live⟩
  obtain ⟨a,ha,mem⟩ := cover y.1
  let e := energyProductHemisphere R hR a
  let v := e.symm y.1
  have back : e v=y.1 := e.right_inv mem
  apply mem_iUnion.mpr
  refine ⟨⟨a,ha⟩,((v,q.2),fun i => ‖q.1 i‖/R i),⟨?_,mem_univ _⟩,Prod.ext ?_ rfl⟩
  · change (e v,q.2)∈S
    rw [back]
    exact bad
  · funext i
    have eq := congrArg (fun c : Sphere => c.val i) back
    change energyHemisphereFamily R a.val v i=(R i/‖q.1 i‖) • q.1 i at eq
    change (‖q.1 i‖/R i) • energyHemisphereFamily R a.val v i=q.1 i
    have invScale : ‖q.1 i‖/R i*(R i/‖q.1 i‖)=1 := by
      field_simp [(hR i).ne',norm_ne_zero_iff.mpr (live i)] <;> ring
    rw [eq,smul_smul,invScale,one_smul]

/-- A deformation on an arbitrary compact test crosses any number of
hemispheres. Its final image avoids the given bad set on every point;
a neighborhood of the whole prescribed trace is fixed for all times. -/
theorem global_relative_energy_avoidance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (S : Set (Sphere×P)) (closed : IsClosed S) (b : ℕ)
    (charts : ∀ a : Sphere,smoothImagesIn {v : EnergyTangentProduct a.val×P | (energyProductHemisphere R hR a v.1,v.2)∈S}
      univ (fun k => k+b≤Module.finrank ℝ (EnergyTangentProduct a.val×P)))
    (K : Set X) (compact : IsCompact K) (source : smoothImagesIn K univ (fun d => d<b))
    (B : Set K) (fixed : IsCompact B) (f : C(K,Sphere×P)) (clean : ∀ x∈B,f x∉S) :
    ∃ (out : C(unitInterval×K,Sphere×P)) (W : Set K),IsOpen W ∧ B⊆W ∧
      (∀ x,out (0,x)=f x) ∧ (∀ t,∀ x∈W,out (t,x)=f x) ∧ ∀ x,out (1,x)∉S := by
  let raw (x : K) : Raw := sphereToRaw R (f x)
  have cr : Continuous raw := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp f.continuous
  have boundary : MapsTo raw B (Live \ radialBad R hR S) := by
    intro x hx
    refine ⟨sphereToRaw_live R hR (f x),?_⟩
    rintro ⟨live,hb⟩
    have restore : radialProjection R hR ⟨raw x,live⟩=f x := radialProjection_sphereToRaw R hR (f x)
    rw [restore] at hb
    exact clean x hx hb
  obtain ⟨H,W,cH,opW,BW,start,held,inLive,endClean⟩ := (radialBad_counted_cover R hR S b charts).relative_compact_test
    isOpen_liveRadialParameters (radialBad_open_complement R hR closed) K compact source B fixed raw cr
    (fun x => sphereToRaw_live R hR _) boundary 1 zero_lt_one
  let lift (z : unitInterval×K) : Live := ⟨H z,(inLive z.1 z.2).1⟩
  have lift_cont : Continuous lift := cH.subtype_mk (fun z => (inLive z.1 z.2).1)
  let out : C(unitInterval×K,Sphere×P) := ⟨radialProjection R hR ∘ lift,
    (radialProjection_continuous (V := V) (P := P) R hR).comp lift_cont⟩
  have preserved (t : unitInterval) (x : K) (same : H (t,x)=raw x) : out (t,x)=f x := by
    have eq : lift (t,x)=⟨raw x,sphereToRaw_live R hR (f x)⟩ := Subtype.ext same
    exact (congrArg (radialProjection R hR) eq).trans (radialProjection_sphereToRaw R hR (f x))
  exact ⟨out,W,opW,BW,fun x => preserved _ _ (start x),fun t x hx => preserved _ _ (held t x hx),
    fun x bad => endClean x ⟨(inLive 1 x).1,bad⟩⟩

/-- Chartwise closedness is closedness on the actual product, since the
energy hemisphere about each point has an open inverse chart at it. -/
theorem isClosed_of_energy_chart_closed (S : Set (Sphere×P))
    (closed : ∀ a : Sphere,IsClosed {v : EnergyTangentProduct a.val×P | (energyProductHemisphere R hR a v.1,v.2)∈S}) :
    IsClosed S := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a,p⟩ good
  let e := energyProductHemisphere R hR a
  have eq0 : e 0=a := energyChart_center R hR a
  have inT : a∈e.target := by
    have hit : e 0∈e.target := e.map_source (show (0:EnergyTangentProduct a.val)∈e.source from mem_univ _)
    rwa [eq0] at hit
  let pull (q : Sphere×P) : EnergyTangentProduct a.val×P := (e.symm q.1,q.2)
  have fstAt : ContinuousAt (Prod.fst : Sphere×P → Sphere) (a,p) := continuous_fst.continuousAt
  have inverseAt : ContinuousAt (fun q : Sphere×P => e.symm q.1) (a,p) := (e.symm.continuousAt inT).comp fstAt
  have cont : ContinuousAt pull (a,p) := inverseAt.prodMk continuous_snd.continuousAt
  have coord : pull (a,p)∈{v : EnergyTangentProduct a.val×P | (e v.1,v.2)∈S}ᶜ := by
    change (e (e.symm a),p)∉S
    rwa [e.right_inv inT]
  have hnear : ∀ᶠ q : Sphere×P in 𝓝 (a,p), (e (pull q).1, (pull q).2) ∉ S :=
    cont ((closed a).isOpen_compl.mem_nhds coord)
  have dom : ∀ᶠ q : Sphere×P in 𝓝 (a,p),q.1∈e.target := fstAt (e.open_target.mem_nhds inT)
  filter_upwards [hnear,dom] with q hq hd
  change (e (e.symm q.1),q.2)∉S at hq
  rwa [e.right_inv hd] at hq

#print axioms radialBad_counted_cover
#print axioms global_relative_energy_avoidance
#print axioms isClosed_of_energy_chart_closed

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

