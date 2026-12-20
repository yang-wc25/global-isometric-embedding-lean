import CriticalEmbedding.Installation.TerminalAngularEnergy

/-!
# Prepaid template columns on terminal rooms

Standalone abstract prepaid template column, signed forcing, ground velocity,
and exact spectral-node construction extracted from `TerminalSampledShape.lean`
with zero outer section variables.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
  CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

abbrev native_prepaid_template_columns
    {Idx X : Type*} {S : Type} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v))
    (sameStress : upd.stress=jg)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d)) :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.anchor
  let labelAt := templates.labelAt
  let sites := templates.sites
  let tags := templates.tags
  let region := templates.region
  let part := templates.part
  let info := templates.info
  let centers := (Classical.choice bought).centers
  let cells := (Classical.choice bought).cell
  let prices := (Classical.choice bought)
  let facts := prices
  let tubes := facts
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought
  let pad := ray.choose
  let ζ := min prices.ρ prices.δ/2
  let Par := X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))
  let graph := {q:Par×S | ∃ h:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,h⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
    ‖q.1.2.1-C i₀ q.1.1‖≤ζ ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤ζ}
  let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
  let earlyRaw := fun (site:↥sites) (tag:↥(tags site)) =>
    let index := addr false
    let lab := labelAt tag.val.val false
    let c := cells index lab
    let center := centers index lab.val
    let proto := (z tag.val.val false).val.2
    let b := L i₀ 1 lab.val.val c.d
    let μ₀ := μ i₀ 1 lab.val.val c.d
    letI : μ₀.IsAddHaarMeasure := haar _ _ _ _
    let input := fun w:Par=>((w.1,proto),w.2)
    let padSite := pad∩tsupport (part site)
    let compactSite : IsCompact padSite := ray.choose_spec.1.inter_right (isClosed_tsupport _)
    let buffer := exists_compact_between compactSite ((info.2.2 site).1) (fun _ hp=>info.1 site hp.2)
    let H := input '' buffer.choose
    let continuous : Continuous input := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    let cH : IsCompact H := buffer.choose_spec.1.image continuous
    let actual (v) (hv:v∈H) := show c.works jg gm coords center μ₀ b v from by
      obtain ⟨w,hw,rfl⟩ := hv
      exact ((info.2.2 site).2.2.2.2 tag false w (buffer.choose_spec.2.2 hw)).1
    let maps (v) (hv:v∈H) (a:ℝ) (ha:a∈Icc (0:ℝ) c.scale) (θ) (hθ:θ∈b) :
        (v,c.sectionPoint v+a • θ)∈c.guard := by
      rcases ha.1.eq_or_lt with eq | pos
      · subst a
        simpa only [zero_smul,add_zero] using (actual v hv).1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sampling⟩ := actual v hv
        exact (sampling a pos ha.2).1 hθ
    let face := fun p=>center.chart (1,c.angle p)
    let material := fun p=>((face p,(c.right p 0,c.right p 1)),((c.left p 0,c.left p 1),c.hessian p))
    let smooth := (facts.guards index lab).2.1
    let reg : ContDiffOn ℝ ∞ material c.guard :=
      (((center.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk smooth.2.2.2)).prodMk
        ((smooth.1 0).prodMk (smooth.1 1))).prodMk (((smooth.2.1 0).prodMk (smooth.2.1 1)).prodMk smooth.2.2.1))
    let priced := native_radial_column_quadrature material c.guard (facts.guards index lab).1 reg H cH b
      (compactBody _ _ _ _) μ₀ c.sectionPoint (fun v hv=>(actual v hv).2.1.continuousAt.continuousWithinAt) c.scale maps
    let raw := fun (w:Par) (hw:w∈buffer.choose) => priced.choose_spec.2 (input w) ⟨w,hw,rfl⟩
    And.intro buffer (And.intro priced.choose_spec.1 raw)
  fun (y:Model) (hy:y∈V) (base:par y∈Prod.fst '' graph)
      (a:ℝ) (ha:0<a) (har:a≤tubes.r (addr false))
      {dim:ℕ} (frame:(upd.row y).ker≃L[ℝ]CriticalEmbedding.E dim) =>
  let selected := part.exists_pos_of_mem base
  let primary := selected.choose
  let positive := V∩par ⁻¹' {p:Par | 0<part primary p}
  let posOpen : IsOpen positive := rawOn.continuousOn.isOpen_inter_preimage openV
    (isOpen_lt continuous_const (part primary).contMDiff.continuous)
  let posCenter : y∈positive := ⟨hy,selected.choose_spec⟩
  let den := fun x:Model => ∑ s:↥sites,(part s (par x))^2
  let amps := fun (s:↥sites) (x:Model) => part s (par x)/Real.sqrt (den x)
  let denominator (x:Model) (hx:x∈positive) : 0<den x := (sq_pos_of_pos hx.2).trans_le
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun s:↥sites=>(part s (par x))^2)
      (fun s _=>sq_nonneg _) (Finset.mem_univ primary))
  let partition (x:Model) (hx:x∈positive) : (∑ s:↥sites,(amps s x)^2)=1 := by
    have hd := denominator x hx
    calc
      _ = (∑ s:↥sites,(part s (par x))^2)/den x := by
        simp only [amps,div_pow,Real.sq_sqrt hd.le,Finset.sum_div]
      _ = 1 := div_self hd.ne'
  let perSite := fun (site:↥sites) (atSite:par y∈tsupport (part site)) =>
    let activeFamily := fun (t:↥(tags site)) (bit:Bool) =>
      native_active_template_physical_family Tile jg gm gmPos coords K C D₁ E₀ μ L
        i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
        site t bit y hy atSite
    let siteMargin := native_prepaid_signed_kernel_margin Tile jg gm coords K C D₁ E₀ μ L
      i₀ l₀ compact cn cd ce epos resc bought site
    let T := ↥(tags site)
    letI : Nonempty T := by
      obtain ⟨t,ht⟩ := (info.2.2 site).2.2.1
      exact ⟨⟨t,ht⟩⟩
    let index := addr false
    let lab := fun t:T => labelAt t.val.val false
    let cell := fun t:T => cells index (lab t)
    let center := fun t:T => centers index (lab t).val
    let deg := fun t:T => (cell t).d
    let Z := fun t:T => NativeMarkSource 96 (deg t)
    let prototype := fun t:T => (z t.val.val false).val.2
    let rawAt := fun (t:T) (p:Model) => ((liftY p,prototype t),(test p,fderiv ℝ test p))
    let inc := fun (t:T) (p:Model×Z t) => (rawAt t p.1,p.2)
    let O := V∩par ⁻¹' region site
    let guard := fun t:T => (Prod.fst ⁻¹' O)∩(inc t ⁻¹' (cell t).guard)
    let offset := fun t:T => (cell t).sectionPoint (rawAt t y)
    let ξ := fun (t:T) (p:Model×Z t) => (center t).chart (1,(cell t).angle (inc t p))
    let law := fun t:T => μ i₀ 1 (lab t).val.val (deg t)
    let body := fun t:T => L i₀ 1 (lab t).val.val (deg t)
    let G (t:T) : NativeAngularField upd coords (fderiv ℝ upd.row) (ξ t) (y,offset t) := by
      let source := activeFamily t false
      have rawReg : ContDiffOn ℝ ∞ (rawAt t) V :=
        (rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd
      have track : ContDiffOn ℝ ∞ (inc t) (guard t) :=
        (rawReg.comp contDiffOn_fst (fun _ hp => hp.1.1)).prodMk contDiffOn_snd
      have inside : MapsTo (inc t) (guard t) (cell t).guard := fun _ hp=>hp.2
      have smooth := (facts.guards index (lab t)).2.1
      exact
        { guard := guard t
          isOpen_guard := source.2.2.2.1
          anchor := source.2.2.2.2.1
          inDomain := fun _ hp=>onD hp.1.1
          right := fun p=>(cell t).right (inc t p)
          left := fun p=>(cell t).left (inc t p)
          hessian := fun p=>(cell t).hessian (inc t p)
          face := (center t).chart.contDiff.comp_contDiffOn
            (contDiffOn_const.prodMk (smooth.2.2.2.comp track inside))
          smoothRight := fun j=>(smooth.1 j).comp track inside
          smoothLeft := fun j=>(smooth.2.1 j).comp track inside
          smoothHessian := smooth.2.2.1.comp track inside
          physical := fun p hp=>by rw [sameStress]; exact (source.2.2.2.2.2.1 p hp).2 }
    let signed (v:(upd.row y).ker) (nv:(v:S)≠0) := show ∃ t:T,∀ θ∈body t,
        let p := (y,offset t+a • θ)
        0<mixedStressCovector upd.stress (ξ t p) (ξ t p) v from by
      obtain ⟨u,hu,_⟩ := undo y hy
      obtain ⟨t,hit⟩ := siteMargin.choose_spec.2 (par y) (interior_subset (ray.choose_spec.2.1 base))
        atSite (upd.row y) ⟨u,hu⟩ v.val nv v.property
      refine ⟨t,?_⟩
      intro θ hθ
      let p := (y,offset t+a • θ)
      have good := (mul_nonneg siteMargin.choose_spec.1.le (norm_nonneg v.val)).trans_lt
        (hit false a ha.le har θ hθ)
      change 0<(1:ℝ)*mixedStressCovector jg (ξ t p) (ξ t p) v at good
      rw [sameStress]
      simpa only [one_mul] using good
    letI : ∀ t:T,(law t).IsAddHaarMeasure := fun _ => haar _ _ _ _
    let active := O∩par ⁻¹' {p:Par | 0<part primary p}
    let openO : IsOpen O := rawOn.continuousOn.isOpen_inter_preimage openV (info.2.2 site).1
    let openActive : IsOpen active := (rawOn.continuousOn.mono (show O⊆V from inter_subset_left)).isOpen_inter_preimage
      openO (isOpen_lt continuous_const (part primary).contMDiff.continuous)
    let atActive : y∈active := ⟨⟨hy,info.1 site atSite⟩,selected.choose_spec⟩
    let normalized := fun x (hx:x∈active) => partition x ⟨hx.1.1,hx.2⟩
    let maskReg : ContDiffOn ℝ ∞ (amps site) active := by
      have inV : active⊆V := fun _ h=>h.1.1
      have each (s:↥sites) : ContDiffOn ℝ ∞ (fun z=>part s (par z)) active :=
        (part s).contMDiff.contDiff.comp_contDiffOn (rawOn.mono inV)
      have regDen : ContDiffOn ℝ ∞ den active := by
        apply ContDiffOn.sum
        intro s _
        exact (each s).pow 2
      intro x hx
      have hd := denominator x ⟨hx.1.1,hx.2⟩
      exact (((each site).contDiffAt (openActive.mem_nhds hx)).div
        ((Real.contDiffAt_sqrt hd.ne').comp x (regDen.contDiffAt (openActive.mem_nhds hx)))
        (Real.sqrt_pos.mpr hd).ne').contDiffWithinAt
    let shift := fun (t:T) (x:Model) => (cell t).sectionPoint (rawAt t x)
    let smooth (t:T) : ContDiffOn ℝ ∞ (shift t) active := by
      obtain ⟨_,_,_,_,_,_,_,regular,_,_⟩ := activeFamily t false
      exact regular.mono inter_subset_left
    let maps (t:T) (x:Model) (hx:x∈active) :
        MapsTo (fun θ => (x,shift t x+a • θ)) (body t) (G t).guard := by
      obtain ⟨_,_,_,_,_,_,_,_,window,_⟩ := activeFamily t false
      exact window x hx.1 a ha har
    let count : Fintype.card T ≤ ∑ q : ↥sites,(tags q).card := by
      simpa only [Fintype.card_coe] using Finset.single_le_sum
        (s:=Finset.univ) (f:=fun q:↥sites=>(tags q).card) (fun q _ => Nat.zero_le _) (Finset.mem_univ site)
    let cRoom := nativeAngularRoomChart upd y (onD atActive.1.1)
    let modelRoom := (cRoom.fiberEquiv y cRoom.center_mem).trans frame
    let hSeed := native_angular_columns_positive_span upd (onD atActive.1.1) frame deg body law
      (fun _ => compactBody _ _ _ _) (fun _ => mass _ _ _ _) G (fun t => shift t y) a
      (fun t => maps t y atActive) signed
    let hSpatial := native_angular_menu_spatial upd active openActive (fun _ hx => onD hx.1.1) y atActive
      frame deg body law (fun _ => compactBody _ _ _ _) (fun _ => mass _ _ _ _) G shift a smooth maps
      signed cRoom
    let hForcing := native_angular_menu_forcing_of_patch upd (fun _ hx => onD hx.1.1) y cRoom modelRoom
      (nativeAngularColumn upd deg body law G shift a) (amps site) maskReg
      (nativeAngularLocalMenu upd active (fun _ hx => onD hx.1.1) y deg body law
        (fun _ => compactBody _ _ _ _) G shift a maps cRoom modelRoom)
      (nativeAngularSlot upd active (fun _ hx => onD hx.1.1) y deg body law
        (fun _ => compactBody _ _ _ _) G shift a maps cRoom modelRoom)
      hSpatial.choose hSpatial.choose_spec.1 hSpatial.choose_spec.2.1 hSpatial.choose_spec.2.2.1
      hSpatial.choose_spec.2.2.2.choose hSpatial.choose_spec.2.2.2.choose_spec.1
      hSpatial.choose_spec.2.2.2.choose_spec.2.1 hSpatial.choose_spec.2.2.2.choose_spec.2.2.1
      hSpatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2
    let reached := And.intro hSeed (And.intro hSpatial hForcing)
    let rows := reached.2.2.2.choose
    let inActive : rows.window⊆active := fun _ hx=>
      (reached.2.1.choose_spec.2.2.1 (reached.2.2.2.choose_spec.1 ▸ hx)).1
    let materials := fun (K:Set Model) (ck:IsCompact K) (inK:K⊆rows.window)
        (χ:Model→ℝ) (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (t:T) =>
      let made := native_compact_affine_ground_menu upd (G t) (body t) (compactBody _ _ _ _) (law t)
        active (shift t) a (smooth t) (maps t) K ck (inK.trans inActive) χ sc cc
      let T₀ := made.choose_spec.choose
      let paid := made.choose_spec.choose_spec
      let track := fun (x:Model) (θ:Z t)=>(x,shift t x+a • θ)
      let read (x:Model) (hx:x∈K) (d:ℝ) :
          (∫ θ:body t,let m := T₀.mark (d,track x θ.val)
            (nativeGaussianMass m.damping*(1/2:ℝ)*(‖m.realCoeff 0‖^2+‖m.imagCoeff 0‖^2)) •
              mixedStressCovector upd.stress m.frequency m.frequency ∂compactMaterialHaar (body t) (law t))=
            rows.column x t := by
        rw [reached.2.2.2.choose_spec.2.1]
        exact paid.2.2.2.2.2 x hx d
      let lower (x:Model) (hx:x∈K) (θ:Z t) (ht:θ∈body t) (d:ℝ) (hd:d∈Icc (0:ℝ) 1) (v:Model) :
          T₀.dampingFloor*‖v‖^2≤
            markHessianForm ((G t).hessian (track x θ)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v := by
        have coercive := T₀.coercive (d,track x θ) (paid.2.2.2.2.1 x hx θ ht d hd) v
        have onBody := made.choose.includes (show track x θ ∈ _ from ⟨(x,θ),⟨hx,ht⟩,rfl⟩)
        simpa only [paid.2.2.2.1 _ onBody d] using coercive
      let jets := fun (x:Model) (hx:x∈K) (θ:Z t) (ht:θ∈body t) (d:ℝ) (hd:d∈Icc (0:ℝ) 1)
          (J:ℕ) (ρ:ℝ) (small:ρ∈Icc (0:ℝ) 1) (Y:Set Model) =>
        T₀.paid J small (paid.2.2.2.2.1 x hx θ ht d hd) Y
      And.intro made (And.intro read (And.intro lower jets))
    let centered := fun (K:Set Model) (ck:IsCompact K) (inK:K⊆rows.window)
        (χ:Model→ℝ) (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (one:∀ u:Model,‖u‖<1 → χ u=1) (t:T) =>
      let made := (materials K ck inK χ sc cc t).1
      let T₀ := made.choose_spec.choose
      let data := made.choose_spec.choose_spec
      let collar := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer K active ck openActive (inK.trans inActive))
      let A := native_centered_ground_menu (body t) T₀ (collar.extend (shift t))
        (collar.extend_smooth openActive _ (smooth t)) a (fun u hu=>by rw [data.2.1]; exact one u hu)
      let track := fun (x:Model) (θ:body t)=>(x,shift t x+a • θ.val)
      let menu : ∃ P:CenteredGaussianMenu (body t) n,P.size=1 ∧ P.cutoff=χ ∧
          (∀ j,P.grade j=0 ∧ ∀ l,P.multi j l=0) ∧
          ∀ x∈K,∀ (θ:body t) (d:ℝ),
            let m := P.mark θ (d,x)
            let ground := T₀.mark (d,track x θ)
            m.width=d ∧ m.weight=ground.weight ∧ m.frequency=ground.frequency ∧
              m.damping=ground.damping ∧ m.chirp=ground.chirp ∧
              ∀ i,m.realCoeff i=ground.realCoeff 0 ∧ m.imagCoeff i=ground.imagCoeff 0 := by
        refine ⟨A,rfl,data.2.1,data.2.2.1,?_⟩
        intro x hx θ d m ground
        have offsetEq : collar.extend (shift t) x=shift t x := (collar.extend_germ (shift t) (collar.includes hx)).eq_of_nhds
        have onBody := made.choose.includes (show track x θ ∈ _ from ⟨(x,θ.val),⟨hx,θ.property⟩,rfl⟩)
        have original := data.2.2.2.1 _ onBody d
        have read : m=ground := by
          change { T₀.mark (d,(x,collar.extend (shift t) x+a • θ.val)) with width:=d }=T₀.mark (d,track x θ)
          rw [offsetEq]
          change { T₀.mark (d,track x θ) with width:=d }=T₀.mark (d,track x θ)
          rw [original]
        refine ⟨rfl,?_,?_,?_,?_,?_⟩
        · exact congrArg (fun m=>m.weight) read
        · exact congrArg (fun m=>m.frequency) read
        · exact congrArg (fun m=>m.damping) read
        · exact congrArg (fun m=>m.chirp) read
        · intro i
          have hi : i=(0:Fin 1) := Subsingleton.elim _ _
          subst i
          exact ⟨congrArg (fun m=>m.realCoeff 0) read,congrArg (fun m=>m.imagCoeff 0) read⟩
      let P := menu.choose
      let saved : tsupport P.cutoff⊆tsupport χ := by
        simpa only [menu.choose_spec.2.1] using (Subset.rfl : tsupport χ⊆tsupport χ)
      let placed := fun (U:Set Model) (inside:U⊆ep.target) (tube:GaussianSourceTube K (tsupport χ) U)
          (maximal:ep∈maximalAtlas IM ∞ M) (x:Model) (hx:x∈K) (d:{b:ℝ // 0<b})
          (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap) (θ:body t) =>
        native_fixed_ground_source P ep maximal K U ck inside tube saved x hx d ρ hr small θ
      And.intro menu placed
    let spectral := fun (x:Model) (hx:x∈rows.window) (t:T) =>
      let openAt := inActive hx
      let rad := tubes.r index
      let below := (tubes.windows index (lab t)).2.2.1
      let original := native_original_physical_window_on_template upd jg gm gmPos coords (center t) (cell t)
        (facts.guards index (lab t)).1 (law t) (body t) (prototype t) 1 rad below
        (Metric.ball (prototype t) rad) (region site) (info.2.2 site).1 ((info.2.2 site).2.2.2.2 t false)
        V openV onD liftY test rawOn onto undo x openAt.1.1 openAt.1.2
      let ν := compactMaterialHaar (body t) (law t)
      let ratio := fun θ:body t=>
        let p := (x,shift t x+a • θ.val)
        nativePhysicalRatio upd.stress (upd.metric x) coords (upd.row x) (fderiv ℝ upd.row x)
          (ξ t p) ((G t).right p) ((G t).left p) ((G t).hessian p)
      let cost := (cell t).constant/a*(4*(2*((cell t).cutoff:ℝ)+3))
      let event := show (∀ ε:ℝ,0≤ε → ε≤1 → ν (spectralFailure ratio ε)≤ENNReal.ofReal (cost*ε)) ∧
          ∀ U:Set (body t),0<ν U →
            let margin := min 1 ((ν U).toReal/(2*(cost+1)))
            0<margin ∧ margin≤1 ∧ ∀ ε:ℝ,0<ε → ε≤margin → ∃ θ∈U,SpectralSeparated (ratio θ) ε from by
        dsimp only [ratio]
        rw [sameStress]
        exact native_original_spectral_marginal (law t) (body t) (compactBody _ _ _ _) original.2.2.2.2.2.2.1
          (facts.guards index (lab t)).2.2.2.le a ha (har.trans below)
      let physical := fun θ:body t => (G t).physical (x,shift t x+a • θ.val) (maps t x openAt θ.property)
      And.intro event physical
    let radial := fun (K:Set Model) (ck:IsCompact K) (fits:K⊆rows.window) (t:T) =>
      let activeK := fits.trans inActive
      let rad := tubes.r index
      let below := (tubes.windows index (lab t)).2.2.1
      let rawFit : IsCompact ((rawAt t) '' K) := ck.image_of_continuousOn
        (((rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd).continuousOn.mono (fun _ hx=>(activeK hx).1.1))
      let worksAt (v) (hv:v∈(rawAt t) '' K) := show (cell t).works jg gm coords (center t) (law t) (body t) v from by
        obtain ⟨x,hx,rfl⟩ := hv
        exact ((info.2.2 site).2.2.2.2 t false (par x) (activeK hx).1.2).1
      let ontoAt (v) (hv:v∈(rawAt t) '' K) := show Surjective v.2.1 from by
        obtain ⟨x,hx,rfl⟩ := hv
        exact onto x (activeK hx).1.1
      let inverse := (cell t).exists_uniform_mixedStressRangeSection_bound_on_tube jg gm coords (center t)
        rawFit (compactBody _ _ _ _) worksAt (facts.guards index (lab t)).2.1 ontoAt
        (show rad∈Icc (0:ℝ) (cell t).scale from ⟨ha.le.trans har,below⟩)
      let mapsAt (x:Model) (hx:x∈K) (r:ℝ) (hr:r∈Icc (0:ℝ) rad) (θ:Z t) (hθ:θ∈body t) :
          (x,shift t x+r • θ)∈(G t).guard := by
        let full := native_original_physical_window_on_template upd jg gm gmPos coords (center t) (cell t)
          (facts.guards index (lab t)).1 (law t) (body t) (prototype t) 1 rad below
          (Metric.ball (prototype t) rad) (region site) (info.2.2 site).1 ((info.2.2 site).2.2.2.2 t false)
          V openV onD liftY test rawOn onto undo x (activeK hx).1.1 (activeK hx).1.2
        rcases hr.1.eq_or_lt with eq | pos
        · subst r
          simpa only [zero_smul,add_zero] using full.2.2.2.2.1
        · exact full.2.2.2.2.2.2.2.2.1 x (activeK hx).1 r pos hr.2 hθ
      let ticket := native_radial_column_quadrature (G t).unitColumn (G t).guard (G t).isOpen_guard
        (G t).unitColumn_smooth K ck (body t) (compactBody _ _ _ _) (law t) (shift t)
        ((smooth t).continuousOn.mono activeK) rad mapsAt
      let ν := compactMaterialHaar (body t) (law t)
      let draw := fun x (θ:body t)=>(G t).unitColumn (x,shift t x+a • θ.val)
      let receipt := show ∃ F:Model→(body t)→StrongDual ℝ S,F=draw ∧ ∃ L>0,
          (∀ x∈K,∀ b∈Icc (0:ℝ) rad,∀ θ:body t,
            let sample := fun u:body t=>(G t).unitColumn (x,shift t x+b • u.val)
            ‖ν.real univ • sample θ-∫ u,sample u ∂ν‖≤(2*L*b)*ν.real univ) ∧
          ∀ x∈K,∀ θ:body t,‖ν.real univ • F x θ-rows.column x t‖≤(2*L*a)*ν.real univ from by
        refine ⟨draw,rfl,ticket.choose,ticket.choose_spec.1,ticket.choose_spec.2,?_⟩
        intro x hx θ
        rw [reached.2.2.2.choose_spec.2.1]
        exact ticket.choose_spec.2 x hx a ⟨ha.le,har⟩ θ
      And.intro receipt inverse
    let pointSigns := fun (x:Model) (hx:x∈rows.window) (inPad:par x∈pad)
        (onPart:par x∈tsupport (part site)) (v:(upd.row x).ker) (nv:(v:S)≠0) =>
      show ∃ t:T,∀ θ:body t,0<(G t).unitColumn (x,shift t x+a • θ.val) v from by
        obtain ⟨u,hu,_⟩ := undo x (inActive hx).1.1
        obtain ⟨t,found⟩ := siteMargin.choose_spec.2 (par x) inPad onPart (upd.row x) ⟨u,hu⟩ v.val nv v.property
        refine ⟨t,?_⟩
        intro θ
        let p := (x,shift t x+a • θ.val)
        have inside := maps t x (inActive hx) θ.property
        have sight := (mul_nonneg siteMargin.choose_spec.1.le (norm_nonneg v.val)).trans_lt
          (found false a ha.le har θ.val θ.property)
        change 0<(1:ℝ)*mixedStressCovector jg (ξ t p) (ξ t p) v at sight
        have seen : 0<mixedStressCovector upd.stress (ξ t p) (ξ t p) v := by
          rw [sameStress]
          simpa only [one_mul] using sight
        have energy := native_angular_ground_energy_pos upd (G t) p inside
        have mass0 := nativeGaussianMass_pos _ ((G t).damping_definite (EuclideanSpace.equiv (Fin n) ℝ) inside)
        change 0<((G t).gaussianMass p*(1/2:ℝ)*upd.groundEnergy x (ξ t p) ((G t).right p 0) ((G t).right p 1))*
          mixedStressCovector upd.stress (ξ t p) (ξ t p) v
        exact mul_pos (mul_pos (mul_pos mass0 (by norm_num)) energy) seen
    And.intro (And.intro (And.intro (And.intro count (And.intro reached.1 (And.intro reached.2.1 (And.intro normalized reached.2.2)))) materials) centered) (And.intro spectral (And.intro radial pointSigns))
  let initial := (perSite primary (subset_tsupport _ selected.choose_spec.ne')).1.1.1
  let participants := Finset.univ.filter (fun s:↥sites => par y∈tsupport (part s))
  let elected := fun s:↥participants => perSite s.val (Finset.mem_filter.mp s.property).2
  let fund := fun s:↥participants => (elected s).1.1.1
  let rows := fun s:↥participants => (fund s).2.2.2.2.2.choose
  let off := Finset.univ \ participants
  let outside := fun s:↥off => V∩par ⁻¹' (tsupport (part s.val))ᶜ
  let neighborhood := positive∩((⋂ s:↥participants,(rows s).window)∩(⋂ s:↥off,outside s))
  let subWindow (s:↥participants) : neighborhood⊆(rows s).window := fun _ hx => mem_iInter.mp hx.2.1 s
  let opened : IsOpen neighborhood := posOpen.inter ((isOpen_iInter_of_finite (fun s=>(rows s).opened)).inter
    (isOpen_iInter_of_finite (fun s=>rawOn.continuousOn.isOpen_inter_preimage openV (isClosed_tsupport _).isOpen_compl)))
  let centerIn : y∈neighborhood := ⟨posCenter,mem_iInter.mpr (fun s=>(rows s).center),mem_iInter.mpr fun s=>
    ⟨hy,fun active=>(Finset.mem_sdiff.mp s.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩)⟩⟩
  let activeSquares (x:Model) (hx:x∈neighborhood) : (∑ s:↥participants,(amps s.val x)^2)=1 := by
    rw [Finset.sum_coe_sort participants (fun s=>(amps s x)^2)]
    calc
      _ = ∑ s:↥sites,(amps s x)^2 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s hs no
        let j : ↥off := ⟨s,Finset.mem_sdiff.mpr ⟨hs,no⟩⟩
        have outsideAt := (mem_iInter.mp hx.2.2 j).2
        have zero : part s (par x)=0 := by
          by_contra h
          exact outsideAt (subset_tsupport _ h)
        simp only [amps,zero,zero_div,zero_pow (by decide : (2:ℕ)≠0)]
      _ = 1 := partition x hx.1
  let total := fun (C:↥participants→ℝ) (x:Model) =>
    ∑ s:↥participants,∑ t,(rows s).intensity (C s) x t • (rows s).column x t
  let full : ∀ C:↥participants→ℝ,ContDiffOn ℝ ∞ (total C) neighborhood ∧
      ∀ x∈neighborhood,∀ v∈(upd.row x).ker,total C x v=upd.forcing x v := by
    intro C
    refine ⟨?_,?_⟩
    · apply ContDiffOn.sum
      intro s _
      apply ContDiffOn.sum
      intro t _
      exact (((rows s).intensity_smooth (C s) t).mono (subWindow s)).smul
        (((rows s).column_smooth t).mono (subWindow s))
    · intro x hx v hv
      calc
        total C x v = ∑ s:↥participants,(∑ t,(rows s).intensity (C s) x t • (rows s).column x t) v := by
          rw [total,ContinuousLinearMap.sum_apply]
        _ = ∑ s:↥participants,(amps s.val x)^2*upd.forcing x v :=
          Finset.sum_congr rfl (fun s _=>(rows s).reading x (subWindow s hx) (C s) v hv)
        _ = upd.forcing x v := by rw [←Finset.sum_mul,activeSquares x hx,one_mul]
  let correction (C:↥participants→ℝ) (x:Model) (hx:x∈neighborhood) (q:S) :
      metricRowCoefficient (upd.metric x) (upd.row x) (upd.forcing x-total C x) (upd.row x q)+
        total C x q=upd.forcing x q := by
    let rem := upd.forcing x-total C x
    have zero (v:S) (hv:v∈(upd.row x).ker) : rem v=0 := by
      change upd.forcing x v-total C x v=0
      rw [(full C).2 x hx v hv,sub_self]
    have atX := onD hx.1.1
    have read := metricRowCoefficient_comp (upd.metric x) (upd.positive x atX) (upd.row x)
      (upd.onto x atX) rem zero
    have atQ := congrArg (fun F:StrongDual ℝ S=>F q) read
    change metricRowCoefficient (upd.metric x) (upd.row x) rem (upd.row x q)=upd.forcing x q-total C x q at atQ
    exact (eq_sub_iff_add_eq.mp atQ)
  let commonPositive : ∃ C₀>0,∃ B:Set Model,IsOpen B ∧ y∈B ∧ B⊆neighborhood ∧ ∀ C≥C₀,
      (∀ s:↥participants,∀ t,∀ x∈B,1<(rows s).intensity C x t) ∧
      (∀ s:↥participants,∀ t,ContDiffOn ℝ ∞ (fun x=>Real.sqrt ((rows s).intensity C x t)) B) ∧
      (∀ K:Set Model,IsCompact K → K⊆B → ∀ J:ℕ,∃ P≥0,∀ s:↥participants,∀ t k,k≤J →
        ∀ x∈K,‖iteratedFDeriv ℝ k (fun z=>(rows s).intensity C z t) x‖≤P) ∧
      ∀ x∈B,∀ v∈(upd.row x).ker,
        (∑ s:↥participants,∑ t,(Real.sqrt ((rows s).intensity C x t))^2 • (rows s).column x t) v=upd.forcing x v := by
    let threshold := fun s:↥participants => (rows s).positive.choose
    let localRoom := fun s:↥participants => (rows s).positive.choose_spec.2
    let C₀ := 1+∑ s:↥participants,threshold s
    have pc (s:↥participants) : 0<threshold s := (rows s).positive.choose_spec.1
    have nn : 0≤∑ s:↥participants,threshold s := Finset.sum_nonneg (fun s _=>(pc s).le)
    have below (s:↥participants) : threshold s≤C₀ :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=threshold) (fun i _=>(pc i).le) (Finset.mem_univ s)).trans
        (le_add_of_nonneg_left zero_le_one)
    let B := neighborhood∩(⋂ s:↥participants,(localRoom s).choose)
    have sub (s:↥participants) : B⊆(localRoom s).choose := fun _ h=>mem_iInter.mp h.2 s
    have opB : IsOpen B := opened.inter (isOpen_iInter_of_finite fun s=>(localRoom s).choose_spec.1)
    refine ⟨C₀,add_pos_of_pos_of_nonneg zero_lt_one nn,B,opB,
      ⟨centerIn,mem_iInter.mpr fun s=>(localRoom s).choose_spec.2.1⟩,inter_subset_left,?_⟩
    intro C hC
    let spent := fun s:↥participants => (localRoom s).choose_spec.2.2.2 C ((below s).trans hC)
    have pos (s:↥participants) (t:↥(tags s.val)) (x:Model) (hx:x∈B) :
        1<(rows s).intensity C x t := (spent s).1 x (sub s hx) t
    refine ⟨pos,?_,?_,?_⟩
    · intro s t x hx
      have base := (rows s).intensity_smooth C t
      exact ((Real.contDiffAt_sqrt (zero_lt_one.trans (pos s t x hx)).ne').comp x
        (base.contDiffAt ((rows s).opened.mem_nhds (subWindow s hx.1)))).contDiffWithinAt
    · intro K compactK inK J
      choose P nonneg price using fun s:↥participants=>(spent s).2 K compactK (inK.trans (sub s)) J
      exact ⟨∑ s,P s,Finset.sum_nonneg (fun s _=>nonneg s),fun s t k hk x hx=>
        (price s t k hk x hx).trans (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ s))⟩
    · intro x hx v hv
      have sq (s:↥participants) (t:↥(tags s.val)) :
          (Real.sqrt ((rows s).intensity C x t))^2=(rows s).intensity C x t :=
        Real.sq_sqrt (zero_lt_one.trans (pos s t x hx)).le
      simp_rw [sq]
      exact (full (fun _=>C)).2 x hx.1 v hv
  let amount : (∑ s:↥participants,(tags s.val).card)≤∑ s:↥sites,(tags s).card := by
    rw [Finset.sum_coe_sort participants (fun s=>(tags s).card)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  let original := And.intro initial.2.1 (And.intro initial.2.2.1
    (And.intro initial.2.2.2.1 initial.2.2.2.2.1))
  let supported := And.intro fund (And.intro opened (And.intro centerIn (And.intro subWindow
    (And.intro activeSquares (And.intro full correction)))))
  let aggregate := And.intro initial.1 (And.intro original (And.intro amount (And.intro supported commonPositive)))
  let positions := fun (regular : ∀ z ∈ V, ContDiffAt ℝ 2 (F₀ ∘ (ep.symm : Model → M)) z)
      (C : ↥participants → ℝ) =>
    let pos := native_spatial_remainder_normal_position upd neighborhood opened
      (fun _ hx => onD hx.1.1) (total C) (full C).1 (correction C)
    And.intro pos.1 (And.intro pos.2.1 (And.intro pos.2.2.1 (And.intro pos.2.2.2.1
      (fun x (hx : x ∈ neighborhood) => pos.2.2.2.2 x hx (regular x hx.1.1)))))
  let srcBody (s:↥participants) (t:↥(tags s.val)) :=
    let lab := labelAt t.val.val false
    L i₀ 1 lab.val.val (cells (addr false) lab).d
  let Source := fun s:↥participants => Σ t:↥(tags s.val),↥(srcBody s t)
  let covers := fun (x:Model) (hx:x∈neighborhood) =>
    let atSite (s:↥participants) :=
      let spatial := (fund s).2.2.1
      let same := (fund s).2.2.2.2.2.choose_spec.1
      let here : x∈spatial.choose := same ▸ subWindow s hx
      spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2 x here
    let tagged := fun s:↥participants => (atSite s).choose_spec.2.2
    let Q (s:↥participants) : PhysicalMeanMenu upd x (onD hx.1.1) (Source s) := (tagged s).choose
    let label := fun s:↥participants => (tagged s).choose_spec.2.2.2.choose
    let signed (s:↥participants) : (Q s).Signed := (tagged s).choose_spec.2.2.2.choose_spec.2.2.2.2.1
    let col (s:↥participants) (j:Fin (Q s).count) : (Q s).column j=(rows s).column x (label s j) := by
      rw [(fund s).2.2.2.2.2.choose_spec.2.1]
      exact ((tagged s).choose_spec.2.2.2.choose_spec.2.2.2.1 j).trans ((atSite s).choose_spec.1 _).symm
    let weight (s:↥participants) (b:ℝ) (j:Fin (Q s).count) :
        (Q s).intensity b (amps s.val x) (upd.forcing x) j=(rows s).intensity b x (label s j) := by
      rw [(fund s).2.2.2.2.2.choose_spec.2.2]
      let here : x∈(fund s).2.2.1.choose := (fund s).2.2.2.2.2.choose_spec.1 ▸ subWindow s hx
      exact ((fund s).2.2.2.2.1.2 x here b).1 j
    let count : (∑ s:↥participants,(Q s).count)=∑ s:↥participants,(tags s.val).card := by
      apply Finset.sum_congr rfl
      intro s _
      exact (tagged s).choose_spec.1.trans (Fintype.card_coe _)
    let labels : ∀ s:↥participants,∃ e:Fin (Q s).count ≃ ↥(tags s.val),
        (∀ j,(Q s).column j=(rows s).column x (e j)) ∧
        ∀ b j,(Q s).intensity b (amps s.val x) (upd.forcing x) j=(rows s).intensity b x (e j) :=
      fun s=>⟨label s,col s,weight s⟩
    let cover := fun gate:↥participants→ℝ => native_supported_mean_cover upd (onD hx.1.1) Q signed
      (fun s=>amps s.val x) gate (activeSquares x hx)
    let same := fun (gate:↥participants→ℝ) (order:ℕ) (C:ℝ) =>
      show (cover gate).choose.leading ((cover gate).choose.selected order C (upd.forcing x))=
        total (fun s=>if order=0 then C*(gate s)^2 else 0) x from by
        rw [((cover gate).choose_spec.2.choose_spec.2 order C (upd.forcing x)).1]
        apply Finset.sum_congr rfl
        intro s _
        let b := if order=0 then C*(gate s)^2 else 0
        calc
          (Q s).fullMean ((Q s).intensity b (amps s.val x) (upd.forcing x)) =
              ∑ j,(rows s).intensity b x (label s j) • (rows s).column x (label s j) := by
                change (∑ j:Fin (Q s).count,(Q s).intensity b (amps s.val x) (upd.forcing x) j • (Q s).column j)=_
                apply Finset.sum_congr rfl
                intro j _
                rw [weight s b j,col s j]
          _ = _ := (label s).sum_comp (fun t=>(rows s).intensity b x t • (rows s).column x t)
    let size (gate:↥participants→ℝ) :
        (∑ i,((cover gate).choose.menu i).count)=∑ s:↥participants,(tags s.val).card := by
      let index := (cover gate).choose_spec.2.choose
      calc
        _ = ∑ i,(Q (index i)).count := Finset.sum_congr rfl
          (fun i _=>((cover gate).choose_spec.2.choose_spec.1 i).2.2.2.2.choose)
        _ = _ := (index.sum_comp (fun s=>(Q s).count)).trans count
    let positive (inside:x∈commonPositive.choose_spec.2.choose) (C:ℝ) (paid:commonPositive.choose≤C) :
        ∀ i j,1<(cover (fun _=>1)).choose.selected 0 C (upd.forcing x) i j := by
      let A := (cover (fun _=>1)).choose
      let index := (cover (fun _=>1)).choose_spec.2.choose
      intro i j
      let site := (cover (fun _=>1)).choose_spec.2.choose_spec.1 i
      let slots := site.2.2.2.2
      let k := Fin.cast slots.choose j
      have hit := ((slots.choose_spec j).2.2.2.2 C (amps (index i).val x) (upd.forcing x)).trans
        (weight (index i) C k)
      change 1<(A.menu i).intensity (if (0:ℕ)=0 then C*(A.guard i)^2 else 0) (A.mask i) (upd.forcing x) j
      rw [if_pos rfl,site.2.1,one_pow,mul_one,site.1,hit]
      exact (commonPositive.choose_spec.2.choose_spec.2.2.2 C paid).1 (index i) (label (index i) k) x inside
    And.intro count (And.intro labels (And.intro (fun gate=>And.intro (cover gate)
      (And.intro (size gate) (same gate))) positive))
  let coreRoom := commonPositive.choose_spec.2
  let radial := Metric.isOpen_iff.mp coreRoom.choose_spec.1 y coreRoom.choose_spec.2.1
  let radius := radial.choose/2
  let positiveRadius : 0<radius := half_pos radial.choose_spec.1
  let K₀ := Metric.closedBall y radius
  let buffered : K₀⊆coreRoom.choose :=
    (Metric.closedBall_subset_ball (half_lt_self radial.choose_spec.1)).trans radial.choose_spec.2
  let inW : K₀⊆neighborhood := buffered.trans coreRoom.choose_spec.2.2.1
  let cutoff := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (Metric.closedBall (0:Model) 1) (Metric.ball 0 2) (isCompact_closedBall _ _) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num : (1:ℝ)<2)))
  let materials := fun (s:↥participants) (t:↥(tags s.val)) =>
    (elected s).1.1.2 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s))
      cutoff.cutoff cutoff.smooth cutoff.compact t
  let damping := fun (s:↥participants) (t:↥(tags s.val)) => (materials s t).1.choose_spec.choose.dampingFloor
  let positiveDamping (s:↥participants) (t:↥(tags s.val)) : 0<damping s t := (materials s t).1.choose_spec.choose.positive
  let cost := fun s:↥participants => ∑ t:↥(tags s.val),(damping s t)⁻¹
  let costNonneg (s:↥participants) : 0≤cost s := Finset.sum_nonneg (fun t _=>(inv_pos.mpr (positiveDamping s t)).le)
  let price := 1+∑ s:↥participants,cost s
  let floor := price⁻¹
  let floorPos : 0<floor := inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun s _=>costNonneg s)))
  let below (s:↥participants) (t:↥(tags s.val)) : floor≤damping s t := by
    have slotBound : (damping s t)⁻¹≤cost s := Finset.single_le_sum
      (s:=Finset.univ) (f:=fun t=>(damping s t)⁻¹) (fun t _=>(inv_pos.mpr (positiveDamping s t)).le) (Finset.mem_univ t)
    have budget : (damping s t)⁻¹≤price := (slotBound.trans (Finset.single_le_sum
      (s:=Finset.univ) (f:=cost) (fun s _=>costNonneg s) (Finset.mem_univ s))).trans (le_add_of_nonneg_left zero_le_one)
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (positiveDamping s t)) budget
  let common := fun (s:↥participants) (t:↥(tags s.val)) (x:Model) (hx:x∈K₀)
      (θ:NativeMarkSource 96 (cells (addr false) (labelAt t.val.val false)).d) (ht:θ∈srcBody s t) (d:ℝ) (hd:d∈Icc (0:ℝ) 1) (v:Model) =>
    (mul_le_mul_of_nonneg_right (below s t) (sq_nonneg ‖v‖)).trans ((materials s t).2.2.1 x hx θ ht d hd v)
  let buffer := And.intro positiveRadius (And.intro buffered (And.intro cutoff.compact
    (And.intro cutoff.smooth (fun x (hx:x∈Metric.closedBall (0:Model) 1)=>cutoff.plateau (cutoff.includes hx)))))
  let ground := And.intro buffer (And.intro materials (And.intro floorPos common))
  let tube := Classical.choice (exists_gaussianSourceTube K₀ (tsupport cutoff.cutoff) coreRoom.choose
    (isCompact_closedBall _ _) cutoff.compact coreRoom.choose_spec.1 buffered)
  let inside : coreRoom.choose⊆ep.target := fun _ hx=>upd.inside (onD (coreRoom.choose_spec.2.2.1 hx).1.1)
  let source := fun (s:↥participants) (t:↥(tags s.val)) =>
    (elected s).1.2 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s)) cutoff.cutoff cutoff.smooth
      cutoff.compact (fun u hu=>cutoff.plateau (cutoff.includes (by simpa only [mem_closedBall,dist_zero_right] using hu.le))) t
  let actual := fun (maximal:ep∈maximalAtlas IM ∞ M) =>
    let place := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap)
        (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) =>
      (source s t).2 coreRoom.choose inside tube maximal x hx d ρ hr small θ
    let sourceLaw (s:↥participants) (t:↥(tags s.val)) :=
      let lab := labelAt t.val.val false
      μ i₀ 1 lab.val.val (cells (addr false) lab).d
    let column := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap)
        (s:↥participants) (t:↥(tags s.val)) =>
      let raw := (source s t).1
      let P := raw.choose
      let j : Fin P.size := ⟨0,by simpa only [raw.choose_spec.1] using (one_pos : 0<(1:ℕ))⟩
      let sites := fun θ:↥(srcBody s t) => (place x hx d ρ hr small s t θ).choose
      show (∫ θ:↥(srcBody s t),let m := P.mark θ (d,x)
        (nativeGaussianMass m.damping*(1/2:ℝ)*(‖m.realCoeff j‖^2+‖m.imagCoeff j‖^2)) •
          mixedStressCovector upd.stress (sites θ).covector (sites θ).covector
            ∂compactMaterialHaar (srcBody s t) (sourceLaw s t))=(rows s).column x t from by
        apply Eq.trans ?_ ((materials s t).2.1 x hx (d:ℝ))
        apply integral_congr_ae
        apply ae_of_all
        intro θ
        let eq := raw.choose_spec.2.2.2 x hx θ (d:ℝ)
        have cov := (place x hx d ρ hr small s t θ).choose_spec.2.2.2.1
        rw [cov,eq.2.2.1,eq.2.2.2.1,(eq.2.2.2.2.2 j).1,(eq.2.2.2.2.2 j).2]
    let family := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap) =>
      let Ω := Σ s:↥participants,Σ t:↥(tags s.val),↥(srcBody s t)
      let sites := fun θ:Ω=>(place x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose
      show ∃ F:GlobalSamplingPrimary Ω n M,∀ θ,
          F.realPosition θ=(sites θ).realPosition ∧ F.imagPosition θ=(sites θ).imagPosition ∧
            tsupport (F.realPosition θ)⊆ep.symm '' coreRoom.choose ∧ tsupport (F.imagPosition θ)⊆ep.symm '' coreRoom.choose from by
        refine ⟨fixedGaussianPrimary sites,?_⟩
        intro θ
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,re,im,_,_⟩ :=
          (place x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose_spec
        exact ⟨rfl,rfl,re,im⟩
    let schedule := fun (ν:ℝ) (nonneg:0≤ν) (short:ν<1) =>
      let positive : ∀ᶠ d in 𝓝[>] (0:ℝ),d^ν≠0 := by
        filter_upwards [self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ)] with d hd
        exact (Real.rpow_pos_of_pos hd ν).ne'
      let available := exists_gaussian_radius_width tube.cap tube.positive (gaussian_power_effective_radius short) positive
      let cap := min 1 available.choose
      let uniform := fun (d:ℝ) (hd:d∈Ioc 0 cap) =>
        let p : {b:ℝ // 0<b} := ⟨d,hd.1⟩
        let scale := available.choose_spec.2 d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
        let bounded : d∈Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2.trans (min_le_left _ _)⟩
        let hρ : d^ν∈Icc (0:ℝ) 1 := ⟨(Real.rpow_pos_of_pos hd.1 ν).le,Real.rpow_le_one hd.1.le bounded.2 nonneg⟩
        let original := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) =>
          And.intro (place x hx p (d^ν) scale.1 scale.2 s t θ)
            (fun (J:ℕ) (Y:Set Model)=>(materials s t).2.2.2 x hx θ.val θ.property d bounded J (d^ν) hρ Y)
        And.intro hρ (And.intro scale.2 original)
      And.intro (lt_min zero_lt_one available.choose_spec.1) uniform
    let profileCost := fun (J:ℕ) (s:↥participants) (t:↥(tags s.val)) =>
      (materials s t).1.choose_spec.choose.positionPrice (J+1)
    let price := fun J:ℕ => ∑ s:↥participants,∑ t:↥(tags s.val),profileCost J s t
    let bound (J:ℕ) (s:↥participants) (t:↥(tags s.val)) : profileCost J s t≤price J :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=profileCost J s) (fun _ _=>zero_le _) (Finset.mem_univ t)).trans
        (Finset.single_le_sum (s:=Finset.univ) (f:=fun s=>∑ t:↥(tags s.val),profileCost J s t)
          (fun _ _=>zero_le _) (Finset.mem_univ s))
    let sampled := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1)
        (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1) (small:|(d:ℝ)/ρ|≤tube.cap)
        (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) (J:ℕ) =>
      let raw := (source s t).1
      let P := raw.choose
      let T₀ := (materials s t).1.choose_spec.choose
      let ground := (materials s t).1.choose_spec.choose_spec
      let m := P.mark θ (d,x)
      let paid := raw.choose_spec.2.2.2 x hx θ (d:ℝ)
      let receipt := place x hx d ρ positive.ne' small s t θ
      let S := receipt.choose
      let real := receipt.choose_spec.2.2.2.2.2.2.1
      let imag := receipt.choose_spec.2.2.2.2.2.2.2.1
      let shape := fun im:Bool=>native_single_ground_profile (p:=m) raw.choose_spec.1 P.coordinate T₀.coordinate
        P.grade T₀.grade P.multi T₀.powers (raw.choose_spec.2.1.trans ground.2.1.symm)
        raw.choose_spec.2.2.1 ground.2.2.1 paid.2.2.2.1 paid.2.2.2.2.1 paid.2.2.2.2.2 im ρ
      let multiply := fun (f:Model→CriticalEmbedding.E (criticalDim n)) (u:Model)=>GaussianPrimary.envelope u • f u
      let re := (congrArg multiply real).trans (shape false)
      let im := (congrArg multiply imag).trans (shape true)
      let jets := (materials s t).2.2.2 x hx θ.val θ.property (d:ℝ) ⟨d.property.le,short⟩ (J+1) ρ ⟨positive.le,unit⟩
        (GaussianPrimary.offset S.center S.width '' S.footprint)
      let output := native_sampled_fixed_source S J (profileCost J s t)
        (by rw [re]; exact jets.2 true false) (by rw [im]; exact jets.2 true true)
      let cost : output.choose.profile≤price J := output.choose_spec.2.2.2.1.le.trans (bound J s t)
      And.intro output cost
    let power := fun (ν:ℝ) (hν:0≤ν) (short:ν<1) =>
      let original := schedule ν hν short
      let realized := fun (d:ℝ) hd =>
        let reached := original.2 d hd
        let p : {b:ℝ // 0<b} := ⟨d,hd.1⟩
        let small : d≤1 := hd.2.trans (min_le_left _ _)
        fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) (θ:↥(srcBody s t)) (J:ℕ) =>
          sampled x hx p small (d^ν) (Real.rpow_pos_of_pos hd.1 ν) reached.1.2 reached.2.1 s t θ J
      And.intro original.1 realized
    let tables := And.intro bound (And.intro sampled power)
    let Tag := Σ s:↥sites,↥(tags s)
    let cellAt := fun k:Tag=>cells (addr false) (labelAt k.2.val.val false)
    let feeAt := fun k:Tag=>(cellAt k).constant/a*(4*(2*((cellAt k).cutoff:ℝ)+3))
    let bodyAt := fun k:Tag=>L i₀ 1 (labelAt k.2.val.val false).val.val (cellAt k).d
    let sourceAt := fun k:Tag=>μ i₀ 1 (labelAt k.2.val.val false).val.val (cellAt k).d
    let amountAt := fun k:Tag=>(sourceAt k (bodyAt k)).toReal
    let positiveMass (k:Tag) : 0<amountAt k := by
      letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
      exact ENNReal.toReal_pos (mass _ _ _ _).ne' ((compactBody _ _ _ _).measure_lt_top).ne
    let nonnegative (k:Tag) : 0≤feeAt k := mul_nonneg
      (div_nonneg (facts.guards (addr false) (labelAt k.2.val.val false)).2.2.2.le ha.le) (by positivity)
    let electedFloor := native_finite_ground_spectral_floor amountAt feeAt positiveMass nonnegative
    let ε := electedFloor.choose
    let event := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) =>
      (elected s).2.1 x (subWindow s (inW hx)) t
    let nodes := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val)) =>
      let k : Tag := ⟨s.val,t⟩
      let ν := compactMaterialHaar (bodyAt k) (sourceAt k)
      letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
      let marginal : ν univ=sourceAt k (bodyAt k) := by
        have h := congrArg (fun law:Measure (NativeMarkSource 96 (cellAt k).d)=>law univ)
          (compactMaterialHaar_spec (bodyAt k) (sourceAt k) (compactBody _ _ _ _)).2
        simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using h
      let pos : 0<ν univ := by rw [marginal]; exact mass _ _ _ _
      let data := event x hx s t
      let whole := data.1.2 univ pos
      let fits : ε≤min 1 ((ν univ).toReal/(2*(feeAt k+1))) := by
        rw [marginal]
        exact electedFloor.choose_spec.2.2 k
      let point := whole.2.2 ε electedFloor.choose_spec.1 fits
      let θ := point.choose
      let real := fun (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1) (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1)
          (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ) => sampled x hx d short ρ positive unit small s t θ J
      And.intro data.1 (And.intro point (And.intro (data.2 θ) real))
    let spectral := And.intro electedFloor.choose_spec.1 (And.intro electedFloor.choose_spec.2.1 nodes)
    let Active := Σ s:↥participants,↥(tags s.val)
    let m := Fintype.card Active
    let name : Fin m ≃ Active := (Fintype.equivFin Active).symm
    let count : m≤∑ s:↥sites,(tags s).card := by
      simpa only [m,Active,Fintype.card_sigma,Fintype.card_coe] using amount
    let magnitude := fun (C:ℝ) (k:Active)=> (isCompact_closedBall y radius).exists_bound_of_continuousOn
      (((rows k.1).intensity_smooth C k.2).continuousOn.mono (inW.trans (subWindow k.1)))
    let frequency := fun k:Active=>
      let T₀ := (materials k.1 k.2).1.choose_spec.choose
      T₀.compactParameters.exists_bound_of_continuousOn T₀.smoothMark.frequency.continuous.continuousOn
    let key := fun i:Fin m=>(⟨(name i).1.val,(name i).2⟩:Tag)
    let Ω₀ := fun i:Fin m=>↥(bodyAt (key i))
    let marginal := fun i:Fin m=>compactMaterialHaar (bodyAt (key i)) (sourceAt (key i))
    let massOf (i:Fin m) : marginal i univ=ENNReal.ofReal (amountAt (key i)) := by
      let k := key i
      letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
      have h := congrArg (fun μ₀:Measure (NativeMarkSource 96 (cellAt k).d)=>μ₀ univ)
        (compactMaterialHaar_spec (bodyAt k) (sourceAt k) (compactBody _ _ _ _)).2
      have hm : marginal i univ=sourceAt k (bodyAt k) := by
        simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using h
      exact hm.trans (ENNReal.ofReal_toReal ((compactBody _ _ _ _).measure_lt_top).ne).symm
    let rate := fun (upper:Fin m→ℝ) (J:ℕ) (i:Fin m)=>
      Real.sqrt (amountAt (key i))*Real.sqrt (upper i)*
        (profileCost J (name i).1 (name i).2:ℝ)*(1+(2:ℝ)^J*max 0 (frequency (name i)).choose)
    let withWeights := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1)
        (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1) (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ)
        (intensity upper:Fin m→ℝ) (bright:∀ i,0 < intensity i) (capped:∀ i,intensity i≤upper i) =>
      let Ω := Σ s:↥participants,Σ t:↥(tags s.val),↥(srcBody s t)
      let atTag := fun i:Fin m => nodes x hx (name i).1 (name i).2
      let pick : Fin m→Ω := fun i=>⟨(name i).1,(name i).2,(atTag i).2.1.choose⟩
      let origin := family x hx d ρ positive.ne' small
      let G := origin.choose.select pick
      let made := fun i:Fin m => place x hx d ρ positive.ne' small (pick i).1 (pick i).2.1 (pick i).2.2
      let site := fun i:Fin m=>(made i).choose
      let original : ∀ i,G.realPosition i=(site i).realPosition ∧ G.imagPosition i=(site i).imagPosition :=
        fun i=>⟨(origin.choose_spec (pick i)).1,(origin.choose_spec (pick i)).2.1⟩
      let receipt := fun i:Fin m => (atTag i).2.2.2 d short ρ positive unit small J
      let raw := fun i:Fin m=>(receipt i).1.choose
      let thin (i:Fin m) : ((raw i).spatial:ℝ)≤1 := by
        rw [(receipt i).1.choose_spec.2.1,(made i).choose_spec.2.2.1]
        exact short
      let cap (i:Fin m) : Real.sqrt (amountAt (key i))*Real.sqrt (intensity i)*((raw i).profile:ℝ)*
          (1+(2:ℝ)^J*‖(raw i).frequency‖)≤rate upper J i := by
        let k := name i
        have freq : ‖(raw i).frequency‖≤max 0 (frequency k).choose := by
          let θ := (pick i).2.2
          have parameter := (materials k.1 k.2).1.choose_spec.choose_spec.2.2.2.2.1
            x hx θ.val θ.property (d:ℝ) (show (d:ℝ)∈Icc (0:ℝ) 1 from ⟨d.property.le,short⟩)
          rw [(receipt i).1.choose_spec.2.2.1,(made i).choose_spec.2.2.2.1,
            ((source k.1 k.2).1.choose_spec.2.2.2 x hx θ (d:ℝ)).2.2.1]
          exact ((frequency k).choose_spec _ parameter).trans (le_max_right _ _)
        have profile : (raw i).profile=profileCost J k.1 k.2 := (receipt i).1.choose_spec.2.2.2.1
        rw [profile]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (capped i)) (Real.sqrt_nonneg _)) (profileCost J k.1 k.2).property)
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left freq (by positivity)))
          (by positivity) (by positivity)
      let velocities := native_selected_ground_velocity G site original Ω₀ marginal (fun i=>amountAt (key i)) intensity massOf
        (fun i=>positiveMass (key i)) bright J raw thin (rate upper J) cap
      let physical := fun i:Fin m=>And.intro (atTag i).2.1.choose_spec.2 (atTag i).2.2.1
      And.intro physical velocities
    let integer := fun (x:Model) (hx:x∈K₀) (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1)
        (ρ:ℝ) (positive:0<ρ) (unit:ρ≤1) (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ)
        (C:ℝ) (enough:commonPositive.choose≤C) =>
      let intensity := fun i:Fin m=>(rows (name i).1).intensity C x (name i).2
      let bright (i:Fin m) : 0 < intensity i :=
        zero_lt_one.trans ((commonPositive.choose_spec.2.choose_spec.2.2.2 C enough).1
          (name i).1 (name i).2 x (buffered hx))
      let upper := fun i:Fin m=>max 0 (magnitude C (name i)).choose
      let capped (i:Fin m) : intensity i≤upper i :=
        ((le_abs_self (intensity i)).trans (by simpa only [Real.norm_eq_abs] using (magnitude C (name i)).choose_spec x hx)).trans (le_max_right _ _)
      withWeights x hx d short ρ positive unit small J intensity upper bright capped
    let native := And.intro count integer
    let funding := fun (s:↥participants) (t:↥(tags s.val)) =>
      (elected s).2.2.1 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s)) t
    let radial := fun (s:↥participants) (t:↥(tags s.val))=>(funding s t).1
    let sectionPrice := fun (s:↥participants) (t:↥(tags s.val))=>(funding s t).2
    let lawAt := fun (s:↥participants) (t:↥(tags s.val))=>compactMaterialHaar (srcBody s t) (sourceLaw s t)
    let magnitude0 := fun (C:ℝ) (s:↥participants) (t:↥(tags s.val))=>
      max 0 (magnitude C (⟨s,t⟩:Active)).choose
    let slotPrice := fun (C:ℝ) (s:↥participants) (t:↥(tags s.val))=>
      magnitude0 C s t*((2*(radial s t).choose_spec.2.choose)*(lawAt s t).real univ)
    let totalPrice := fun C=>∑ s:↥participants,∑ t:↥(tags s.val),slotPrice C s t
    let sampledMean := fun (C:ℝ) (x:Model) (hx:x∈K₀) =>
      let sample := fun (s:↥participants) (t:↥(tags s.val))=>
        (lawAt s t).real univ • (radial s t).choose x (nodes x hx s t).2.1.choose
      let selected := ∑ s:↥participants,∑ t:↥(tags s.val),(rows s).intensity C x t • sample s t
      let bounded (s:↥participants) (t:↥(tags s.val)) :
          ‖(rows s).intensity C x t • (sample s t-(rows s).column x t)‖≤a*slotPrice C s t := by
        have weight : |(rows s).intensity C x t|≤magnitude0 C s t := by
          apply le_trans _ (le_max_right _ _)
          simpa only [Real.norm_eq_abs] using (magnitude C (⟨s,t⟩:Active)).choose_spec x hx
        have margin := (radial s t).choose_spec.2.choose_spec.2.2 x hx (nodes x hx s t).2.1.choose
        rw [norm_smul,Real.norm_eq_abs]
        calc
          _ ≤ magnitude0 C s t*((2*(radial s t).choose_spec.2.choose*a)*(lawAt s t).real univ) :=
            mul_le_mul weight margin (norm_nonneg _) (le_max_left _ _)
          _ = _ := by dsimp only [slotPrice]; ring
      let error : ‖selected-total (fun _=>C) x‖≤a*totalPrice C := by
        have accord : selected-total (fun _=>C) x=
            ∑ s:↥participants,∑ t:↥(tags s.val),(rows s).intensity C x t • (sample s t-(rows s).column x t) := by
          simp only [smul_sub,Finset.sum_sub_distrib,selected,total]
        rw [accord]
        calc
          _ ≤ ∑ s:↥participants,‖∑ t:↥(tags s.val),(rows s).intensity C x t • (sample s t-(rows s).column x t)‖ := norm_sum_le _ _
          _ ≤ ∑ s:↥participants,∑ t:↥(tags s.val),a*slotPrice C s t := by
            apply Finset.sum_le_sum
            intro s _
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _=>bounded s t))
          _ = a*totalPrice C := by simp only [totalPrice,Finset.mul_sum]
      let kernel (v:S) (hv:v∈(upd.row x).ker) :
          |selected v-upd.forcing x v|≤(a*totalPrice C)*‖v‖ := by
        rw [←(full (fun _=>C)).2 x (inW hx) v hv]
        change ‖(selected-total (fun _=>C) x) v‖≤_
        exact ((selected-total (fun _=>C) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right error (norm_nonneg _))
      And.intro error kernel
    let centerRaw := fun (s:↥participants) (t:↥(tags s.val))=>
      let receipt := earlyRaw s.val t
      let member := receipt.1.choose_spec.2.1
        (show par y∈pad∩tsupport (part s.val) from
          ⟨interior_subset (ray.choose_spec.2.1 base),(Finset.mem_filter.mp s.property).2⟩)
      let k : Tag := ⟨s.val,t⟩
      let small : a≤(cellAt k).scale := har.trans
        ((tubes.windows (addr false) (labelAt t.val.val false)).2.2.1)
      let pick := (nodes y (Metric.mem_closedBall_self positiveRadius.le) s t).2.1.choose
      receipt.2.2 (par y) (interior_subset member) a ⟨ha.le,small⟩ pick
    let atSection := fun (x:Model) (hx:x∈K₀) (s:↥participants) (t:↥(tags s.val))=>
      let θ := (nodes x hx s t).2.1.choose
      let v := ((liftY x,(z t.val.val false).val.2),(test x,fderiv ℝ test x))
      (sectionPrice s t).choose_spec.2 v ⟨x,hx,rfl⟩ a ⟨ha.le,har⟩ θ.val θ.property
    let diagonal := And.intro (And.intro earlyRaw centerRaw)
      (And.intro (And.intro sectionPrice atSection) (And.intro radial sampledMean))
    let primarySlot : ↥participants := ⟨primary,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,subset_tsupport _ selected.choose_spec.ne'⟩⟩
    let pointRoom := Metric.ball y radius∩(V∩par ⁻¹' interior pad)
    let roomOpen : IsOpen pointRoom := Metric.isOpen_ball.inter (rawOn.continuousOn.isOpen_inter_preimage openV isOpen_interior)
    let atOrigin : y∈pointRoom := ⟨Metric.mem_ball_self positiveRadius,hy,ray.choose_spec.2.1 base⟩
    let exactNodes := fun (x:Model) (belongs:x∈pointRoom) =>
      let hx : x∈K₀ := Metric.ball_subset_closedBall belongs.1
      let hxD := onD belongs.2.1
      let fiber := (upd.row x).ker
      let coord := (stdOrthonormalBasis ℝ fiber).repr.toContinuousLinearEquiv
      let draw := fun (k:Active)=>(nodes x hx k.1 k.2).2.1.choose
      let pointColumn := fun (k:Active)=>(radial k.1 k.2).choose x (draw k)
      let H := fun (i:Fin m)=>amountAt (key i) • pointColumn (name i)
      let vector := fun (i:Fin m)=>coord (upd.projectMean x hxD (H i))
      let target := coord (upd.projectMean x hxD (upd.forcing x))
      let hit : par x∈tsupport (part primary) := subset_tsupport _ (inW hx).1.2.ne'
      let cover := (elected primarySlot).2.2.2 x (subWindow primarySlot (inW hx))
        (interior_subset belongs.2.2) hit
      let signs (u) (nu:u≠0) := show ∃ i,0 < inner ℝ (vector i) u from by
        obtain ⟨v,nonzero,tested⟩ := native_kernel_metric_test upd hxD coord u nu
        obtain ⟨t,observed⟩ := cover v nonzero
        let k : Active := ⟨primarySlot,t⟩
        let i := name.symm k
        have mark : 0<pointColumn k v := by
          change 0<(radial primarySlot t).choose x (draw k) v
          rw [(radial primarySlot t).choose_spec.1]
          exact observed (draw k)
        have actual : 0<H i v := by
          change 0<amountAt (key i)*pointColumn (name (name.symm k)) v
          rw [name.apply_symm_apply]
          exact mul_pos (positiveMass (key i)) mark
        have orth := metricKernelProjection_orthogonal (upd.metric x) (upd.row x) ((upd.metric x).symm (H i)) v.val v.property
        change upd.metric x ((upd.metric x).symm (H i)-(upd.projectMean x hxD (H i) : S)) v=0 at orth
        rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at orth
        exact ⟨i,actual.trans_eq ((sub_eq_zero.mp orth).trans
          ((tested (upd.projectMean x hxD (H i))).trans (real_inner_comm _ _)))⟩
      let first := (info.2.2 primary).2.2.1
      letI : Nonempty (Fin m) := ⟨name.symm ⟨primarySlot,⟨first.choose,first.choose_spec⟩⟩⟩
      let aim := target-∑ i,vector i
      let z₀ := matrixExponentialMomentInverse vector aim
      let weight := fun i=>1+Real.exp (inner ℝ (vector i) z₀)
      let solved := native_exact_positive_node_weights vector signs target
      let baseline := ∑ i,weight i
      let diag := ∑ i,weight i • H i
      let recovery : upd.projectMean x hxD (diag-upd.forcing x)=0 := by
        rw [map_sub]
        apply sub_eq_zero.mpr
        apply coord.injective
        simpa only [diag,map_sum,map_smul] using solved.2.1
      let reading (v:S) (hv:v∈fiber) : diag v=upd.forcing x v :=
        sub_eq_zero.mp (upd.annihilates_of_projectMean_zero x hxD _ recovery v hv)
      let completion (v:S) : metricRowCoefficient (upd.metric x) (upd.row x) (upd.forcing x-diag) (upd.row x v)+
          diag v=upd.forcing x v := by
        have zero (q:S) (hq:q∈fiber) : (upd.forcing x-diag) q=0 :=
          sub_eq_zero.mpr (reading q hq).symm
        let identity := metricRowCoefficient_comp (upd.metric x) (upd.positive x hxD) (upd.row x) (upd.onto x hxD) _ zero
        exact eq_sub_iff_add_eq.mp (congrArg (fun f:StrongDual ℝ S=>f v) identity)
      let prices := fun (d:{b:ℝ // 0<b}) (short:(d:ℝ)≤1) (ρ:ℝ) (pos:0<ρ) (unit:ρ≤1)
          (small:|(d:ℝ)/ρ|≤tube.cap) (J:ℕ) =>
        withWeights x hx d short ρ pos unit small J weight (fun _=>baseline)
          (fun i=>zero_lt_one.trans (solved.1 i)) solved.2.2
      And.intro signs (And.intro solved (And.intro reading (And.intro completion prices)))
    let exactTable := And.intro roomOpen (And.intro atOrigin exactNodes)
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (fun (s:↥participants) (t:↥(tags s.val))=>(source s t).1) (And.intro place (And.intro column (And.intro family schedule)))) tables) spectral) native) diagonal) exactTable
  And.intro (And.intro (And.intro (And.intro aggregate positions) covers) ground) actual


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
