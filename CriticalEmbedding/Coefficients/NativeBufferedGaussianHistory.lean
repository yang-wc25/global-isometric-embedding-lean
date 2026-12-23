import CriticalEmbedding.Coefficients.NativeBufferedGaussianData
import CriticalEmbedding.Coefficients.NativeGaussianOriginalDirections
import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativeSignedSchurElection
import CriticalEmbedding.Coefficients.NativeGaussianBufferedRooms
import CriticalEmbedding.Coefficients.NativeElectedRespondingGraph
import CriticalEmbedding.Coefficients.NativeGaussianReadTable

/-! A common original rotation for the prescribed-metric history, the signed phase, and finite Gaussian rooms. -/

noncomputable section
 set_option quotPrecheck false
 set_option synthInstance.maxSize 4096
 set_option maxRecDepth 8192
 set_option maxHeartbeats 1200000
 set_option synthInstance.maxHeartbeats 200000
 set_option backward.isDefEq.respectTransparency false
 set_option cleanup.letToHave false
 set_option linter.all false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private abbrev bufHistModelNorm : NormedAddCommGroup (SymmetricSquare Model) := sqNorm (V := Model)
private abbrev bufHistModelSpace : NormedSpace ℝ (SymmetricSquare Model) := inferInstance
private abbrev bufHistModelFinite : FiniteDimensional ℝ (SymmetricSquare Model) := inferInstance
end StressFiberNorms

attribute [local instance] bufHistModelNorm bufHistModelSpace bufHistModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse



local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation:max "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

local notation:max "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q


local notation:max "Stable" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y
local notation:max "Signed" B:arg imm:arg q:arg sign:arg y:arg => SignedGaussianDirection (b := b) (imm := imm) (radius := radius₁)
  (B := B) (q := q) (sign := sign) (ord := orderₚ) y
local notation:max "Rooms" B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg κ:arg cap:arg => FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code
  g orderₚ radius₁ B imm q p sign order r κ cap

attribute [local irreducible]
  OriginalFourRotation OriginalRegularSignedGroupRotation MaterialPairRegular
  OriginalGaussianNeighborhoodAt FiniteGaussianRooms movingUnitStressMarks
  NativePhysicalSprayAt

theorem RotatedRegularOriginalMean.buffered_gaussian_program
    (hn : 16320≤n) (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (cores supports : Site → Set M) (margin : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotations : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU origin
  let keep (p : Parameter) := Regular B p imm ∧ Rotation B p imm ∧
    (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p
  obtain ⟨R,openR,zeroR,every⟩ :=
    materialPairRegular_near «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
  have first (test : Parameter → Prop) (ht : ∀ᵐ p : Parameter,test p) :
      ∃ p∈U∩R,test p ∧ keep p := pick test ht (U∩R) (openU.inter openR) ⟨origin,zeroR⟩
  obtain ⟨q,hq,_,kept,persist⟩ := elect_persistent_material_point volume first ae
  have gonto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  obtain ⟨r,hr,simultaneous⟩ := OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both b «D» raw z m
    ρ sf θ d ds ε δ C code g hn (materialPulseInterval 4).2.1 radius₁ B spray imm q (every q hq.2)
      hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 gonto kept.1
  let passed (p : Parameter) := ∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable B imm q sign y
  have late : ∀ᵐ p : Parameter,p∈Metric.ball q r → passed p :=
    simultaneous.mono fun _ yes hp => yes (Metric.ball_subset_closedBall hp)
  obtain ⟨p,_,saved,gauss⟩ := PersistentMaterialPoint.choose_inside volume persist (Metric.ball q r)
    Metric.isOpen_ball (Metric.mem_ball_self hr) passed late
  obtain ⟨hp,test,groups,rotation,unit,reads⟩ := saved
  refine ⟨q,hq.1,p,hp.1,test,groups,rotation,unit,reads,every p hp.2,gauss,?_,?_⟩
  · intro y hy nz
    apply gaussian_directions_of_unit_election b g p _ y hy nz
    intro y' hy' atP sign hs
    exact OriginalGaussianNeighborhoodAt.to_point b (gauss y' hy' atP sign hs)
  · intro order
    exact finite_gaussian_rooms_both_signs b «D» raw z m ρ sf θ d ds ε δ C code g (materialPulseInterval 4).2.1
      radius₁ B spray imm q p hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 gonto
      groups order gauss

theorem NamedRegularSchurGraphFiber.with_buffered_gaussian_program (hn : 16320≤n)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (num : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedRegularSchurGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,margin,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,choose⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,margin,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,?_⟩
  intro δ hδ J opened mem
  obtain ⟨z,m,atJ,cand,main,mixed,four,select,initial,stalls⟩ := choose δ hδ J opened mem
  refine ⟨z,m,atJ,cand,main,mixed,four,?_,initial,stalls⟩
  intro upper positive
  obtain ⟨ε,hε,sol,geometry,rot,prices⟩ := select upper positive
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  have smooth (i) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i) :=
    (hf₀ i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  exact ⟨ε,hε,sol,geometry,RotatedRegularOriginalMean.buffered_gaussian_program b «D» raw z m ρ sf θ d ds ε δ C code
    seed g χ weight weak fields hn imm smooth prog.switch_smooth _ sw K O margin sites sol geometry rot,prices⟩

theorem RegularSchurGraphMaterialData.buffered_gaussian_material (hn : 16320≤n)
    {f : M → (ReferenceAmbient n)} {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)} {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RegularSchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    BufferedGaussianMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  unfold BufferedGaussianMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,choose⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,?_⟩
  intro region hreg
  exact NamedRegularSchurGraphFiber.with_buffered_gaussian_program (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)) («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
    (weight := w) (weak := weak) (fields := fields) hn imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank num region (choose region hreg)

theorem RespondingMaterialData.buffered_gaussian_material (large : physicalSchurThreshold≤n)
    {f : M → (ReferenceAmbient n)} (smooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    BufferedGaussianMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  have regular := RespondingMaterialData.with_regular_groups (g := g) (g₀ := g₀) (h₇ := h₇) (height := height)
    (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim) large smooth material
  exact RegularSchurGraphMaterialData.buffered_gaussian_material (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
    (dist := dist) (cb := cb) (db := db) (lim := lim) ((show 16320≤1000000000000 by decide).trans
      (physicalSchurThreshold_spec large).1) regular

open CriticalEmbedding.Reference Topology
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm
theorem elected_buffered_gaussian_graphs_for_original_metric (hn : max originalFourThreshold physicalSchurThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            BufferedGaussianMaterialData P inj g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  have four : originalFourThreshold≤n := (le_max_left _ _).trans hn
  have schur : physicalSchurThreshold≤n := (le_max_right _ _).trans hn
  obtain ⟨b₀,smooth,embed,s,spos,g₀,cb,db,reserve,half,margins,elect⟩ :=
    elected_graphs_for_original_metric four g U hU Nmin
  refine ⟨b₀,smooth,embed,s,spos,g₀,cb,db,reserve,half,margins,?_⟩
  intro lim exactGram contract
  obtain ⟨P,a,positive,small,sP,imm,close,diff,program⟩ := elect lim exactGram contract
  exact ⟨P,a,positive,small,sP,imm,close,diff,RespondingMaterialData.buffered_gaussian_material (g := g) (g₀ := g₀)
    (h₇ := h₇) (height := _) (s := s) (dist := _) (cb := cb) (db := db) (lim := lim) schur sP program⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
