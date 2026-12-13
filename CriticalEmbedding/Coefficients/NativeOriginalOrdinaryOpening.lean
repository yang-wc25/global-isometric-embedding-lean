import CriticalEmbedding.Coefficients.NativeMovingGroupSchur
import CriticalEmbedding.Coefficients.NativePencilOpening

/-! The corank-two opening of a continued signed group on the elected
original compression. The transverse coordinates stay inside the
original affine projective plane. The two right vectors and the
three prescribed left stresses are the ones at the elected high node. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
  CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver D.name
local notation "Sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z D.name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld D raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow D raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch D raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section Patch
variable {D raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P => (Label → Nrm (μ P.center.2).1.1)
local notation "Point" P => (ChartSpace×Velocities P)
local notation "BaseOp" P => (P.compression P.center)
local notation "ModelKer" P:arg => (BaseOp P).ker
local notation "Split" P => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (P.cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ s.1)
local notation "MC" => materialCompression D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation "AtMark" t:arg => sprayMark ord (μ t)



section Program

variable {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)}
  {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker}
  {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
  {F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
    (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation "W_at" w:arg => Forms b P (mark₀ w)
local notation "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}


local notation "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker)
local notation "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation "Native" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (w).1.1,(w).1.2) hx)

theorem MaterialKernelPatch.RawSignedProgram.rightPair_independent
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (j : G) :
    LinearIndependent ℝ (L.right j w) := by
  let A : Cov →ₗ[ℝ] (Fin (finrank ℝ P.domain) → ℝ) :=
    LinearMap.pi fun h => (P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h) (L.u j w)).toLinearMap
  let idx (i : Fin 2) : G×Fin 2 := (j,i)
  have inj : Injective idx := fun _ _ eq => congrArg Prod.snd eq
  have rows := (L.physical w hw).choose_spec
  have ind := rows.2.1.comp idx inj
  have same : L.weakValues w ∘ idx=A ∘ L.right j w := funext fun i => rows.2.2.1 (j,i)
  exact LinearIndependent.of_comp A (same ▸ ind)

/-- The full physical meaning of an ordinary opening of one specified
group and the two elected rows of left coefficients. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryOpeningAt (L : P.RawSignedProgram b q a ha imm F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let k := k₀ w
  let s := mark₀ w
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode w.1.1) k
  ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' u),
    (∀ i,(basis i:C'.ker)=e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))) ∧
    ∀ a₀ c₀ c₁ : Fin 96 → ℝ,LinearIndependent ℝ ![a₀,c₀] →
      ∃ (ψ : ℝ×ℝ → Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx),
        let ξ (y : ℝ×ℝ) := u+(ψ y:Cov)
        let left (y : ℝ×ℝ) (i : Fin 2) := nat ((RieszAt w hx).symm (l y i))
        let right (y : ℝ×ℝ) := (rightAt W' C' (ξ y)).map cot.toLinearMap
        (∀ t,ξ (0,t)=u ∧ r (0,t)=L.right j w) ∧
        (∀ t,(fun i => left (0,t) i)=![nat ((basis.equivFun.symm a₀ : leftAt W' C' u).val),
          nat ((basis.equivFun.symm (c₀+t • c₁) : leftAt W' C' u).val)]) ∧
        ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ ψ y ∧
          (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
          ξ y∈plane ∧ pivot.read (ξ y)=1 ∧ 0<sign*originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧
          (∀ i,cot (r y i)∈right y) ∧
          (∀ η,η∈right y ↔ ∀ t : K,originalPolarRow k.1 (cot (ξ y)) η t.val=0) ∧
          (∀ i η,originalPolarRow k.1 (cot (ξ y)) η (left y i).val=0) ∧
          Surjective (intrinsicTerminalSchur W' Tang C' (ξ y)) ∧
          (y.1≠0 → finrank ℝ (right y)=2)

/-- Reuse the actual high-node group, including both nominated right
directions and the entire identified basis of original left stresses. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (normal : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    L.ordinaryOpeningAt w hx j := by
  classical
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode w.1.1) k
  let pol := (P.compression_pencil_reads b w.1.1 (mark₀ w) hx imm).choose_spec
  have physical (T : C'.ker) (v v' : Cov) :
      pencilAt W' C' v v' T=originalPolarRow k.1 (cot v) (cot v') (nat T).val := pol.1 T v v'
  have value (v : Cov) : 0<sign*kernelForm W' C' τ' v v ↔ 0<sign*originalSquare (I := IM) k.1 (cot v) (nat τ').val := by
    have h := pol.2.2 (nat τ') v sign
    change 0<sign*kernelForm W' C' (nat.symm (nat τ')) v v ↔ _ at h
    rwa [nat.symm_apply_apply] at h
  have roots := (L.physical w hw).choose_spec.1.2.2 j
  obtain ⟨inPlane,gauge,highSign,_,inRight,basis,atBasis⟩ := roots
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have square : finrank ℝ C'.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  let r₀ (i : Fin 2) : rightAt W' C' u := ⟨_,inRight i⟩
  have ir : LinearIndependent ℝ r₀ := LinearIndependent.of_comp (rightAt W' C' u).subtype (L.rightPair_independent w hw j)
  refine ⟨basis,atBasis,?_⟩
  intro a₀ c₀ c₁ irows
  let rep := basis.equivFun.symm
  have il : LinearIndependent ℝ ![rep a₀,rep c₀] := by
    have eq : rep ∘ ![a₀,c₀]=![rep a₀,rep c₀] := funext fun i => by fin_cases i <;> rfl
    exact eq ▸ (irows.map' rep.toLinearMap (LinearMap.ker_eq_bot.mpr rep.injective))
  obtain ⟨ψ,r,l,start,startL,opened⟩ :=
    original_pencil_opening W' C' square Tang u τ' sign ((value u).mpr highSign) normal
      r₀ ir (rep a₀) (rep c₀) (rep c₁) il
  let riesz := RieszAt w hx
  let ξ (y : ℝ×ℝ) := u+(ψ y:Cov)
  let left (y : ℝ×ℝ) (i : Fin 2) := nat (riesz.symm (l y i))
  let right (y : ℝ×ℝ) := (rightAt W' C' (ξ y)).map cot.toLinearMap
  refine ⟨ψ,r,l,?_,?_,?_⟩
  · intro t
    refine ⟨?_,(start t).2⟩
    simp only [(start t).1,Submodule.coe_zero,add_zero]
  · intro t
    funext i
    change nat (riesz.symm (l (0,t) i))=_
    rw [startL]
    fin_cases i
    · exact congrArg nat (riesz.symm_apply_apply _)
    · change nat (riesz.symm (riesz (rep c₀+t • rep c₁).val))=nat (rep (c₀+t • c₁)).val
      rw [riesz.symm_apply_apply,rep.map_add,rep.map_smul]
  · filter_upwards [opened] with y hy
    obtain ⟨smooth,sr,sl,ysign,rs,ls,ontoH,rank⟩ := hy
    have iv := (ψ y).property
    refine ⟨smooth,sr,sl,plane.add_mem inPlane iv.1,?_,(value _).mp ysign,?_,?_,?_,ontoH,?_⟩
    · change pivot.read (u+(ψ y:Cov))=1
      rw [map_add,show pivot.read (ψ y:Cov)=0 from iv.2,add_zero]
      exact gauge
    · intro i
      exact ⟨r y i,rs i,rfl⟩
    · intro η
      obtain ⟨v,rfl⟩ := cot.surjective η
      have mem : cot v∈right y ↔ v∈rightAt W' C' (ξ y) := by
        constructor
        · rintro ⟨v',hm,he⟩
          exact cot.injective he ▸ hm
        · exact fun h => ⟨v,h,rfl⟩
      exact mem.trans (pol.2.1 (ξ y) v)
    · intro i η
      obtain ⟨v,rfl⟩ := cot.surjective η
      let l' := riesz.symm (l y i)
      have h : (kernelForm W' C').flip (ξ y) l'=0 := ls i
      exact (physical l' (ξ y) v).symm.trans (DFunLike.congr_fun h v)
    · intro notZero
      exact ((rightAt W' C' (ξ y)).equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans (rank notZero)

/-- In particular all groups have their prescribed ordinary opening at
every mark in one open neighborhood of the elected high group. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_window
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ ((q,a),cubicKernelCoordinatesEquiv _ τ)∈O ∧ O⊆L.region ∧
      ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,L.ordinaryOpeningAt w hx j := by
  obtain ⟨O,opened,center,sub,epi⟩ := L.regular_schur_window width spray hf hflag hsite
  refine ⟨O,opened,center,sub,?_⟩
  intro w hw
  obtain ⟨hx,normals⟩ := epi w hw
  exact ⟨hx,fun j => L.ordinary_opening_of_schur w (sub hw) hx j (normals j).1⟩

end Program
end Patch

#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
