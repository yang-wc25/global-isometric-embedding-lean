import CriticalEmbedding.Coefficients.NativeRightPairIndependence
import CriticalEmbedding.Coefficients.NativeMovingGroupSchur
import CriticalEmbedding.Coefficients.NativePencilOpening

/-! The corank-two opening of a continued signed group on the elected
original compression. The transverse coordinates stay inside the
original affine projective plane. The two right vectors and the
three prescribed left stresses are the ones at the elected high node. -/

noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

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
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04

/-- At every admissible mark, the compressed pencil reads the original
polar row of the intrinsic tensor at that mark. -/
theorem MaterialKernelPatch.ordinary_pencil_read
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (Q : (AtCompression p x hx imm).ker) (u v : Cov) :
    let s := MarkAt p x
    let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
    pencilAt (Forms b P s) (AtCompression p x hx imm) u v Q =
      packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v)
        (P.intrinsicStressAtMark b p x hx imm Q).val := by
  intro s cot
  let σ := Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1
  exact (P.toOriginalForm_apply b s
    (P.within_support (materialRawDecode (n := n) p,x) hx) Q.val u v).trans
    (congrArg (fun t => HeldPencil.bilinear σ t (cot u) (cot v))
      (P.nativeStressAtMark_eq_tensor b p x hx imm Q).symm)

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

/-- The full physical meaning of an ordinary opening of one specified
group and the two elected rows of left coefficients. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryOpeningAt (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let k := k₀ w
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W' C' u),
    (∀ i,(basis i:C'.ker)=e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))) ∧
    ∀ a₀ c₀ c₁ : Fin 96 → ℝ,LinearIndependent ℝ ![a₀,c₀] →
      ∃ (ψ : ℝ×ℝ → ↥Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx),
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
          (∀ η,η∈right y ↔ ∀ t : K,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η t.val=0) ∧
          (∀ i η,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0) ∧
          Surjective (intrinsicTerminalSchur W' Tang C' (ξ y)) ∧
          (y.1≠0 → finrank ℝ (right y)=2)

/-- Reuse the actual high-node group, including both nominated right
directions and the entire identified basis of original left stresses. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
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
  have physical (T : C'.ker) (v v' : Cov) :
      pencilAt W' C' v v' T=packetPolarRow (n := n) (M := M) k.1 (cot v) (cot v') (nat T).val :=
    (L.physical w hw).choose_spec.1.2.1 T v v'
  have value (v : Cov) : 0<sign*kernelForm W' C' τ' v v ↔
      0<sign*originalSquare (I := IM) k.1 (cot v) (nat τ').val := by
    have square : pencilAt W' C' v v τ' = originalSquare (I := IM) k.1 (cot v) (nat τ').val :=
      (physical τ' v v).trans (HeldPencil.bilinear_diagonal
        (Stress.referenceNormalSprayStressQuadratic IM M k.1) (nat τ').val (cot v))
    change (0<sign*pencilAt W' C' v v τ') ↔ _
    rw [square]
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
    change u+(ψ (0,t) : Cov)=u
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
          have eq : v' = v := cot.injective he
          exact eq ▸ hm
        · exact fun h => ⟨v,h,rfl⟩
      refine mem.trans ?_
      constructor
      · intro hv t
        obtain ⟨Q,rfl⟩ := nat.surjective t
        exact (physical Q (ξ y) v).symm.trans
          (DFunLike.congr_fun (show pencilAt W' C' (ξ y) v=0 from hv) Q)
      · intro h
        change pencilAt W' C' (ξ y) v = 0
        apply LinearMap.ext
        intro Q
        exact (physical Q (ξ y) v).trans (h (nat Q))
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
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ ((q,a),cubicKernelCoordinatesEquiv (C₀).ker τ)∈O ∧ O⊆L.region ∧
      ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,L.ordinaryOpeningAt w hx j := by
  obtain ⟨O,opened,center,sub,epi⟩ := L.regular_schur_window width spray hf hflag hsite
  refine ⟨O,opened,center,sub,?_⟩
  intro w hw
  obtain ⟨hx,normals⟩ := epi w hw
  exact ⟨hx,fun j => L.ordinary_opening_of_schur w (sub hw) hx j (normals j).1⟩

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.ordinary_pencil_read
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
