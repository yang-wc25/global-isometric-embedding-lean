import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings
import CriticalEmbedding.Coefficients.NativeRadialJointJetPrice

/-!
# Mixed derivatives for the actual radial Haar sheet

The linear projection drops just the final radial coordinate of each
augmented label. The same projection transports the joint material
domain, the zeroth tuple bound and the coefficient germs.
-/

noncomputable section

open Set Function Filter MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Installation
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped NativeRadialOperators

theorem nativeRadialSourceSplit_contracts (k:ℕ) (t:NativeMarkSource 96 (k+1)) :
    ‖nativeRadialSourceSplit k t‖≤‖t‖ := by
  change max (max ‖t.1‖ ‖fun i:Fin k=>t.2 i.succ‖) ‖t.2 0‖≤max ‖t.1‖ ‖t.2‖
  have drop : ‖fun i:Fin k=>t.2 i.succ‖≤‖t.2‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i=>norm_le_pi_norm t.2 i.succ
  exact max_le (max_le (le_max_left _ _) (drop.trans (le_max_right _ _)))
    ((norm_le_pi_norm t.2 0).trans (le_max_right _ _))

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}

local notation "Model" => CriticalEmbedding.E n

variable {H : Type*} {μ : H → ∀ k,Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k,Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)

/-- Read the singleton ground coefficient at each name of a menu.
The equality with the actual plan mark is checked before this array is
used to build any spatial coefficient. -/
def repeatGroundCoefficient {m s : ℕ} (q : ℕ) (g : PolynomialMark (Fin 1) m s) :
    PolynomialMark (Fin q) m s :=
  ⟨g.width,g.weight,g.frequency,g.damping,g.chirp,fun _=>g.realCoeff 0,fun _=>g.imagCoeff 0⟩

/-- The physical product of the original angular bodies is kept for
every label and every derivative order. Its named coefficients may be
any of the copies made by the selected plan. -/
def MaterialHaarRoom.JointCoefficientPrice (J:ℕ) (v:{t:ℝ // 0<t}) (Z:Set Model) (fee:ℝ) : Prop :=
  let Θ:=(j:Fin P.count)→NativeMarkSource 96 (P.arity j)
  let K:Set Θ:=Set.univ.pi (fun j=>body (P.sheet j) (P.arity j))
  ∀ (j:Fin P.count) (count:ℕ) (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n)),
    (∀ θ∈K,∀ z∈Z,∀ d:ℝ,coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)) →
    ∀ l:Fin count,WeightedJetBound J v {p:Θ×(ℝ×Model)|p.1∈K ∧ p.2.2∈Z}
      (fun p=>let mark:=coefficient p
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) fee

private def nativeRoomGaussianTuple {H:Type*} {y:Model}
    {μ:H→∀k,Measure (NativeMarkSource 96 k)} {body:H→∀k,Set (NativeMarkSource 96 k)}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom μ body N y) (j:Fin P.count)
    (p:((l:Fin P.count)→NativeMarkSource 96 (P.arity l))×(ℝ×Model)) : RadialGaussianTuple n :=
  (P.original j).gaussianParameters p.2.2 (P.samplingRadius • p.1 j)

private theorem MaterialHaarRoom.joint_tuple_domain (j:Fin P.count) :
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let K:Set Θ:=univ.pi (fun l=>body (P.sheet l) (P.arity l))
    ∃U:Set (Θ×(ℝ×Model)),IsOpen U ∧
      (∀p:Θ×(ℝ×Model),p.1∈K→p.2.2∈P.window→p∈U) ∧ ContDiffOn ℝ ∞ (nativeRoomGaussianTuple P j) U := by
  intro Θ K
  let sheet:=P.original j
  let z:=fun w:Θ×(ℝ×Model)=>w.2.2
  let start:=z ⁻¹' P.window
  let atMark:=fun w:Θ×(ℝ×Model)=>(z w,sheet.offset (z w)+P.samplingRadius • w.1 j)
  let σ:=EuclideanSpace.equiv (Fin n) ℝ
  have sz:ContDiff ℝ ∞ z:=contDiff_snd.comp contDiff_snd
  have sm:ContDiffOn ℝ ∞ atMark start:=sz.contDiffOn.prodMk
    ((sheet.offsetSmooth.comp sz.contDiffOn (fun _ h=>h)).add
      (((ContinuousLinearMap.proj j : Θ→L[ℝ]NativeMarkSource 96 (P.arity j)).contDiff.comp
        contDiff_fst).contDiffOn.const_smul P.samplingRadius))
  let U := start∩atMark ⁻¹' sheet.angular.guard
  have op:=sm.continuousOn.isOpen_inter_preimage (P.openWindow.preimage sz.continuous) sheet.angular.isOpen_guard
  refine ⟨U,op,fun w h hw=>⟨hw,sheet.inside _ hw ⟨w.1 j,h j (mem_univ j)⟩⟩,?_⟩
  have sm' := sm.mono (inter_subset_left : U⊆start)
  have maps : MapsTo atMark U sheet.angular.guard := fun _ h=>h.2
  exact (sheet.angular.face.comp sm' maps).prodMk
    (((sheet.angular.hessianForm_smooth σ Complex.imCLM).comp sm' maps).prodMk
      (((sheet.angular.hessianForm_smooth σ Complex.reCLM).comp sm' maps).prodMk
        (((sheet.angular.realGround_smooth 0).comp sm' maps).prodMk
          ((sheet.angular.realGround_smooth 1).comp sm' maps))))

private theorem MaterialHaarRoom.joint_tuple_price {J:ℕ} {v:{t:ℝ//0<t}} {Z:Set Model} {cost:ℝ}
    (paid:P.JointCoefficientPrice J v Z cost) (j:Fin P.count) :
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    WeightedJetBound J v {p:Θ×(ℝ×Model) | p.1∈univ.pi (fun l=>body (P.sheet l) (P.arity l)) ∧ p.2.2∈Z}
      (nativeRoomGaussianTuple P j) cost := by
  intro Θ
  let f:=fun p:Θ×(ℝ×Model)=>repeatGroundCoefficient 1
    (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)
  have pay:=paid j 1 f (fun _ _ _ _ _=>Filter.EventuallyEq.rfl) 0
  have eq:(fun p:Θ×(ℝ×Model)=>let mark:=f p
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0)))))=nativeRoomGaussianTuple P j :=
    funext fun p=>P.sheetPolynomial_parameters j p.2.2 (P.samplingRadius • p.1 j) p.2.1
  rwa [eq] at pay

/-- Apply the actual radial dilation to the full room's mixed
angular, width, and material derivatives. The outer nonlinear Gaussian
price is chosen at the original booked radius and zeroth tuple value;
it is independent of all later labels, rooms, and amplitudes. -/
theorem radial_gaussian_joint_price_before_rooms (n J:ℕ) (radius zeroCost:ℝ) :
    ∃outer>0,∀α∈Icc 1 (1+radius),∀q:RadialGaussianTuple n,‖q‖≤zeroCost→∀m≤J,
      ‖iteratedFDeriv ℝ m (fun x:ℝ×RadialGaussianTuple n=>radialGaussianParameters n x.1 x.2)
        (α,q)‖≤outer :=
  radialGaussianParameters_compact_price n J radius zeroCost

theorem MaterialHaarRoom.RadialGaussianReadings.joint_price
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (radii:P'.samplingRadius=P.samplingRadius) (J:ℕ) (v:{t:ℝ//0<t}) (small:(v:ℝ)≤1)
    (Z:Set Model) (inside:Z⊆P.window) (radius damping zeroCost cost outer:ℝ) (cap:P.samplingRadius≤radius)
    (base:P.PolynomialGaussianBounds P.samplingRadius damping zeroCost)
    (paid:P.JointCoefficientPrice J v Z cost) (positive:0<outer)
    (price:∀α∈Icc 1 (1+radius),∀q:RadialGaussianTuple n,‖q‖≤zeroCost→∀m≤J,
      ‖iteratedFDeriv ℝ m (fun x:ℝ×RadialGaussianTuple n=>radialGaussianParameters n x.1 x.2)
        (α,q)‖≤outer) :
    P'.JointCoefficientPrice J v Z
      ((J.factorial:ℝ)*outer*(1+((J:ℝ)+1)*max (1+radius) cost)^J) := by
  classical
  let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
  let Θ':=(l:Fin P'.count)→NativeMarkSource 96 (P'.arity l)
  let Y:=Θ×(ℝ×Model)
  let Y':=Θ'×(ℝ×Model)
  let K:Set Θ:=univ.pi (fun l=>body (P.sheet l) (P.arity l))
  let K':Set Θ':=univ.pi (fun l=>nativeRadialBodies body (P'.sheet l) (P'.arity l))
  let observed:Set Y:={p|p.1∈K ∧ p.2.2∈Z}
  let observed':Set Y':={p|p.1∈K' ∧ p.2.2∈Z}
  choose eqv stays formula using same.gaussian
  let split:=fun l:Fin P.count=>(nativeRadialSourceSplit (P.arity l)).toContinuousLinearMap.comp
    ((eqv l).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj (labels l) : Θ'→L[ℝ]_))
  let collapse:Θ'→L[ℝ]Θ:=ContinuousLinearMap.pi
    (fun l=>(ContinuousLinearMap.fst ℝ _ _).comp (split l))
  let spatial:Y'→L[ℝ]Y:=collapse.prodMap (ContinuousLinearMap.id ℝ (ℝ×Model))
  have cn : ‖collapse‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro l
    have bound := nativeRadialSourceSplit_contracts (P.arity l) ((eqv l).symm (θ (labels l)))
    have less : ‖split l θ‖ ≤ ‖θ (labels l)‖ :=
      bound.trans ((eqv l).symm.norm_map (θ (labels l))).le
    exact (le_max_left _ _).trans (less.trans (norm_le_pi_norm θ (labels l)))
  have normSpatial : ‖spatial‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change max ‖collapse p.1‖ ‖p.2‖≤1*max ‖p.1‖ ‖p.2‖
    rw [one_mul]
    exact max_le_max ((collapse.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) cn)) le_rfl
  have mapBody (θ:Θ') (h:θ∈K') : collapse θ∈K := fun l _=>(stays l ⟨θ (labels l),h _ (mem_univ _)⟩).1
  have maps:MapsTo spatial observed' observed:=fun _ h=>⟨mapBody _ h.1,h.2⟩
  dsimp only [MaterialHaarRoom.JointCoefficientPrice]
  intro label count coefficient germ l
  obtain ⟨j,rfl⟩:=labels.surjective label
  let last:Y'→L[ℝ]ℝ := ((ContinuousLinearMap.snd ℝ _ _).comp (split j)).comp (ContinuousLinearMap.fst ℝ _ _)
  let a:=P.samplingRadius
  let α:=fun x:Y'=>1+a/2+(a • last) x
  let orig:=nativeRoomGaussianTuple P j
  have ar : 0<a := P.radius_pos
  have range (x:Y') (hx:x∈observed') : α x∈Icc 1 (1+radius) := by
    have rad : last x∈nativeRadialInterval := (stays j ⟨x.1 (labels j),hx.1 _ (mem_univ _)⟩).2
    have sampled := radial_sampled_factor_mem_Icc (show a∈Icc 0 a from ⟨ar.le,le_rfl⟩) rad
    change 1+a/2+a*(last x) ∈ Icc 1 (1+radius)
    exact ⟨sampled.1, sampled.2.trans (add_le_add le_rfl cap)⟩
  have lastBound : ‖last‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have h:=nativeRadialSourceSplit_contracts (P.arity j) ((eqv j).symm (x.1 (labels j)))
    have h':‖split j x.1‖≤‖x.1 (labels j)‖ :=
      h.trans ((eqv j).symm.norm_map (x.1 (labels j))).le
    exact (le_max_right _ _).trans (h'.trans ((norm_le_pi_norm x.1 _).trans (le_max_left _ _)))
  have slope : ‖a • last‖≤1+radius := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ar]
    exact (mul_le_of_le_one_right ar.le lastBound).trans (by linarith)
  have αsmooth : ContDiff ℝ ∞ α := contDiff_const.add (a • last).contDiff
  obtain ⟨U,op,domain,smooth⟩:=P.joint_tuple_domain j
  have insideU:observed⊆U:=fun x hx=>domain x hx.1 (inside hx.2)
  have zero (x : Y') (hx : x ∈ observed') : ‖orig (spatial x)‖ ≤ zeroCost := by
    have atOld := maps hx
    let oldMark : body (P.sheet j) (P.arity j) := ⟨(spatial x).1 j,atOld.1 j (mem_univ _)⟩
    have oldBound := base (spatial x).2.2 (inside atOld.2) j a ⟨ar.le,le_rfl⟩ oldMark x.2.1
    have tuple := P.sheetPolynomial_parameters j (spatial x).2.2 (a • (spatial x).1 j) x.2.1
    exact (congrArg norm tuple).symm.le.trans oldBound.2
  have bound := weighted_radial_gaussian_dilation v small J spatial normSpatial orig
    op smooth insideU maps (a • last) (1+a/2) radius zeroCost cost outer slope range zero
    (P.joint_tuple_price paid j) positive price
  refine ⟨bound.1,?_⟩
  intro k hk x hx
  have ap : 0 < α x := zero_lt_one.trans_le (range x hx).1
  have eqGerm : (fun t : Y' => let g := coefficient t
      (g.frequency,(g.damping,(g.chirp,(g.realCoeff l,g.imagCoeff l))))) =ᶠ[𝓝 x]
      fun t ↦ radialGaussianParameters n (α t) (orig (spatial t)) := by
    filter_upwards [germ x.1 hx.1 x.2.2 hx.2 x.2.1,
      αsmooth.continuous.continuousAt.eventually (Ioi_mem_nhds ap)] with t ht hα
    rw [ht]
    refine (P'.sheetPolynomial_parameters (labels j) t.2.2
      (P'.samplingRadius • t.1 (labels j)) t.2.1).trans ?_
    have shift : P'.samplingRadius • t.1 (labels j) = a • t.1 (labels j) :=
      congrArg (fun r : ℝ ↦ r • t.1 (labels j)) radii
    rw [shift]
    have rule := formula j t.2.2 (a • t.1 (labels j))
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at rule
    exact rule hα
  rw [(eqGerm.iteratedFDeriv ℝ k).eq_of_nhds]
  exact bound.2 k hk x hx

#print axioms nativeRadialSourceSplit_contracts
#print axioms radial_gaussian_joint_price_before_rooms
#print axioms MaterialHaarRoom.RadialGaussianReadings.joint_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
