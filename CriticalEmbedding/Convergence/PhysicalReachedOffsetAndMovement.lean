import CriticalEmbedding.Convergence.PhysicalReachedFourRectangle

/-! In the actual ordinary movement price the first two fields are
multiplied by one width, the two complementary covectors by two widths.
The missing test direction pays precisely the extra width we need. -/
noncomputable section
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch08
open scoped Classical ContDiff
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Pos" => {t : ℝ // 0 < t}

/-- Charged before all four envelopes and the angular direction. -/
theorem price_measured_movement (n N : ℕ) (a₀ b₀ R K W : ℝ)
    (ha:0≤a₀) (hb:0≤b₀) (hr:0≤R) (hk:0≤K) (hw:0≤W) :
    ∃ C:ℝ,0≤C ∧ ∀ (d:Pos) (β:Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
      (A B:SchwartzMap (CriticalEmbedding.E n) ℂ) (a b:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
      (m:ℝ), 0≤m → ‖β‖≤R →
      schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B ≤ a₀*m*(d:ℝ) →
      schwartzPacketPrice 0 N a ≤ b₀*m → schwartzPacketPrice 0 N b ≤ b₀*m →
      preclosedPrice N d β A B a b K W ≤ C*m*(d:ℝ)^2 := by
  let S := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let t := (2:ℝ)^N
  let lead := fun r : ℝ ↦ t*(r*(t*W*a₀))*(‖S‖*R)+t*(r*(t*(t*W*‖Complex.I‖)*a₀))*(‖S‖*R)
  let rest := ‖S‖ * (t*(‖Complex.reCLM‖*W)*b₀+t*(‖Complex.imCLM‖*W)*b₀)
  let cost := fun r : ℝ ↦ t*K*(lead r+rest)
  have ht:0≤t:=by unfold t; positivity
  have nc (r : ℝ) (nr:0≤r) : 0≤cost r := by dsimp only [cost,lead,rest]; positivity
  refine ⟨max (cost ‖Complex.reCLM‖) (cost ‖Complex.imCLM‖),
    (nc _ (norm_nonneg _)).trans (le_max_left _ _),?_⟩
  intro d β A B a b m hm hβ hA haa hbb
  have hd:=d.property
  let p := schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B
  have hp : 0≤p:=by
    unfold p schwartzPacketPrice
    exact add_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _))
      (mul_nonneg (by positivity) (apply_nonneg _ _))
  have hS (i:Fin 2) : ‖S (β i)‖ ≤ ‖S‖*R :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm β i).trans hβ) (norm_nonneg _))
  have bound (r u v:ℝ) (nr:0≤r) (pu:u≤b₀*m) (pv:v≤b₀*m) :
      t*K*(|(d:ℝ)| * (t*(r*(t*W*p))*‖S (β 0)‖+
        t*(r*(t*(t*W*‖Complex.I‖)*p))*‖S (β 1)‖) +
        |(d:ℝ)^2| * (‖S‖ * (t*(‖Complex.reCLM‖*W)*u + t*(‖Complex.imCLM‖*W)*v))) ≤
      cost r*m*(d:ℝ)^2 := by
    rw [abs_of_pos hd,abs_of_nonneg (sq_nonneg (d:ℝ))]
    have p₁:=hS 0
    have p₂:=hS 1
    calc
      _ ≤ t*K*((d:ℝ) * (t*(r*(t*W*(a₀*m*(d:ℝ))))*(‖S‖*R)+
          t*(r*(t*(t*W*‖Complex.I‖)*(a₀*m*(d:ℝ))))*(‖S‖*R)) +
          (d:ℝ)^2 * (‖S‖ * (t*(‖Complex.reCLM‖*W)*(b₀*m) + t*(‖Complex.imCLM‖*W)*(b₀*m)))) := by
        have pp:p≤a₀*m*(d:ℝ):=hA
        gcongr
      _ = _ := by dsimp only [cost,lead,rest]; ring
  exact max_le
    ((bound ‖Complex.reCLM‖ _ _ (norm_nonneg _) haa hbb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) (sq_nonneg _)))
    ((bound ‖Complex.imCLM‖ _ _ (norm_nonneg _) hbb haa).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hm) (sq_nonneg _)))


theorem packet_price_mono
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k K l J:ℕ} (hk:k≤K) (hl:l≤J) (f:SchwartzMap (CriticalEmbedding.E n) V) :
    schwartzPacketPrice k l f ≤ schwartzPacketPrice K J f := by
  have subset:Finset.Iic (k,l) ⊆ Finset.Iic (K,J) := by
    intro i mem
    exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp mem).trans (show (k,l) ≤ (K,J) from ⟨hk,hl⟩))
  have le : (Finset.Iic (k,l)).sup (schwartzSeminormFamily ℝ (CriticalEmbedding.E n) V) ≤
      (Finset.Iic (K,J)).sup (schwartzSeminormFamily ℝ (CriticalEmbedding.E n) V) := Finset.sup_mono subset
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk) (le f)
    (apply_nonneg _ _) (by positivity)

private theorem measured_strict_movement (n J:ℕ) (a₀ b₀ R K W : ℝ)
    (ha:0≤a₀) (hb:0≤b₀) (hr:0≤R) (hk:0≤K) (hw:0≤W) :
    ∃ C:ℝ,0≤C ∧ ∀ (d:Pos) (β:Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
      (A B:SchwartzMap (CriticalEmbedding.E n) ℂ)
      (a b:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
      (m:ℝ), 0≤m → ‖β‖≤R →
      schwartzPacketPrice (J+2) (J+2) A + schwartzPacketPrice (J+2) (J+2) B ≤ a₀*m*(d:ℝ) →
      schwartzPacketPrice (J+2) (J+2) a ≤ b₀*m → schwartzPacketPrice (J+2) (J+2) b ≤ b₀*m →
      schwartzPacketPrice (J+2) (J+1) A + schwartzPacketPrice (J+2) (J+1) B ≤ a₀*m*(d:ℝ) ∧
      preclosedPrice (J+2) d β A B a b K W ≤ C*m*(d:ℝ)^2 := by
  obtain ⟨C,p,move⟩:=price_measured_movement n (J+2) a₀ b₀ R K W ha hb hr hk hw
  refine ⟨C,p,?_⟩
  intro d β A B a b m hm hβ AB aa bb
  have monoA:=packet_price_mono (Nat.zero_le (J+2)) (le_refl (J+2)) A
  have monoB:=packet_price_mono (Nat.zero_le (J+2)) (le_refl (J+2)) B
  have monoa:=packet_price_mono (Nat.zero_le (J+2)) (le_refl (J+2)) a
  have monob:=packet_price_mono (Nat.zero_le (J+2)) (le_refl (J+2)) b
  have smaller (f:SchwartzMap (CriticalEmbedding.E n) ℂ) :=
    packet_price_mono (le_refl (J+2)) (Nat.le_succ (J+1)) f
  exact ⟨(add_le_add (smaller A) (smaller B)).trans AB,move d β A B a b m hm hβ
    ((add_le_add monoA monoB).trans AB) (monoa.trans aa) (monob.trans bb)⟩

set_option maxHeartbeats 5400000 in
/-- One fixed rectangle feeds the offset error at order J and the
physical motion at order J+2. Neither payment uses a different solution. -/
theorem price_offset_and_movement (n J:ℕ) (req:Finset (ℕ × ℕ))
    (c₁ c₂ C B gain full R K W:ℝ) (h₁:0≤c₁) (h₂:0≤c₂) (hc:0≤C) (hb:0≤B)
    (hg:0≤gain) (hf:0≤full) (hr:0≤R) (hk:0≤K) (hw:0≤W) :
    let p := max (J+2) (req.sup Prod.fst)
    let N := max (J+2) (req.sup Prod.snd)
    ∃ a₀ b₀ move:ℝ, 0≤a₀ ∧ 0≤b₀ ∧ 0≤move ∧
    ∀ {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g:Fin 2→SchwartzMap (CriticalEmbedding.E n) ℂ) (r s:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ V))
      (A B':SchwartzMap (CriticalEmbedding.E n) ℂ) (a b:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
      (β:Fin 2→StrongDual ℝ (CriticalEmbedding.E n)) (mass:ℝ) (d:Pos) (ε L loss coeff:ℝ),
      ‖β‖≤R → 0≤mass → (d:ℝ)≤1 → 0<ε →
      0≤L → L≤C → 0≤loss → loss ≤ C*(1+ε⁻¹) → 0≤coeff → coeff≤B →
      (∀ k ≤ p, ∀ l ≤ N, ∀ y:(CriticalEmbedding.E n),
        (∀ i, ‖y‖^k * ‖iteratedFDeriv ℝ l (g i:(CriticalEmbedding.E n)→ℂ) y‖ ≤ gain*mass*(d:ℝ)) ∧
        ‖y‖^k * ‖iteratedFDeriv ℝ l (r:(CriticalEmbedding.E n)→StrongDual ℝ V) y‖ ≤ full*mass ∧
        ‖y‖^k * ‖iteratedFDeriv ℝ l (s:(CriticalEmbedding.E n)→StrongDual ℝ V) y‖ ≤ full*mass) →
      let total := c₁ * loss * ∑i:Fin 2,(req.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (g i)
      let G₀ := coeff * ((2:ℝ)^(J+2) * (c₂ * total))
      let rate := fun (u : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ V)) (o : ℝ) ↦
        (2:ℝ)^(J+2) * (‖(2:ℝ)⁻¹‖ * (L * ((2:ℝ)^(J+2) *
          (rowRect (n:=n) (J+2) (J+2) (StrongDual ℝ V) u + o*((2:ℝ)^(J+2) * G₀)))))
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      schwartzPacketPrice (J+2) (J+2) A + schwartzPacketPrice (J+2) (J+2) B' ≤ (2:ℝ)^(J+2) * total →
      schwartzPacketPrice (J+2) (J+2) a ≤ rate s ‖im‖ →
      schwartzPacketPrice (J+2) (J+2) b ≤ rate r ‖re‖ →
      let M₀:=mass*(1+ε⁻¹)
      schwartzPacketPrice (J+2) (J+1) A + schwartzPacketPrice (J+2) (J+1) B' ≤ a₀*M₀*(d:ℝ) ∧
      schwartzPacketPrice (J+2) (J+2) a ≤ b₀*M₀ ∧ schwartzPacketPrice (J+2) (J+2) b ≤ b₀*M₀ ∧
      preclosedPrice (J+2) d β A B' a b K W ≤ move*M₀*(d:ℝ)^2 ∧
      G₀ ≤ B*((2:ℝ)^(J+2)*(c₂*(c₁*C*(2*gain))))*M₀*(d:ℝ) := by
  intro p N
  obtain ⟨a₀,b₀,ha,hb',pair⟩:=price_measured_four_rectangle n (J+2) (J+2) req
    c₁ c₂ C B gain full h₁ h₂ hc hb hg hf
  obtain ⟨move,nm,motion⟩:=measured_strict_movement n J a₀ b₀ R K W ha hb' hr hk hw
  refine ⟨a₀,b₀,move,ha,hb',nm,?_⟩
  intro V _ _ g r s A B' a b β mass d ε L loss coeff hβ hm hd ep hL cap hl gap hco hB
    weighted total G₀ rate re im first second third M₀
  obtain ⟨AB,aa,bb,image⟩:=pair g r s A B' a b mass d ε L loss coeff hm d.property hd ep
    hL cap hl gap hco hB weighted first second third
  have eh:0≤1+ε⁻¹:=add_nonneg zero_le_one (inv_nonneg.mpr ep.le)
  have motionPrice:=motion d β A B' a b M₀ (mul_nonneg hm eh) hβ AB aa bb
  exact ⟨motionPrice.1,aa,bb,motionPrice.2,image⟩

#print axioms price_measured_movement
#print axioms price_offset_and_movement
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint.GaussianPrimary 
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

section
private abbrev stressUnitDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] stressUnitDualSeminorm

private abbrev stressUnitFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev stressUnitFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] stressUnitFormNorm stressUnitFormSeminorm

private abbrev stressUnitFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] stressUnitFormSpace

private abbrev stressUnitReadNorm (W V : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Norm (ChartForm W →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm W) (F := StrongDual ℝ V)

attribute [local instance 2450] stressUnitReadNorm

private theorem unit_stress_nonneg (j:S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) :
    0 ≤ ‖integerFeedbackStressRead j‖ :=
  ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j)
end

/-- One factor of the carrier wavelength pays the full connection term,
including the ordinary derivative of the slow covector. -/
theorem preclosedStressPrice_le_unit (N:ℕ) (j:S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {cG G₀ L move m:ℝ} (hc:0<cG) (hg:0≤G₀)
    (b w:Pos) (le:(w:ℝ)≤b) (hm:0≤m) (hmove:0≤move)
    (carry:L≤move*m*(w:ℝ)) :
    preclosedStressPrice N j cG G₀ b w L ≤
      preclosedStressPrice N j cG G₀ ⟨1,one_pos⟩ ⟨1,one_pos⟩ move * m := by
  let t:=(2:ℝ)^N
  let R:=t*G₀*slowInverseMajorant cG⁻¹ (t*G₀^2) N
  have ht:0≤t:=by unfold t; positivity
  have hr:0≤R:=mul_nonneg (mul_nonneg ht hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg ht (sq_nonneg _)) N)
  have hw:L/(w:ℝ)≤move*m := (div_le_iff₀ w.property).mpr carry
  have hb:L/(b:ℝ)≤move*m := (div_le_iff₀ b.property).mpr
    (carry.trans (mul_le_mul_of_nonneg_left le (mul_nonneg hmove hm)))
  have first (A B C:ℝ) (ha:0≤A) (hy:0≤B) (hz:0≤C) :
      t*(A*L)*(B*(t*R*(G₀/(b:ℝ)))*C) ≤ t*(A*move)*(B*(t*R*(G₀/1))*C)*m := by
    calc
      _ = (t*A*(B*(t*R*G₀)*C))*(L/(b:ℝ)) := by ring
      _ ≤ (t*A*(B*(t*R*G₀)*C))*(move*m) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have second (A B C:ℝ) (ha:0≤A) (hy:0≤B) (hz:0≤C) :
      t*(B*(A*L/(w:ℝ)))*C ≤ t*(B*(A*move/1))*C*m := by
    calc
      _ = (t*(B*A)*C)*(L/(w:ℝ)) := by ring
      _ ≤ (t*(B*A)*C)*(move*m) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  unfold preclosedStressPrice
  try dsimp only
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [add_mul,Finset.sum_mul]
  exact add_le_add (first _ _ _ (norm_nonneg _) (unit_stress_nonneg j) (norm_nonneg _))
    (Finset.sum_le_sum (fun l _ ↦ second _ _ _ (norm_nonneg _)
      (norm_nonneg (ContinuousLinearMap.apply ℝ ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) l) :
        StrongDual ℝ (CriticalEmbedding.E n) →L[ℝ] ℝ)) (norm_nonneg _)))

/-- At a genuinely observed point the same price is usable both for real
motion and for the conjugate mode.  The sole inverse scale left here is
the differentiation at the registered carrier wavelength. -/
theorem observed_double_price
    (g:ℕ) (j:S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {cG G₀ L move m T μ W R U₀ V₀ M₀ r₀:ℝ} (hc:0<cG) (hg:0≤G₀)
    (b w:Pos) (le:(w:ℝ)≤b) (unit:(b:ℝ)≤1)
    (hm:0≤m) (hmove:0≤move) (hT:0≤T) (hW:0≤W) (hu:0≤U₀) (hv:0≤V₀)
    (wear:|μ|≤M₀) (carry:L≤move*m*(w:ℝ)) (rows:R≤r₀*m) (δ:ℝ) :
    let H:=preclosedStressPrice (g+1) j cG G₀ b w L
    let H₀:=preclosedStressPrice (g+1) j cG G₀ ⟨1,one_pos⟩ ⟨1,one_pos⟩ move
    let rotate:=fun x:ℝ ↦ (2:ℝ)^(g+1)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W)*x
    let cost:=U₀*(|μ| *L)+V₀*(H+|(1/2:ℝ)| *rotate R)
    let cost₀:=U₀*(M₀*move)+V₀*(H₀+|(1/2:ℝ)| *rotate r₀)
    packetTransitionPrice T g * ((max 1 (δ/(w:ℝ)))^g * (cost/(w:ℝ))) ≤
      packetTransitionPrice T g * ((max 1 (δ/(w:ℝ)))^g * ((cost₀*m)/(w:ℝ))) := by
  intro H H₀ rotate cost cost₀
  have hh:H≤H₀*m := preclosedStressPrice_le_unit (g+1) j hc hg b w le hm hmove carry
  have hs:|μ| *L≤M₀*move*m:=by
    rw [mul_assoc M₀]
    exact (mul_le_mul_of_nonneg_left
      (carry.trans (mul_le_of_le_one_right (mul_nonneg hmove hm) (le.trans unit))) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right wear (mul_nonneg hmove hm))
  have rotated : rotate R ≤ rotate r₀*m := by
    dsimp only [rotate]
    rw [mul_assoc _ r₀ m]
    exact mul_le_mul_of_nonneg_left rows (by positivity)
  have paid:cost≤cost₀*m:=by
    dsimp only [cost,cost₀]
    rw [add_mul,mul_assoc U₀,mul_assoc V₀,add_mul,mul_assoc |(1/2:ℝ)|]
    exact add_le_add (mul_le_mul_of_nonneg_left hs hu)
      (mul_le_mul_of_nonneg_left (add_le_add hh
        (mul_le_mul_of_nonneg_left rotated (abs_nonneg _))) hv)
  have raw:0≤packetTransitionPrice T g:=by
    unfold packetTransitionPrice
    exact add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ ↦ by positivity))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right paid w.property.le)
      (pow_nonneg (le_max_of_le_left zero_le_one) _)) raw

#print axioms preclosedStressPrice_le_unit
#print axioms observed_double_price

end CriticalEmbedding.Convergence.ReachedNormal
end
