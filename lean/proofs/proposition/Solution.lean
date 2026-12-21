import Target
import Mathlib

private theorem marginal12 (E : tt_Experiment) (s₂ : Bool) :
    (∑ s₁ : Bool, tt_p12 E s₁ s₂) - tt_p2 E s₂ = -tt_sign s₂ * tt_t E 2/2 := by
  cases s₂ <;> simp [tt_p12, tt_p1, tt_transition12, tt_p2, tt_r, tt_sign] <;> ring

private theorem marginal123 (E : tt_Experiment) (s₂ s₃ : Bool) :
    (∑ s₁ : Bool, tt_p123 E s₁ s₂ s₃) - tt_p23 E s₂ s₃ =
      (-tt_sign s₂ * tt_t E 2/2) * tt_transition23 E s₂ s₃ := by
  simp only [tt_p123, ← Finset.sum_mul, tt_p23, ← sub_mul, marginal12]

private theorem marginalB_iff (E : tt_Experiment) : tt_B E ↔ tt_t E 2 = 0 := by
  constructor
  · intro h
    have a := marginal123 E true false
    have b := marginal123 E true true
    rw [h true false, sub_self] at a
    rw [h true true, sub_self] at b
    have sum : tt_transition23 E true false + tt_transition23 E true true = 1 := by
      simp [tt_transition23, tt_sign]
      ring
    have total := congrArg₂ (· + ·) a b
    rw [zero_add, ← mul_add, sum, mul_one] at total
    simp [tt_sign] at total
    linarith
  · intro h s₂ s₃
    have gap := marginal123 E s₂ s₃
    rw [h, mul_zero, zero_div, zero_mul] at gap
    exact sub_eq_zero.mp gap

private theorem delta_formula (E : tt_Experiment) (s₁ s₃ : Bool) :
    tt_delta E s₁ s₃ = -tt_p1 E s₁ * tt_sign s₁ * tt_sign s₃ *
      E.b * tt_transverseDot E.w (tt_u E) / 2 := by
  cases s₁ <;> cases s₃ <;>
    simp [tt_delta, tt_p123, tt_p12, tt_p13, tt_transition12, tt_transition23,
      tt_dot3, tt_transverseDot, tt_sign] <;> ring

private theorem defectA (E : tt_Experiment) :
    (∑ s : Bool, tt_p23 E s true) - tt_p3 E true =
      -E.b * tt_transverseDot E.w (tt_r E) / 2 := by
  simp [tt_p23, tt_p2, tt_p3, tt_transition23, tt_dot3, tt_transverseDot, tt_sign]
  ring

private theorem defectD (E : tt_Experiment) :
    (∑ s : Bool, tt_p13 E s true) - tt_p3 E true =
      -E.b * tt_dot3 E.w (tt_t E) / 2 := by
  simp [tt_p13, tt_p1, tt_p3, tt_dot3, tt_r, tt_sign]
  ring

private theorem transverse_abs_bound (a b c d : ℝ) :
    |a*c+b*d| ≤ Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2) := by
  have hA := Real.sq_sqrt (by positivity : 0 ≤ a^2+b^2)
  have hB := Real.sq_sqrt (by positivity : 0 ≤ c^2+d^2)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, hA, hB]
  nlinarith only [sq_nonneg (a*d-b*c)]

private theorem uniform_outcome_bounds :
∀ E : tt_Experiment, tt_Valid E → tt_A E → tt_B E → tt_D E → 0 < tt_violation E →
    E.n 2 = 0 ∧ (∀ s, tt_p1 E s = 1/2) ∧
    tt_violation E = E.b*|tt_transverseDot E.w (tt_u E)|/4 ∧
    tt_violation E ≤ E.b*Real.sqrt (1-(tt_u E 2)^2)*Real.sqrt (1-(E.w 2)^2)/4 ∧
    tt_violation E ≤ 1/4 := by
  intro E valid A B D positive
  have hz := (marginalB_iff E).mp B
  have ha := defectA E
  have hd := defectD E
  rw [A true, sub_self] at ha
  rw [D true, sub_self] at hd
  have hA : E.b * tt_transverseDot E.w (tt_r E) = 0 := by linarith
  have hD : E.b * tt_transverseDot E.w (tt_t E) = 0 := by
    simp [tt_dot3, hz] at hd
    change E.b * (E.w 0 * tt_t E 0 + E.w 1 * tt_t E 1) = 0
    linarith only [hd]
  have split : tt_transverseDot E.w (tt_r E) =
      tt_transverseDot E.w (tt_t E) + E.n 2 * tt_transverseDot E.w (tt_u E) := by
    simp only [tt_transverseDot, tt_r]
    ring
  have nzero : E.n 2 = 0 := by
    rw [split, mul_add, hD, zero_add] at hA
    have product_ne : E.b * tt_transverseDot E.w (tt_u E) ≠ 0 := by
      intro zero
      have delta_zero (s t : Bool) : tt_delta E s t = 0 := by
        rw [delta_formula]
        linear_combination (-tt_p1 E s * tt_sign s * tt_sign t / 2) * zero
      simp [tt_violation, delta_zero] at positive
    have product_zero : E.n 2 * (E.b * tt_transverseDot E.w (tt_u E)) = 0 := by
      linear_combination hA
    exact (mul_eq_zero.mp product_zero).resolve_right product_ne
  have p1 (s : Bool) : tt_p1 E s = 1/2 := by simp [tt_p1, nzero]
  have v : tt_violation E = E.b*|tt_transverseDot E.w (tt_u E)|/4 := by
    simp [tt_violation, delta_formula, tt_sign, p1, abs_mul, abs_of_nonneg valid.2.2.2.2.1,
      div_eq_mul_inv]
    ring
  have bw := valid.2.2.2.1
  have bu : tt_normSq (tt_u E) = 1 := by
    have diag := congrArg (fun M : tt_R3 => M 2 2) valid.2.1
    simp [Matrix.mul_apply, Fin.sum_univ_three, tt_normSq, tt_u] at diag ⊢
    nlinarith only [diag]
  have wu : 1-(tt_u E 2)^2 = tt_u E 0 ^ 2 + tt_u E 1 ^ 2 := by
    unfold tt_normSq at bu
    linarith
  have ww : 1-(E.w 2)^2 = E.w 0 ^ 2 + E.w 1 ^ 2 := by
    unfold tt_normSq at bw
    linarith
  have cs : |tt_transverseDot E.w (tt_u E)| ≤
      Real.sqrt (1-(tt_u E 2)^2) * Real.sqrt (1-(E.w 2)^2) := by
    rw [wu, ww, mul_comm]
    exact transverse_abs_bound _ _ _ _
  have hb := valid.2.2.2.2.1
  have hb₁ : E.b ≤ 1 := by linarith [valid.2.2.2.2.2, abs_nonneg E.a]
  have vbound : tt_violation E ≤
      E.b * Real.sqrt (1-(tt_u E 2)^2) * Real.sqrt (1-(E.w 2)^2) / 4 := by
    rw [v, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cs hb) (by norm_num)
  have s1 : Real.sqrt (1-(tt_u E 2)^2) ≤ 1 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (tt_u E 2)]⟩
  have s2 : Real.sqrt (1-(E.w 2)^2) ≤ 1 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (E.w 2)]⟩
  refine ⟨nzero, p1, v, vbound, vbound.trans ?_⟩
  have bs : E.b * Real.sqrt (1-(tt_u E 2)^2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left s1 hb).trans (by simpa using hb₁)
  have bs' := mul_le_mul bs s2 (Real.sqrt_nonneg _) (by norm_num)
  linarith

private theorem scalarGuessBound (x y b v : ℝ)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1/4)
    (h : (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2)) :
    (1+x)*(2-b+b*y)/8 ≤ tt_optimalGuess v := by
  let z := 1 - b + b*y
  have hz : 0 ≤ z := by dsimp [z]; nlinarith [mul_nonneg hb hy]
  have hz₁ : z ≤ 1 := by dsimp [z]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hy₁)]
  have xgap : 0 ≤ 1 - x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) hx]
  have zgap : 0 ≤ 1 - z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz₁) hz]
  have absorb : b^2 * (1-y^2) ≤ 1-z^2 := by
    have nonneg : 0 ≤ 2*b*(1-b)*(1-y) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) (sub_nonneg.mpr hb₁))
        (sub_nonneg.mpr hy₁)
    dsimp [z]
    nlinarith only [nonneg]
  have h' : (4*v)^2 ≤ (1-x^2)*(1-z^2) := by
    apply h.trans
    calc
      _ = (1-x^2) * (b^2 * (1-y^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left absorb xgap
  have avg_nonneg : 0 ≤ 1 - (x^2+z^2)/2 := by linarith
  have avg_square : (1-x^2)*(1-z^2) ≤ (1-(x^2+z^2)/2)^2 := by
    nlinarith only [sq_nonneg (x^2-z^2)]
  have av : 4*v ≤ 1-(x^2+z^2)/2 :=
    (sq_le_sq₀ (by linarith) avg_nonneg).mp (h'.trans avg_square)
  have radicand : 0 ≤ 1-4*v := by linarith
  let s := Real.sqrt (1-4*v)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s^2 = 1-4*v := Real.sq_sqrt radicand
  have product : x*z ≤ s^2 := by nlinarith only [av, hs_sq, sq_nonneg (x-z)]
  have sum_square : (x+z)^2 ≤ (2*s)^2 := by nlinarith only [av, hs_sq, sq_nonneg (x-z)]
  have sum_le : x+z ≤ 2*s :=
    (sq_le_sq₀ (add_nonneg hx hz) (by positivity)).mp sum_square
  rw [show 2-b+b*y = 1+z by dsimp [z]; ring]
  change (1+x)*(1+z)/8 ≤ (1+s)^2/8
  nlinarith only [product, sum_le]


open scoped Matrix

private noncomputable def tt_angleModel (θ : ℝ) : tt_Experiment :=
  let c := Real.cos θ
  let s := Real.sin θ
  { n := 0
    R := !![c,0,s; 0,1,0; -s,0,c]
    w := ![-s,0,c]
    a := 0
    b := 1 }


private theorem validRotation (θ : ℝ) : tt_Valid (tt_angleModel θ) := by
  have identity := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tt_angleModel, tt_normSq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tt_angleModel, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith
  · simp [tt_angleModel, Matrix.det_fin_three]
    nlinarith
  · simp [tt_angleModel, tt_normSq]
  · simp [tt_angleModel]
  · simp [tt_angleModel]

private theorem rotationMarginalA (θ : ℝ) : tt_A (tt_angleModel θ) := by
  intro s
  cases s <;>
    simp [tt_p23, tt_p2, tt_p3, tt_transition23, tt_dot3, tt_r, tt_t,
      tt_angleModel, tt_sign] <;> ring

private theorem rotationMarginalB (θ : ℝ) : tt_B (tt_angleModel θ) := by
  intro s t
  cases s <;> cases t <;>
    simp [tt_p123, tt_p12, tt_p1, tt_p23, tt_p2, tt_transition12, tt_transition23,
      tt_r, tt_t, tt_u, tt_angleModel, tt_sign] <;> ring

private theorem rotationMarginalD (θ : ℝ) : tt_D (tt_angleModel θ) := by
  intro s
  cases s <;>
    simp [tt_p13, tt_p1, tt_p3, tt_dot3, tt_r, tt_t, tt_u, tt_angleModel, tt_sign] <;> ring

private theorem rotationTriple (θ : ℝ) (s₁ s₂ s₃ : Bool) :
    tt_p123 (tt_angleModel θ) s₁ s₂ s₃ =
      (1+tt_sign s₁*tt_sign s₂*Real.cos θ)*(1+tt_sign s₂*tt_sign s₃*Real.cos θ)/8 := by
  simp [tt_p123, tt_p12, tt_p1, tt_transition12, tt_transition23, tt_u, tt_angleModel]
  ring

private theorem rotationViolation (θ : ℝ) :
    tt_violation (tt_angleModel θ) = (Real.sin θ)^2/4 := by
  have h₁ : 0 ≤ (Real.sin θ)^2/4 := by positivity
  have delta (s t : Bool) :
      tt_delta (tt_angleModel θ) s t = tt_sign s * tt_sign t * ((Real.sin θ)^2/4) := by
    cases s <;> cases t <;>
      simp [tt_delta, tt_p123, tt_p12, tt_p13, tt_p1, tt_transition12, tt_transition23,
        tt_dot3, tt_u, tt_angleModel, tt_sign] <;> ring
  simp [tt_violation, delta, tt_sign, abs_of_nonneg h₁]

private theorem rotationGuess (θ : ℝ) :
    tt_guess (tt_angleModel θ) = (1+|Real.cos θ|)^2/8 := by
  have factor (s t : Bool) : 1 + tt_sign s * tt_sign t * Real.cos θ ≤ 1 + |Real.cos θ| := by
    cases s <;> cases t <;> simp [tt_sign, le_abs_self, neg_le_abs]
  have nonneg (s t : Bool) : 0 ≤ 1 + tt_sign s * tt_sign t * Real.cos θ := by
    have lo := Real.neg_one_le_cos θ
    have hi := Real.cos_le_one θ
    cases s <;> cases t <;> simp [tt_sign] <;> linarith
  unfold tt_guess
  apply le_antisymm
  · apply Finset.sup'_le
    intro s _
    rw [tt_probability, rotationTriple, pow_two]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (factor _ _) (factor _ _) (nonneg _ _) (by positivity)) (by norm_num)
  · by_cases hc : 0 ≤ Real.cos θ
    · have h := Finset.le_sup' (tt_probability (tt_angleModel θ))
        (by simp : (true, true, true) ∈ (Finset.univ : Finset tt_String3))
      simp [tt_probability, rotationTriple, tt_sign, abs_of_nonneg hc, pow_two] at h ⊢
    · have h := Finset.le_sup' (tt_probability (tt_angleModel θ))
        (by simp : (true, false, true) ∈ (Finset.univ : Finset tt_String3))
      simp [tt_probability, rotationTriple, tt_sign, abs_of_neg (lt_of_not_ge hc), pow_two] at h ⊢


private theorem entropyIdentity (v : ℝ) : tt_entropyBound v = tt_statedEntropy v := by
  have positive : 0 < 1 + Real.sqrt (1 - 4*v) := by positivity
  have log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eight : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ (3:ℕ) by norm_num, Real.log_pow]
    norm_num
  unfold tt_entropyBound tt_statedEntropy tt_optimalGuess
  rw [Real.log_div (pow_ne_zero _ positive.ne') (by norm_num), Real.log_pow, eight]
  push_cast
  field_simp [log_pos.ne']
  ring

private theorem probabilitySumOne (E : tt_Experiment) :
    (∑ q : tt_String3, tt_probability E q) = 1 := by
  simp [Fintype.sum_prod_type, tt_probability, tt_p123, tt_p12, tt_p1,
    tt_transition12, tt_transition23, tt_sign]
  ring

private theorem guessPositive (E : tt_Experiment) : 0 < tt_guess E := by
  by_contra! tooSmall
  have each (q : tt_String3) : tt_probability E q ≤ 0 := by
    have h : tt_probability E q ≤ tt_guess E := by
      exact Finset.le_sup' _ (Finset.mem_univ q)
    exact h.trans tooSmall
  have summed : (∑ q : tt_String3, tt_probability E q) ≤ 0 :=
    Finset.sum_nonpos (fun q _ => each q)
  rw [probabilitySumOne] at summed
  norm_num at summed

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro E valid A B D pos
    obtain ⟨_, first, _, vbound, vmax⟩ := uniform_outcome_bounds E valid A B D pos
    have hb := valid.2.2.2.2.1
    have hab := valid.2.2.2.2.2
    have hb₁ : E.b ≤ 1 := by linarith [abs_nonneg E.a]
    have wm := valid.2.2.2.1
    have um : tt_normSq (tt_u E) = 1 := by
      have diag := congrArg (fun M : tt_R3 => M 2 2) valid.2.1
      simp [Matrix.mul_apply, Fin.sum_univ_three, tt_normSq, tt_u] at diag ⊢
      nlinarith only [diag]
    have u₁ : |tt_u E 2| ≤ 1 := by
      rw [abs_le]
      unfold tt_normSq at um
      constructor <;> nlinarith [sq_nonneg (tt_u E 0), sq_nonneg (tt_u E 1)]
    have w₁ : |E.w 2| ≤ 1 := by
      rw [abs_le]
      unfold tt_normSq at wm
      constructor <;> nlinarith [sq_nonneg (E.w 0), sq_nonneg (E.w 1)]
    have u_sq : 0 ≤ 1 - (tt_u E 2)^2 := by unfold tt_normSq at um; nlinarith
    have w_sq : 0 ≤ 1 - (E.w 2)^2 := by unfold tt_normSq at wm; nlinarith
    have square_bound : (4 * tt_violation E)^2 ≤
        E.b^2*(1-|tt_u E 2|^2)*(1-|E.w 2|^2) := by
      have lin : 4 * tt_violation E ≤
          E.b * Real.sqrt (1-(tt_u E 2)^2) * Real.sqrt (1-(E.w 2)^2) := by linarith
      have raw := (sq_le_sq₀ (by linarith) (by positivity)).mpr lin
      simpa only [mul_pow, Real.sq_sqrt u_sq, Real.sq_sqrt w_sq, sq_abs] using raw
    have sharp := scalarGuessBound |tt_u E 2| |E.w 2| E.b (tt_violation E)
      (abs_nonneg _) u₁ (abs_nonneg _) w₁ hb hb₁ pos.le vmax square_bound
    have guess : tt_guess E ≤ tt_optimalGuess (tt_violation E) := by
      apply Finset.sup'_le
      rintro ⟨s₁,s₂,s₃⟩ _
      have firstFactor : 1 + tt_sign s₁*tt_sign s₂*tt_u E 2 ≤ 1+|tt_u E 2| := by
        cases s₁ <;> cases s₂ <;> simp [tt_sign, le_abs_self, neg_le_abs]
      have lastFactor : 1 + tt_sign s₃*E.a + tt_sign s₂*tt_sign s₃*E.b*E.w 2 ≤
          2-E.b+E.b*|E.w 2| := by
        have ap := le_abs_self E.a
        have am := neg_le_abs E.a
        have wp := mul_le_mul_of_nonneg_left (le_abs_self (E.w 2)) hb
        have wn := mul_le_mul_of_nonneg_left (neg_le_abs (E.w 2)) hb
        cases s₂ <;> cases s₃ <;> simp [tt_sign] <;> linarith
      have last_nonneg : 0 ≤ 1 + tt_sign s₃*E.a + tt_sign s₂*tt_sign s₃*E.b*E.w 2 := by
        have ap := le_abs_self E.a
        have am := neg_le_abs E.a
        have wp := mul_le_mul_of_nonneg_left ((abs_le.mp w₁).1) hb
        have wn := mul_le_mul_of_nonneg_left ((abs_le.mp w₁).2) hb
        cases s₂ <;> cases s₃ <;> simp [tt_sign] <;> linarith
      have basic := mul_le_mul firstFactor lastFactor last_nonneg
        (by positivity : 0 ≤ 1 + |tt_u E 2|)
      apply le_trans _ sharp
      have formula :
          tt_probability E (s₁,s₂,s₃) =
          (1+tt_sign s₁*tt_sign s₂*tt_u E 2) *
          (1+tt_sign s₃*E.a+tt_sign s₂*tt_sign s₃*E.b*E.w 2) / 8 := by
        simp only [tt_probability, tt_p123, tt_p12, first, tt_transition12, tt_transition23]
        ring
      rw [formula]
      exact div_le_div_of_nonneg_right basic (by norm_num)
    refine ⟨guess, ?_⟩
    rw [← entropyIdentity, tt_entropyBound, tt_minimumEntropy]
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (guessPositive E) guess)) (Real.log_nonneg (by norm_num))
  · intro v pos cap
    have input : 0 ≤ 4*v := by linarith
    have upper : 4*v ≤ 1 := by linarith
    have sq := Real.sq_sqrt input
    let θ := Real.arcsin (Real.sqrt (4*v))
    have sin : Real.sin θ = Real.sqrt (4*v) :=
      Real.sin_arcsin (by have := Real.sqrt_nonneg (4*v); linarith)
        ((Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using upper⟩)
    have vr : tt_violation (tt_angleModel θ) = v := by
      rw [rotationViolation, sin, sq]
      ring
    have equality : tt_guess (tt_angleModel θ) = tt_optimalGuess v := by
      rw [rotationGuess, tt_optimalGuess]
      have arg : 1-4*v = (Real.cos θ)^2 := by
        have ident := Real.sin_sq_add_cos_sq θ
        rw [sin, sq] at ident
        linarith
      rw [arg, Real.sqrt_sq_eq_abs]
    refine ⟨tt_angleModel θ, validRotation θ, rotationMarginalA θ, rotationMarginalB θ,
      rotationMarginalD θ, vr, equality, ?_⟩
    rw [tt_minimumEntropy, equality, ← tt_entropyBound, entropyIdentity]
