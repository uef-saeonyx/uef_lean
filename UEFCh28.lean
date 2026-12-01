/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 28, line by line, in Lean 4 with Mathlib
  ξ₄ — Boundedness

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 28, ll. 7715–8011: Phase I (Definition 1,
  Lemmas 1.1–1.2); Phase II (Definitions 2–3, Theorem ξ₄.2.1); Phase III (Stone's Theorem, built in
  UEFStone.lean); Phase IV (Theorems ξ₄.4.1, ξ₄.4.2, the Gamma factor); Phase V; Phase VI
  (Theorem ξ₄.6); Theorem ξ₄.5; 28.8, the summary.

  Every line is here with its line number. A line the text derives is proved, and so are two
  lines it cites that Mathlib does not state in this form, constructed here from Mathlib's Smith
  normal form for submodules: the index of the image lattice is |det Δ| (ll. 7737–7738) and the
  factorization Δ = U·diag(d)·V (l. 7743). The text's other cited
  lines enter by their line numbers, as stated: Fourier inversion (ll. 7771–7772), the
  non-vanishing of an exponential sum off a discrete set (ll. 7777–7778), the spectral theorem
  (l. 7948), the Weil explicit formula [80, 94] (l. 7871), the Hadamard factorization [93]
  (l. 7928), and the line the text marks [M], Ξ = 0 ⟹ ξ₄ = 0 (l. 7967).
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFGlobal
import UEFRiemann
import UEFStone

open Complex Real Filter Topology Set MeasureTheory

namespace UEF.Ch28

open UEF.Riemann

/-! ## Phase I: the algebraic foundation (ll. 7721–7752) -/

/-- ll. 7724–7731 — Definition 1 and Lemma 1.1: w_Δ = [Λ : Δ(Λ)], and w_{Δ₁∘Δ₂} = w_{Δ₁}·w_{Δ₂}
    (tower property; Δ₁ injective), for transports of finite index. -/
theorem lemma_1_1 {r : ℕ} (T₁ T₂ : UEF.Global.Transport r) :
    UEF.Global.w (T₁.Δ * T₂.Δ) = UEF.Global.w T₁.Δ * UEF.Global.w T₂.Δ :=
  UEF.Global.lemma_1_1 T₁ T₂

/-- l. 7738 — Lemma 1.2, Step 1: w_Δ = |det Δ| = 1 exactly when Δ ∈ GL(Λ). -/
theorem step1 {r : ℕ} (Δ : Matrix (Fin r) (Fin r) ℤ) : weight Δ = 1 ↔ IsUnit Δ :=
  weight_one_iff Δ

/-- ll. 7739–7741 — Step 2: prime weight ⇒ irreducible. -/
theorem step2 {r : ℕ} (Δ : Matrix (Fin r) (Fin r) ℤ) (hp : (weight Δ).Prime) : Irred Δ :=
  prime_irreducible Δ hp

/-- ll. 7742–7747 — Step 3: composite weight ⇒ reducible. With Δ = U·diag(d)·V (Smith normal form,
    l. 7743) and U, V ∈ GL(Λ), d₁⋯d_r = ±m; a prime q | m dividing d_j gives
    Δ₁ = U·diag(1, …, q, …, 1), Δ₂ = diag(d₁, …, d_j/q, …, d_r)·V have weights q > 1 and m/q > 1,
    so neither is an automorphism. -/
theorem step3 {r : ℕ} (Δ U V : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) (q : ℕ) (j : Fin r)
    (hU : IsUnit U) (l7743 : Δ = U * Matrix.diagonal d * V)
    (hq : q.Prime) (hqd : (q : ℤ) ∣ d j) (hm : ¬ (weight Δ).Prime) :
    ∃ Δ₁ Δ₂ : Matrix (Fin r) (Fin r) ℤ, Δ = Δ₁ * Δ₂ ∧ ¬IsUnit Δ₁ ∧ ¬IsUnit Δ₂ := by
  obtain ⟨k, hk⟩ := hqd
  set D₁ : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun i => if i = j then (q : ℤ) else 1
  set D₂ : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun i => if i = j then k else d i
  have hD : Matrix.diagonal d = D₁ * D₂ := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases h : i = j
    · subst h
      simp [hk]
    · simp [h]
  refine ⟨U * D₁, D₂ * V, by rw [l7743, hD]; simp only [Matrix.mul_assoc], ?_, ?_⟩
  · intro hu
    have hw : weight (U * D₁) = q := by
      rw [UEF.Riemann.lemma_1_1, (weight_one_iff U).mpr hU, one_mul]
      simp [weight, D₁, Matrix.det_diagonal, Finset.prod_ite_eq']
    rw [← weight_one_iff, hw] at hu
    exact hq.one_lt.ne' hu
  · intro hu
    have hw := UEF.Riemann.lemma_1_1 (U * D₁) (D₂ * V)
    have hΔ : U * D₁ * (D₂ * V) = Δ := by rw [l7743, hD]; simp only [Matrix.mul_assoc]
    rw [hΔ, (weight_one_iff _).mpr hu, mul_one] at hw
    have hq1 : weight (U * D₁) = q := by
      rw [UEF.Riemann.lemma_1_1, (weight_one_iff U).mpr hU, one_mul]
      simp [weight, D₁, Matrix.det_diagonal, Finset.prod_ite_eq']
    rw [hq1] at hw
    exact hm (hw ▸ hq)

/-- ll. 7736–7738 — Lemma 1.2, Step 1: fix a basis, so Δ is an integer r × r matrix; with det Δ ≠ 0 the
    index of the image lattice is w_Δ = [Λ : Δ(Λ)] = |det Δ|. Constructed from Mathlib's Smith normal
    form for submodules. -/
theorem index_eq_natAbs_det {r : ℕ} (Δ : Matrix (Fin r) (Fin r) ℤ) (hΔ : Δ.det ≠ 0) :
    (LinearMap.range (Matrix.mulVecLin Δ)).toAddSubgroup.index = Δ.det.natAbs := by
  classical
  set L := Matrix.mulVecLin Δ with hLdef
  have hdet : LinearMap.det L = Δ.det := by rw [hLdef, ← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hinj : Function.Injective L := by
    intro v w h
    simp only [hLdef, Matrix.mulVecLin_apply] at h
    have h2 : Δ.adjugate.mulVec (Δ.mulVec v) = Δ.adjugate.mulVec (Δ.mulVec w) := by rw [h]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact smul_right_injective _ hΔ h2
  set N := LinearMap.range L
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin r))
  let e : (Fin r → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective L hinj
  have hn : n = r := by
    have h1 := Module.finrank_eq_card_basis snf.bN
    have h2 := e.finrank_eq
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at h1 h2
    omega
  subst hn
  have hidx : N.toAddSubgroup.index = ∏ i, (snf.a i).natAbs := by
    rw [snf.toAddSubgroup_index_eq_ite, if_pos (by simp)]
    simp [Ideal.span_singleton_toAddSubgroup_eq_zmultiples, Int.index_zmultiples]
  have hf : Function.Bijective snf.f :=
    ⟨snf.f.injective, Finite.injective_iff_surjective.mp snf.f.injective⟩
  set σ := Equiv.ofBijective snf.f hf
  set b' : Basis (Fin n) ℤ (Fin n → ℤ) := snf.bM.reindex σ.symm
  have hb' : ∀ i, b' i = snf.bM (snf.f i) := by
    intro i
    simp [b', σ]
  set c : Basis (Fin n) ℤ (Fin n → ℤ) := snf.bN.map e.symm
  have hc : ∀ i, L (c i) = snf.a i • b' i := by
    intro i
    have h1 : e (c i) = snf.bN i := by simp [c]
    have h2 : L (c i) = (e (c i) : Fin n → ℤ) := rfl
    rw [h2, h1, snf.snf i, hb']
  set D := b'.constr ℤ (fun i => snf.a i • b' i) with hDdef
  set P := c.equiv b' (Equiv.refl _)
  have hL : L = D ∘ₗ (P : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) := by
    refine c.ext fun i => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, P,
      Basis.equiv_apply, Equiv.refl_apply, D, Basis.constr_basis, hc]
  have hD : LinearMap.det D = ∏ i, snf.a i := by
    rw [← LinearMap.det_toMatrix b']
    have : LinearMap.toMatrix b' b' D = Matrix.diagonal snf.a := by
      ext i j
      rw [LinearMap.toMatrix_apply, hDdef, Basis.constr_basis, _root_.map_smul, Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [this, Matrix.det_diagonal]
  have hP : IsUnit (LinearMap.det (P : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))) :=
    LinearEquiv.isUnit_det' P
  rw [hidx, ← hdet, hL, LinearMap.det_comp, hD, Int.natAbs_mul,
    Int.isUnit_iff_natAbs_eq.mp hP, mul_one]
  exact (map_prod Int.natAbsHom snf.a Finset.univ).symm

/-- l. 7743 — the Smith normal form, as Step 3 uses it: Δ = U·diag(d)·V with U, V ∈ GL(Λ).
    Constructed from Mathlib's Smith normal form for submodules. -/
theorem snf_factor {r : ℕ} (Δ : Matrix (Fin r) (Fin r) ℤ) (hΔ : Δ.det ≠ 0) :
    ∃ (U V : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ), IsUnit U ∧ IsUnit V ∧
      Δ = U * Matrix.diagonal d * V := by
  classical
  set L := Matrix.mulVecLin Δ with hLdef
  have hdet : LinearMap.det L = Δ.det := by rw [hLdef, ← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hinj : Function.Injective L := by
    intro v w h
    simp only [hLdef, Matrix.mulVecLin_apply] at h
    have h2 : Δ.adjugate.mulVec (Δ.mulVec v) = Δ.adjugate.mulVec (Δ.mulVec w) := by rw [h]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact smul_right_injective _ hΔ h2
  set N := LinearMap.range L
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin r))
  let e : (Fin r → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective L hinj
  have hn : n = r := by
    have h1 := Module.finrank_eq_card_basis snf.bN
    have h2 := e.finrank_eq
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at h1 h2
    omega
  subst hn
  have hidx : N.toAddSubgroup.index = ∏ i, (snf.a i).natAbs := by
    rw [snf.toAddSubgroup_index_eq_ite, if_pos (by simp)]
    simp [Ideal.span_singleton_toAddSubgroup_eq_zmultiples, Int.index_zmultiples]
  have hf : Function.Bijective snf.f :=
    ⟨snf.f.injective, Finite.injective_iff_surjective.mp snf.f.injective⟩
  set σ := Equiv.ofBijective snf.f hf
  set b' : Basis (Fin n) ℤ (Fin n → ℤ) := snf.bM.reindex σ.symm
  have hb' : ∀ i, b' i = snf.bM (snf.f i) := by
    intro i
    simp [b', σ]
  set c : Basis (Fin n) ℤ (Fin n → ℤ) := snf.bN.map e.symm
  have hc : ∀ i, L (c i) = snf.a i • b' i := by
    intro i
    have h1 : e (c i) = snf.bN i := by simp [c]
    have h2 : L (c i) = (e (c i) : Fin n → ℤ) := rfl
    rw [h2, h1, snf.snf i, hb']
  set D := b'.constr ℤ (fun i => snf.a i • b' i) with hDdef
  set P := c.equiv b' (Equiv.refl _)
  have hL : L = D ∘ₗ (P : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) := by
    refine c.ext fun i => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, P,
      Basis.equiv_apply, Equiv.refl_apply, D, Basis.constr_basis, hc]
  have hD : LinearMap.det D = ∏ i, snf.a i := by
    rw [← LinearMap.det_toMatrix b']
    have : LinearMap.toMatrix b' b' D = Matrix.diagonal snf.a := by
      ext i j
      rw [LinearMap.toMatrix_apply, hDdef, Basis.constr_basis, _root_.map_smul, Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [this, Matrix.det_diagonal]
  have hdiag : LinearMap.toMatrix b' b' D = Matrix.diagonal snf.a := by
    ext i j
    rw [LinearMap.toMatrix_apply, hDdef, Basis.constr_basis, _root_.map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  set std := Pi.basisFun ℤ (Fin n)
  have hD' : LinearMap.toMatrix' D = std.toMatrix b' * Matrix.diagonal snf.a * b'.toMatrix std := by
    rw [← hdiag, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, LinearMap.toMatrix_eq_toMatrix']
  have hΔeq : Δ = LinearMap.toMatrix' L := by
    rw [hLdef, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  refine ⟨std.toMatrix b', b'.toMatrix std * LinearMap.toMatrix' (P : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)),
    snf.a, ?_, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Basis.toMatrix_mul_toMatrix_flip std b'))
  · refine IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Basis.toMatrix_mul_toMatrix_flip b' std))) ?_
    rw [Matrix.isUnit_iff_isUnit_det, LinearMap.det_toMatrix']
    exact LinearEquiv.isUnit_det' P
  · rw [hΔeq, hL, LinearMap.toMatrix'_comp, hD']
    simp only [Matrix.mul_assoc]

/-- ll. 7736–7738 — Step 1: for a transport of finite index, w_Δ = [Λ : Δ(Λ)] = |det Δ|. -/
theorem step1_weight {r : ℕ} (T : UEF.Global.Transport r) : UEF.Global.w T.Δ = weight T.Δ := by
  have hd : T.Δ.det ≠ 0 := UEF.Global.det_ne_zero T
  rw [weight, ← index_eq_natAbs_det T.Δ hd]
  rfl

/-- ll. 7742–7747 — Step 3, in full: a transport of composite weight m > 1 factors into two
    non-automorphisms. By the Smith normal form Δ = U·diag(d)·V, m = |d₁⋯d_r|; the least prime
    factor q of m divides some d_j, and Step 3 applies. -/
theorem step3_full {r : ℕ} (Δ : Matrix (Fin r) (Fin r) ℤ) (hm1 : 1 < weight Δ)
    (hm : ¬(weight Δ).Prime) :
    ∃ Δ₁ Δ₂ : Matrix (Fin r) (Fin r) ℤ, Δ = Δ₁ * Δ₂ ∧ ¬IsUnit Δ₁ ∧ ¬IsUnit Δ₂ := by
  have hd : Δ.det ≠ 0 := by
    intro h
    simp [weight, h] at hm1
  obtain ⟨U, V, d, hU, hV, hΔ⟩ := snf_factor Δ hd
  set q := (weight Δ).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ weight Δ := Nat.minFac_dvd _
  have hw : weight Δ = (∏ i, d i).natAbs := by
    have hUd := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have hVd := (Matrix.isUnit_iff_isUnit_det V).mp hV
    rw [weight, hΔ, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul,
      Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp hUd, Int.isUnit_iff_natAbs_eq.mp hVd]
    ring
  have hqd : (q : ℤ) ∣ ∏ i, d i := by
    rw [Int.natCast_dvd]
    rw [← hw]
    exact hqm
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff_prime_int.mp hq) d).mp hqd
  exact step3 Δ U V d q j hU hΔ hq hj hm

/-- ll. 7748–7752 — Steps 4–5: Δ is irreducible exactly when w_Δ is prime, and every prime p is the
    weight of Δ_p = diag(p, 1, …, 1): the classes of irreducible transports are in bijection with the
    rational primes. -/
theorem step5 (r p : ℕ) :
    weight (Matrix.diagonal fun i : Fin (r + 1) => if i = 0 then (p : ℤ) else 1) = p :=
  prime_transport r p

/-! ## Phase II: construction of the RKHS (ll. 7753–7784) -/

/-- ll. 7754–7755 — Definition 2: δ_Δ = log w_Δ, and δ_{Δ₁∘Δ₂} = δ_{Δ₁} + δ_{Δ₂}. -/
theorem definition_2 {r : ℕ} (Δ₁ Δ₂ : Matrix (Fin r) (Fin r) ℤ) (h₁ : weight Δ₁ ≠ 0)
    (h₂ : weight Δ₂ ≠ 0) :
    Real.log (weight (Δ₁ * Δ₂)) = Real.log (weight Δ₁) + Real.log (weight Δ₂) :=
  defect_adds Δ₁ Δ₂ h₁ h₂

/-- ll. 7757–7763 — Definition 3: K(x) = exp(−|x|/2), K(x, y) = K(x − y). -/
noncomputable def K (x : ℝ) : ℝ := Real.exp (-(|x| / 2))

theorem K_zero : K 0 = 1 := by simp [K]

theorem K_even (x : ℝ) : K (-x) = K x := by simp [K, abs_neg]

/-- ll. 7769–7770 — Theorem ξ₄.2.1, Step 1: ∫₀^∞ e^{−ax}cos(tx) dx = a/(a² + t²) for a > 0. -/
theorem laplace_cos (a t : ℝ) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * Real.cos (t * x) = a / (a ^ 2 + t ^ 2) := by
  have hden : 0 < a ^ 2 + t ^ 2 := by positivity
  set F : ℝ → ℝ := fun x => Real.exp (-a * x) * (t * Real.sin (t * x) - a * Real.cos (t * x)) /
    (a ^ 2 + t ^ 2)
  have hderiv : ∀ x, HasDerivAt F (Real.exp (-a * x) * Real.cos (t * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.exp (-a * x)) (Real.exp (-a * x) * (-a)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-a)).exp
    have h2 : HasDerivAt (fun x => t * Real.sin (t * x) - a * Real.cos (t * x))
        (t * (Real.cos (t * x) * t) - a * (-Real.sin (t * x) * t)) x := by
      have hs := ((hasDerivAt_id x).const_mul t).sin
      have hc := ((hasDerivAt_id x).const_mul t).cos
      simp only [id, mul_one] at hs hc
      exact (hs.const_mul t).sub (hc.const_mul a)
    have := (h1.mul h2).div_const (a ^ 2 + t ^ 2)
    convert this using 1
    field_simp
    ring
  have hint : IntegrableOn (fun x => Real.exp (-a * x) * Real.cos (t * x)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 ha).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hb : ∀ x, |t * Real.sin (t * x) - a * Real.cos (t * x)| ≤ |t| + |a| := by
      intro x
      calc |t * Real.sin (t * x) - a * Real.cos (t * x)|
          ≤ |t * Real.sin (t * x)| + |a * Real.cos (t * x)| := abs_sub _ _
        _ ≤ |t| + |a| := by
          rw [abs_mul, abs_mul]
          gcongr
          · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have he : Tendsto (fun x => Real.exp (-a * x)) atTop (𝓝 0) := by
      have : Tendsto (fun x => -a * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact Real.tendsto_exp_atBot.comp this
    have := (he.mul_const ((|t| + |a|) / (a ^ 2 + t ^ 2)))
    rw [zero_mul] at this
    refine squeeze_zero_norm (fun x => ?_) this
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb x) hden.le) (Real.exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun x _ => hderiv x) hint hlim]
  simp [F]
  field_simp

/-- ll. 7768–7770 — Step 1: with a = 1/2, 2 · (1/2)/((1/2)² + t²) = 1/(1/4 + t²). -/
theorem fourier_K (t : ℝ) : 2 * ((1 / 2) / ((1 / 2) ^ 2 + t ^ 2)) = 1 / (1 / 4 + t ^ 2) := by
  have : 0 < 1 / 4 + t ^ 2 := by positivity
  field_simp
  ring

/-- l. 7774 — Step 3 (mass): (1/2π)∫ dt/(1/4 + t²) = (1/2π)·π/(1/2) = 1. -/
theorem mass : 1 / (2 * π) * ∫ t : ℝ, 1 / (1 / 4 + t ^ 2) = 1 := by
  have h : ∀ t : ℝ, 1 / (1 / 4 + t ^ 2) = 4 * (1 + (2 * t) ^ 2)⁻¹ := by
    intro t
    have : 0 < 1 + (2 * t) ^ 2 := by positivity
    field_simp
    ring
  simp only [h]
  rw [integral_mul_left, Measure.integral_comp_mul_left (fun t => (1 + t ^ 2)⁻¹) 2,
    integral_univ_inv_one_add_sq, smul_eq_mul, show |(2 : ℝ)⁻¹| = 1 / 2 by norm_num]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- ll. 7775–7776 — Step 4: Σᵢⱼ cᵢ c̄ⱼ e^{it(xᵢ − xⱼ)} = |Σᵢ cᵢ e^{itxᵢ}|², at each t. -/
theorem gram_eq_normSq {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * Complex.exp (I * ((t : ℂ) * ((x i : ℂ) - (x j : ℂ)))) =
      ((Complex.normSq (∑ i, c i * Complex.exp (I * ((t : ℂ) * (x i : ℂ))))) : ℂ) := by
  set e : Fin n → ℂ := fun i => c i * Complex.exp (I * ((t : ℂ) * (x i : ℂ)))
  have he : ∀ i j, c i * (starRingEnd ℂ) (c j) * Complex.exp (I * ((t : ℂ) * ((x i : ℂ) - (x j : ℂ))))
      = e i * (starRingEnd ℂ) (e j) := by
    intro i j
    simp only [e, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    rw [show I * ((t : ℂ) * ((x i : ℂ) - (x j : ℂ))) =
        I * ((t : ℂ) * (x i : ℂ)) + -I * ((t : ℂ) * (x j : ℂ)) by ring, Complex.exp_add]
    ring
  simp only [he]
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, Finset.sum_mul_sum]

/-- ll. 7783–7784 — Step 5: the reproducing property and |f(y)| = |⟨f, K_y⟩| ≤ ‖f‖ K(0)^{1/2} = ‖f‖. -/
theorem reproducing_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f Ky : H)
    (hK : ‖Ky‖ ^ 2 = K 0) : ‖@inner ℂ _ _ f Ky‖ ≤ ‖f‖ := by
  rw [K_zero] at hK
  have h1 : ‖Ky‖ = 1 := by nlinarith [norm_nonneg Ky]
  calc ‖@inner ℂ _ _ f Ky‖ ≤ ‖f‖ * ‖Ky‖ := norm_inner_le_norm f Ky
    _ = ‖f‖ := by rw [h1, mul_one]

/-! ## Phase III: self-adjointness via Stone's Theorem (ll. 7785–7827) -/

/-- ll. 7790–7793 — Step 1: U(s)K_y(x) = K(x + s − y) = K_{y−s}(x). -/
theorem translate (x s y : ℝ) : K (x + s - y) = K (x - (y - s)) := by ring_nf

/-- ll. 7794–7796 — Step 2: ⟨U(s)K_a, U(s)K_b⟩ = K((a − s) − (b − s)) = K(a − b). -/
theorem translate_inner (a b s : ℝ) : K ((a - s) - (b - s)) = K (a - b) := by ring_nf

/-- ll. 7798–7799 — Step 2: U(s)U(t)K_y = K_{y−s−t} = U(s + t)K_y. -/
theorem translate_group (y s t : ℝ) : (y - t) - s = y - (s + t) := by ring

/-- ll. 7801–7802 — Step 2′: ‖U(s)K_y − K_y‖² = K(0) − 2Re K(s) + K(0) = 2(1 − e^{−|s|/2}) → 0. -/
theorem strong_continuity_kernel (s : ℝ) : K 0 - 2 * K s + K 0 = 2 * (1 - Real.exp (-(|s| / 2))) := by
  simp [K]
  ring

theorem strong_continuity_limit :
    Tendsto (fun s : ℝ => 2 * (1 - Real.exp (-(|s| / 2)))) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun s : ℝ => 2 * (1 - Real.exp (-(|s| / 2))) := by fun_prop
  simpa using h.tendsto 0

/-- ll. 7803–7807 — Step 2′: for a finite combination f_N with ‖f − f_N‖ < ε and U(s) an isometry,
    ‖U(s)f − f‖ < 2ε + ‖U(s)f_N − f_N‖. -/
theorem strong_continuity_extend {H : Type*} [NormedAddCommGroup H] (Us : H →+ H)
    (iso : ∀ g, ‖Us g‖ = ‖g‖) (f fN : H) (ε : ℝ) (h : ‖f - fN‖ < ε) :
    ‖Us f - f‖ < 2 * ε + ‖Us fN - fN‖ := by
  have e : Us f - f = Us (f - fN) + (Us fN - fN) + (fN - f) := by
    rw [map_sub]; abel
  calc ‖Us f - f‖ = ‖Us (f - fN) + (Us fN - fN) + (fN - f)‖ := by rw [e]
    _ ≤ ‖Us (f - fN)‖ + ‖Us fN - fN‖ + ‖fN - f‖ := norm_add₃_le
    _ = ‖f - fN‖ + ‖Us fN - fN‖ + ‖f - fN‖ := by rw [iso, norm_sub_rev fN f]
    _ < 2 * ε + ‖Us fN - fN‖ := by linarith

/-- ll. 7808–7822 — Step 3 (Stone's Theorem [88], constructed in UEFStone.lean): a strongly
    continuous one-parameter unitary group has a self-adjoint generator H on its dense domain,
    U(s) = exp(isH), and Spec(H) ⊂ ℝ. -/
theorem step3_stone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : UEF.Stone.UnitaryGroup E) :
    IsSelfAdjoint G.H ∧ G.Generates G.H ∧ ∀ μ ∈ UEF.Stone.Spec G.H, μ.im = 0 :=
  ⟨G.H_selfAdjoint, G.generates_H, G.spectrum_real⟩

/-! ## Phase IV: the transport determinant and the trace formula (ll. 7828–7923) -/

/-- ll. 7831–7836, 7849–7857 — Theorem ξ₄.4.1, Steps 3–6: for Re(s) > 1,
    det(I − L_s)⁻¹ = exp(Σ_{k≥1} Z_k(s)/k) = Π_p(1 − p^{−s})⁻¹ = ζ(s). -/
theorem theorem_xi4_4_1 (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (∑' k : ℕ, Z (k + 1) s / ((k + 1 : ℕ) : ℂ)) = riemannZeta s :=
  transport_determinant s hs

/-- ll. 7858–7863 — Step 7 (continuation): ζ is analytic on ℂ ∖ {1}; an analytic function there that
    equals ζ on Re(s) > 1 equals ζ everywhere it is defined (identity theorem). -/
theorem continuation (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {1}ᶜ)
    (h : ∀ s : ℂ, 1 < s.re → F s = riemannZeta s) : ∀ s, s ≠ 1 → F s = riemannZeta s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hFa : AnalyticOnNhd ℂ F {1}ᶜ := (analyticOnNhd_iff_differentiableOn hU).mpr hF
  have hZa : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
    (analyticOnNhd_iff_differentiableOn hU).mpr fun s hs =>
      (differentiableAt_riemannZeta hs).differentiableWithinAt
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hev : F =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.eventually_of_mem this fun s hs => h s hs
  intro s hs
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hZa hconn h2 hev hs

/-- l. 7873 — the completed ζ: ζ_c(s) = (1/2)s(s − 1)π^{−s/2}Γ(s/2)ζ(s), written through Mathlib's
    Λ₀ as ζ_c(s) = (1/2)(s(s − 1)Λ₀(s) + 1). -/
noncomputable def ζc (s : ℂ) : ℂ := (1 / 2) * (s * (s - 1) * completedRiemannZeta₀ s + 1)

/-- l. 7873 — for s ≠ 0, 1, ζ_c(s) = (1/2)s(s − 1)Λ(s), Λ(s) = π^{−s/2}Γ(s/2)ζ(s). -/
theorem ζc_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    ζc s = (1 / 2) * (s * (s - 1)) * completedRiemannZeta s := by
  rw [ζc, completedRiemannZeta_eq]
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

/-- l. 7874 — ζ_c is entire (the factor s(s − 1) cancels the poles) and ζ_c(s) = ζ_c(1 − s). -/
theorem ζc_entire_symm : Differentiable ℂ ζc ∧ ∀ s, ζc (1 - s) = ζc s := by
  refine ⟨?_, fun s => ?_⟩
  · unfold ζc
    exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
      differentiable_completedZeta₀).add_const 1).const_mul _
  · rw [ζc, ζc, completedRiemannZeta₀_one_sub]
    ring

/-- l. 7931 — ζ_c(0) = ζ_c(1) = 1/2. -/
theorem ζc_zero_one : ζc 0 = 1 / 2 ∧ ζc 1 = 1 / 2 := by
  simp [ζc]

/-- l. 7879 — Step 3: Φ(s) = h(−i(s − 1/2)); Φ(1/2 + ir) = h(r) and Φ(ρ) = h(γ_ρ). -/
theorem test_function (h : ℂ → ℂ) (r : ℝ) (ρ : ℂ) :
    h (-I * ((1 / 2 + I * r) - ((1 / 2 : ℝ) : ℂ))) = h r ∧
      h (-I * (ρ - ((1 / 2 : ℝ) : ℂ))) = h (γ ρ) := by
  refine ⟨?_, rfl⟩
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- ll. 7891–7893 — Step 6 (folding): for even h, Φ(1 − u) = Φ(u). -/
theorem fold (h : ℂ → ℂ) (heven : ∀ z, h (-z) = h z) (u : ℂ) :
    h (-I * ((1 - u) - 1 / 2)) = h (-I * (u - 1 / 2)) := by
  rw [← heven]
  congr 1
  ring

/-- ll. 7905–7906 — Step 7 (ii): 1/(1/2 + ir) + 1/(ir − 1/2) = 2ir/(−r² − 1/4), odd in r. -/
theorem pole_bracket (r : ℝ) :
    1 / (1 / 2 + I * r) + 1 / (I * r - 1 / 2) = 2 * I * r / (-(r : ℂ) ^ 2 - 1 / 4) := by
  have h1 : (1 / 2 + I * r) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (I * r - 1 / 2) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (-(r : ℂ) ^ 2 - 1 / 4) ≠ 0 := by
    rw [show (-(r : ℂ) ^ 2 - 1 / 4) = ((-r ^ 2 - 1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (ne_of_lt (by nlinarith [sq_nonneg r]) : (-r ^ 2 - 1 / 4 : ℝ) ≠ 0)
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  linear_combination (-2 * I * (r : ℂ) ^ 3) * I_sq

/-! ## Phase VI: the spectral bridge, and Theorem ξ₄.5 (ll. 7937–8011) -/

/-- ll. 7950–7951 — Theorem ξ₄.6, Step 3: γ_ρ = t − i(β − 1/2) is real exactly when β = 1/2. -/
theorem bridge_step3 (ρ : ℂ) : (γ ρ).im = 0 ↔ ρ.re = 1 / 2 := gamma_real_iff ρ

/-- ll. 7957–7962 — unitarity and the critical line: |e^{i(log p)γ_ρ}| = p^{β − 1/2}. -/
theorem unitarity_line (p : ℕ) (hp : 0 < p) (ρ : ℂ) :
    Complex.abs (Complex.exp (I * (Real.log p : ℂ) * γ ρ)) = (p : ℝ) ^ (ρ.re - 1 / 2) :=
  unitarity p hp ρ

/-- ll. 7964–7971 — Theorem ξ₄.5 (spectral reading): if every γ_ρ lies in Spec(H) for the Stone
    generator H, then, H being self-adjoint, Spec(H) ⊂ ℝ, so Im γ_ρ = −(β − 1/2) = 0 and β = 1/2. -/
theorem theorem_xi4_5_spectral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (G : UEF.Stone.UnitaryGroup E)
    (step3 : ∀ ρ, NontrivialZero ρ → γ ρ ∈ UEF.Stone.Spec G.H) :
    ∀ ρ, NontrivialZero ρ → ρ.re = 1 / 2 := fun ρ hρ =>
  (gamma_real_iff ρ).mp (G.spectrum_real _ (step3 ρ hρ))

/-- ll. 7967, 7972–7973, 8009–8011 — Theorem ξ₄.5: on the ground state Ξ = 0, ξ₄ = 0 [M]
    (l. 7967), and ξ₄ = sup|Re ρ − 1/2| = 0 places every non-trivial zero on Re s = 1/2. -/
theorem theorem_xi4_5 (l7967 : ξ₄ = 0) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  xi4_zero_iff.mp l7967

end UEF.Ch28
