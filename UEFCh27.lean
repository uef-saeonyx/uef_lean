/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 27, line by line, in Lean 4 with Mathlib
  ξ₃ — Causality

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 27, ll. 7626–7714: the Statement and setting;
  Part I, the master action (Steps 1–4); Part II, exact decoupling (Steps 5–7); Part III, the
  functional-analysis bound (Steps 8–11); Part IV, the Wightman axioms (Steps 12–15); 27.1, the
  summary.

  Every line is here with its line number. A line the text derives is proved: the Hodge star signs
  ** = −1 on 3-forms and ** = +1 on 2-forms in four Euclidean dimensions, the isometry of *, the
  gauge invariance of Tr(B ∧ F), the kinetic term of B, the completed square with the cancelled
  cross terms, the transverse mass term, the momentum-space kernel, the canonical normalization,
  the coercivity and the propagator, the asymptotic constant of Step 12, and the gap of Steps 14–15.
  The lines the text cites and does not derive — the Poincaré lemma (l. 7635), the Gaussian integral
  over b (l. 7655), the Bessel function asymptotics (ll. 7674–7676), the Osterwalder–Schrader
  reconstruction [83] (ll. 7679–7683) — and the lines it marks [M] or [P] (ll. 7641, 7686–7689) enter
  by their line numbers, as stated.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFChannels

open Real

namespace UEF.Ch27

/-! ## Forms on ℝ⁴ and the Hodge star (ll. 7629–7631) -/

/-- A form on ℝ⁴ at a point, by its coefficients on the basis e_I, I ⊆ {0, 1, 2, 3}; a k-form has
    coefficients only on the I with |I| = k. -/
abbrev Form4 := Finset (Fin 4) → ℝ

/-- the number of pairs (i, j) ∈ I × J with j < i: e_I ∧ e_J = (−1)^{inv(I,J)} e_{I ∪ J} for disjoint
    I, J -/
def inv (I J : Finset (Fin 4)) : ℕ := ((I ×ˢ J).filter fun p => p.2 < p.1).card

/-- the sign (−1)^{inv(I,J)} -/
def sgn (I J : Finset (Fin 4)) : ℤ := (-1) ^ inv I J

/-- l. 7629 — the Hodge star: *e_I = sgn(I, Iᶜ) e_{Iᶜ}, so e_I ∧ *e_I = vol. -/
def star (α : Form4) : Form4 := fun J => (sgn Jᶜ J : ℝ) * α Jᶜ

/-- ⟨α, β⟩ = Σ_I α_I β_I, the pointwise inner product of forms (α ∧ *β = ⟨α, β⟩ vol). -/
def ip (α β : Form4) : ℝ := ∑ I, α I * β I

theorem sgn_mul_sgn_one : ∀ J : Finset (Fin 4), J.card = 1 → sgn Jᶜ J * sgn J Jᶜ = -1 := by
  decide

theorem sgn_mul_sgn_three : ∀ J : Finset (Fin 4), J.card = 3 → sgn Jᶜ J * sgn J Jᶜ = -1 := by
  decide

theorem sgn_mul_sgn_two : ∀ J : Finset (Fin 4), J.card = 2 → sgn Jᶜ J * sgn J Jᶜ = 1 := by
  decide

theorem sgn_sq (I J : Finset (Fin 4)) : sgn I J * sgn I J = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem star_star_apply (α : Form4) (J : Finset (Fin 4)) :
    star (star α) J = ((sgn Jᶜ J * sgn J Jᶜ : ℤ) : ℝ) * α J := by
  simp only [star, compl_compl]
  push_cast
  ring

/-- ** = −1 on 1-forms in four Euclidean dimensions. -/
theorem star_star_one (α : Form4) (J : Finset (Fin 4)) (hJ : J.card = 1) :
    star (star α) J = -α J := by
  rw [star_star_apply, sgn_mul_sgn_one J hJ]
  simp

/-- l. 7636 — ** = −1 on 3-forms in four Euclidean dimensions. -/
theorem star_star_three (α : Form4) (J : Finset (Fin 4)) (hJ : J.card = 3) :
    star (star α) J = -α J := by
  rw [star_star_apply, sgn_mul_sgn_three J hJ]
  simp

/-- l. 7649 — ** = +1 on 2-forms in four Euclidean dimensions. -/
theorem star_star_two (α : Form4) (J : Finset (Fin 4)) (hJ : J.card = 2) :
    star (star α) J = α J := by
  rw [star_star_apply, sgn_mul_sgn_two J hJ]
  simp

/-- ll. 7630–7631 — the Hodge star is an isometry: ⟨*α, *β⟩ = ⟨α, β⟩. -/
theorem star_isometry (α β : Form4) : ip (star α) (star β) = ip α β := by
  unfold ip star
  have h : ∀ J : Finset (Fin 4),
      (sgn Jᶜ J : ℝ) * α Jᶜ * ((sgn Jᶜ J : ℝ) * β Jᶜ) = α Jᶜ * β Jᶜ := by
    intro J
    have h1 : ((sgn Jᶜ J : ℝ)) * (sgn Jᶜ J : ℝ) = 1 := by exact_mod_cast sgn_sq Jᶜ J
    calc (sgn Jᶜ J : ℝ) * α Jᶜ * ((sgn Jᶜ J : ℝ) * β Jᶜ)
        = ((sgn Jᶜ J : ℝ) * (sgn Jᶜ J : ℝ)) * (α Jᶜ * β Jᶜ) := by ring
      _ = α Jᶜ * β Jᶜ := by rw [h1, one_mul]
  simp only [h]
  exact Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ fun J => rfl

/-- l. 7630 — for forms of equal degree, α ∧ *β = β ∧ *α: ⟨α, β⟩ = ⟨β, α⟩. -/
theorem ip_symm (α β : Form4) : ip α β = ip β α := by
  unfold ip
  simp only [mul_comm]

/-- l. 7631 — the Hodge star commutes with the Laplacian, which on ℝ⁴ acts on each coefficient. -/
theorem star_comm_lapl (L : ℝ →ₗ[ℝ] ℝ) (α : Form4) :
    star (fun I => L (α I)) = fun J => L (star α J) := by
  funext J
  simp only [star]
  rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul]

/-! ## Part I: the master action (ll. 7632–7647) -/

/-- ll. 7633–7637 — Steps 1–2: A4, div S = 0, is d*S = 0, so *S is a closed 3-form; by the Poincaré
    lemma on the contractible ℝ⁴ (l. 7635) *S = dB for a 2-form B; applying * (** = −1),
    S = −*dB. -/
theorem step2 (S dB : Form4) (hS : ∀ J : Finset (Fin 4), J.card ≠ 1 → S J = 0)
    (l7635 : star S = dB) : S = fun J => -star dB J := by
  funext J
  rw [← l7635, star_star_apply]
  by_cases hJ : J.card = 1
  · rw [sgn_mul_sgn_one J hJ]
    simp
  · rw [hS J hJ]
    simp

/-- ll. 7641–7643 — Step 3: under a gauge transformation, F → gFg⁻¹ and B → gBg⁻¹ (per component),
    and Tr(B ∧ F) is invariant: Tr(gBg⁻¹ gFg⁻¹) = Tr(BF). -/
theorem gauge_invariant {N : Type*} [Fintype N] [DecidableEq N] (B F g : Matrix N N ℂ)
    (hg : IsUnit g.det) : Matrix.trace (g * B * g⁻¹ * (g * F * g⁻¹)) = Matrix.trace (B * F) := by
  have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg
  calc Matrix.trace (g * B * g⁻¹ * (g * F * g⁻¹))
      = Matrix.trace (g * (B * (g⁻¹ * g) * F) * g⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (g * (B * F) * g⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = Matrix.trace (g⁻¹ * (g * (B * F))) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (B * F) := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

section Hilbert

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- ll. 7644–7647 — Step 4: with d† the adjoint of d and Δ = dd† + d†d, the gauge d†B = 0 gives
    ΔB = d†dB and ⟨dB, dB⟩ = ⟨B, d†dB⟩ = ⟨B, ΔB⟩. -/
theorem step4 (d : V →ₗ[ℝ] W) (dstar : W →ₗ[ℝ] V) (d' : V →ₗ[ℝ] V) (d'star : V →ₗ[ℝ] V)
    (adj : ∀ x y, ⟪d x, y⟫ = ⟪x, dstar y⟫) (B : V) (gauge : d'star B = 0) :
    ⟪d B, d B⟫ = ⟪B, d' (d'star B) + dstar (d B)⟫ := by
  rw [gauge, map_zero, zero_add, adj]

/-- ll. 7660–7664 — Step 8: A = A_T + A_L with dA_L = 0, d†A_T = 0, ΔA_T = d†dA_T and d†Δ⁻¹ = Δ⁻¹d†:
    ⟨dA, Δ⁻¹dA⟩ = ⟨A_T, d†Δ⁻¹dA_T⟩ = ⟨A_T, Δ⁻¹d†dA_T⟩ = ⟨A_T, Δ⁻¹ΔA_T⟩ = ‖A_T‖². -/
theorem step8 (d : V →ₗ[ℝ] W) (dstar : W →ₗ[ℝ] V) (Δ : V →ₗ[ℝ] V) (ΔinvW : W →ₗ[ℝ] W)
    (ΔinvV : V →ₗ[ℝ] V) (adj : ∀ x y, ⟪d x, y⟫ = ⟪x, dstar y⟫)
    (comm : ∀ y, dstar (ΔinvW y) = ΔinvV (dstar y)) (inv : ∀ x, ΔinvV (Δ x) = x)
    (AT AL : V) (hL : d AL = 0) (hT : Δ AT = dstar (d AT)) :
    ⟪d (AT + AL), ΔinvW (d (AT + AL))⟫ = ‖AT‖ ^ 2 := by
  rw [map_add, hL, add_zero, adj, comm, ← hT, inv, real_inner_self_eq_norm_sq]

end Hilbert

/-! ## Part II: exact decoupling (ll. 7648–7658) -/

section Decoupling

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- ll. 7649–7654 — Steps 5–6: S_B(B) = (1/2κ²)⟨B, ΔB⟩ + iλ⟨B, *F⟩, with ⟨·,·⟩ symmetric bilinear and Δ
    symmetric with inverse Δ⁻¹. Set B = B₀ + b with B₀ = −iλκ²Δ⁻¹(*F): the cross terms cancel and
    S_B = (1/2κ²)⟨b, Δb⟩ + (λ²κ²/2)⟨*F, Δ⁻¹*F⟩. -/
theorem complete_square (β : LinearMap.BilinForm ℂ V) (hsymm : ∀ x y, β x y = β y x)
    (Δ Δinv : V →ₗ[ℂ] V) (hΔ : ∀ x y, β (Δ x) y = β x (Δ y)) (hinv : ∀ x, Δ (Δinv x) = x)
    (κ lam : ℂ) (hκ : κ ≠ 0) (f b : V) :
    let SB : V → ℂ := fun B => 1 / (2 * κ ^ 2) * β B (Δ B) + Complex.I * lam * β B f
    let B₀ : V := (-Complex.I * lam * κ ^ 2) • Δinv f
    SB (B₀ + b) = 1 / (2 * κ ^ 2) * β b (Δ b) + lam ^ 2 * κ ^ 2 / 2 * β f (Δinv f) := by
  intro SB B₀
  simp only [SB, B₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hinv]
  have h1 : β b f = β f b := hsymm b f
  have h2 : β (Δinv f) f = β f (Δinv f) := hsymm _ _
  have h3 : β b (Δ (Δinv f)) = β f b := by rw [hinv, hsymm]
  have h4 : β (Δinv f) (Δ b) = β f b := by rw [← hΔ, hinv]
  rw [hinv] at h3
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [h1, h2, h4]
  field_simp
  ring_nf
  rw [hI]
  ring

/-- ll. 7655–7658 — Step 7: * is an isometry commuting with Δ⁻¹, so ⟨*F, Δ⁻¹*F⟩ = ⟨F, Δ⁻¹F⟩. -/
theorem step7 (β : LinearMap.BilinForm ℂ V) (st Δinv : V →ₗ[ℂ] V) (iso : ∀ x y, β (st x) (st y) = β x y)
    (comm : ∀ x, Δinv (st x) = st (Δinv x)) (F : V) :
    β (st F) (Δinv (st F)) = β F (Δinv F) := by
  rw [comm, iso]

end Decoupling

/-! ## Part III: the functional-analysis bound (ll. 7659–7672) -/

/-- ll. 7665–7666 — Step 9: in momentum space ‖dA‖² gives p²δ − pp: Σ_{μ<ν}(p_μA_ν − p_νA_μ)²
    = p²|A|² − (p·A)² (here summed over all ordered pairs, which counts each twice). -/
theorem step9_curl (p A : Fin 4 → ℝ) :
    ∑ μ, ∑ ν, (p μ * A ν - p ν * A μ) ^ 2 / 2 = (∑ μ, p μ ^ 2) * (∑ μ, A μ ^ 2) - (∑ μ, p μ * A μ) ^ 2 := by
  simp only [Fin.sum_univ_four]
  ring

/-- ll. 7665–7667 — Step 9: the projector onto transverse fields is δ − pp/p²: the transverse part
    A_T = A − (p·A/p²)p has |A_T|² = |A|² − (p·A)²/p², and p·A_T = 0. -/
theorem step9_transverse (p A : Fin 4 → ℝ) (hp : ∑ μ, p μ ^ 2 ≠ 0) :
    let AT := fun μ => A μ - (∑ ν, p ν * A ν) / (∑ ν, p ν ^ 2) * p μ
    (∑ μ, p μ * AT μ = 0) ∧
      ∑ μ, AT μ ^ 2 = ∑ μ, A μ ^ 2 - (∑ μ, p μ * A μ) ^ 2 / ∑ μ, p μ ^ 2 := by
  intro AT
  simp only [AT, Fin.sum_univ_four] at hp ⊢
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- ll. 7666–7669 — Steps 9–10: with m_UEF = gλκ, λ²κ² = m²_UEF/g², so the quadratic action
    (1/2g²)‖dA‖² + (λ²κ²/2)‖A_T‖² has kernel (1/g²)[(p²δ − pp) + m²_UEF(δ − pp/p²)], and A = gÃ gives
    (1/2)‖dÃ‖² + (m²_UEF/2)‖Ã_T‖²: a vector field of mass m_UEF, positive when g, λ, κ > 0. -/
theorem step10 (g lam κ dA2 AT2 : ℝ) (hg : g ≠ 0) :
    1 / (2 * g ^ 2) * (g ^ 2 * dA2) + lam ^ 2 * κ ^ 2 / 2 * (g ^ 2 * AT2) =
      1 / 2 * dA2 + (g * lam * κ) ^ 2 / 2 * AT2 := by
  field_simp
  ring

theorem mass_pos (g lam κ : ℝ) (hg : 0 < g) (hl : 0 < lam) (hk : 0 < κ) : 0 < g * lam * κ := by
  positivity

/-- ll. 7670–7672 — Step 11 (coercivity): p²δ − pp ≥ 0 (Cauchy–Schwarz), so E[Ã] ≥ m²_UEF‖Ã_T‖², and
    the transverse propagator 1/(p² + m²_UEF) has no pole at p² = 0. -/
theorem step11 (p A : Fin 4 → ℝ) (m AT2 dA2 : ℝ)
    (hdA : dA2 = (∑ μ, p μ ^ 2) * (∑ μ, A μ ^ 2) - (∑ μ, p μ * A μ) ^ 2) (hm : 0 < m) :
    0 ≤ dA2 ∧ m ^ 2 * AT2 ≤ dA2 + m ^ 2 * AT2 ∧ 0 < (∑ μ, p μ ^ 2) + m ^ 2 := by
  have hcs : (∑ μ, p μ * A μ) ^ 2 ≤ (∑ μ, p μ ^ 2) * (∑ μ, A μ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p A
  have h0 : 0 ≤ dA2 := by rw [hdA]; linarith
  refine ⟨h0, by linarith, ?_⟩
  have : 0 ≤ ∑ μ, p μ ^ 2 := Finset.sum_nonneg fun μ _ => sq_nonneg _
  positivity

/-! ## Part IV: the Wightman axioms (ll. 7673–7689) -/

/-- ll. 7674–7676 — Step 12: with K₁(z) ~ √(π/(2z))e^{−z} (the Bessel asymptotics cited at l. 7675),
    |x|^{3/2}e^{m|x|}·(m/(4π²|x|))K₁(m|x|) → (m/(4π²))·√(π/(2m)) = √m/(2^{5/2}π^{3/2}). -/
theorem step12_constant (m : ℝ) (hm : 0 < m) :
    m / (4 * π ^ 2) * Real.sqrt (π / (2 * m)) = Real.sqrt m / (2 ^ ((5 : ℝ) / 2) * π ^ ((3 : ℝ) / 2)) := by
  have hπ : 0 < π := Real.pi_pos
  have e1 : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have e2 : π ^ ((3 : ℝ) / 2) = π * Real.sqrt π := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hπ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [e1, e2, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * m), Real.sqrt_mul (by norm_num)]
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
  field_simp
  rw [show m * Real.sqrt π * (4 * Real.sqrt 2 * (π * Real.sqrt π)) =
      4 * Real.sqrt 2 * π * m * (Real.sqrt π * Real.sqrt π) by ring,
    show Real.sqrt m * (4 * π ^ 2 * (Real.sqrt 2 * Real.sqrt m)) =
      4 * Real.sqrt 2 * π ^ 2 * (Real.sqrt m * Real.sqrt m) by ring,
    Real.mul_self_sqrt hπ.le, Real.mul_self_sqrt hm.le]
  ring

/-- ll. 7676–7678 — Step 12: decay as e^{−m|x|} gives connected correlations bounded by
    C exp(−Δ₀|x − y|) with Δ₀ ≥ m_UEF: for Δ₀ ≤ m, e^{−m r} ≤ e^{−Δ₀ r} for r ≥ 0. -/
theorem step12_decay (m Δ₀ r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (h : Δ₀ ≤ m) :
    C * Real.exp (-(m * r)) ≤ C * Real.exp (-(Δ₀ * r)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC

/-- ll. 7684–7689 — Steps 14–15 [M]: beyond quadratic order the causality channel bounds the theory:
    ξ₃ = max(0, m_UEF − Δ₀), and Ξ = 0 gives ξ₃ = 0, so Δ₀ ≥ m_UEF; with λ, κ > 0 [P] and g > 0,
    m_UEF = gλκ > 0: the ξ₃ gap Δ₀ ≥ m_UEF > 0. -/
theorem steps14_15 (g lam κ Δ₀ : ℝ) (hg : 0 < g) (hl : 0 < lam) (hk : 0 < κ)
    (ground : max 0 (g * lam * κ - Δ₀) = 0) : g * lam * κ ≤ Δ₀ ∧ 0 < g * lam * κ ∧ 0 < Δ₀ :=
  UEF.Channels.gap_positive g lam κ Δ₀ hg hl hk ground

end UEF.Ch27
