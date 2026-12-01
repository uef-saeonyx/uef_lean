/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 26, line by line, in Lean 4 with Mathlib
  ξ₂ — Continuity

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 26, ll. 7479–7625: the Statement; Part I, the
  UEF NS projection (1)–(3); Part II, the bootstrap for S (Steps 1–3); Part III, the enstrophy
  with explicit C_UEF (Steps 1–6); Part IV, global regularity; 26.1, the summary.

  Every line is here with its line number. A line the text derives is proved: the vanishing of
  the transport terms and the dissipation identity (by integration by parts), the vector identities
  behind the vorticity equation and the curl of (S·∇)S, the Hölder and Cauchy–Schwarz bounds, the
  energy and Grönwall estimates, every explicit constant, the Serrin exponents, and the
  continuation to all time. The Sobolev inequality on ℝ³ (l. 7581) is Mathlib's
  Gagliardo–Nirenberg–Sobolev theorem, used as it stands. The lines the text cites and does not
  derive — local existence (Evans [45], l. 7492), the Sobolev embedding Hᵐ ↪ W^{1,∞} (l. 7521),
  Beale–Kato–Majda [84] (l. 7534), He–Xin [91] and Serrin [92] (ll. 7584–7586) — and the lines the
  text marks [M] or [P] (ll. 7528–7529, 7554–7557, 7617) enter by their line numbers, as stated.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFChannels

open Real Filter Topology Set MeasureTheory

namespace UEF.Ch26

/-! ## Notation: fields on ℝ³ (ll. 7480, 7484–7486) -/

/-- ℝ³ with its Euclidean structure and Lebesgue measure. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- the coordinate direction eⱼ -/
noncomputable def e (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-- the partial derivative ∂ⱼf -/
noncomputable def pd (f : R3 → ℝ) (j : Fin 3) (x : R3) : ℝ := fderiv ℝ f x (e j)

/-- a vector field on ℝ³, by its three components -/
abbrev Field := Fin 3 → R3 → ℝ

/-- div u = Σⱼ ∂ⱼuⱼ -/
noncomputable def divg (u : Field) (x : R3) : ℝ := ∑ j, pd (u j) j x

/-- ((u·∇)S)ᵢ = Σⱼ uⱼ ∂ⱼSᵢ -/
noncomputable def adv (u S : Field) (i : Fin 3) (x : R3) : ℝ := ∑ j, u j x * pd (S i) j x

/-- Δf = Σⱼ ∂ⱼ∂ⱼf -/
noncomputable def lapl (f : R3 → ℝ) (x : R3) : ℝ := ∑ j, pd (fun y => pd f j y) j x

/-- the Levi-Civita symbol εᵢₖₗ: +1 on even permutations of (0, 1, 2), −1 on odd ones, 0 otherwise -/
def ε : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- (curl u)ᵢ = Σₖₗ εᵢₖₗ ∂ₖuₗ -/
noncomputable def curl (u : Field) (i : Fin 3) (x : R3) : ℝ := ∑ k, ∑ l, ε i k l * pd (u l) k x

/-! ## Statement and Part I, the UEF NS projection (ll. 7479–7486) -/

/-- ll. 7483–7486 — Part I: the projected system, for velocity u, pressure p and current S:
    (1) ∂ₜu + (u·∇)u = −∇p + νΔu + κ(S·∇)S [P];
    (2) ∂ₜS + (u·∇)S = (S·∇)u + ηΔS;
    (3) div u = 0, div S = 0. -/
def UEFSystem (ν κ η : ℝ) (u : ℝ → Field) (p : ℝ → R3 → ℝ) (S : ℝ → Field) : Prop :=
  (∀ t x i, deriv (fun s => u s i x) t + adv (u t) (u t) i x =
      -pd (p t) i x + ν * lapl (u t i) x + κ * adv (S t) (S t) i x) ∧
  (∀ t x i, deriv (fun s => S s i x) t + adv (u t) (S t) i x =
      adv (S t) (u t) i x + η * lapl (S t i) x) ∧
  (∀ t x, divg (u t) x = 0) ∧ (∀ t x, divg (S t) x = 0)

/-! ## Part II: topological rigidity and bootstrap regularity of S (ll. 7487–7533) -/

/-- l. 7500 — the transport term, pointwise: S·(u·∇)S = (1/2) u·∇|S|², because
    ∂ⱼ|S|² = Σᵢ 2Sᵢ∂ⱼSᵢ. -/
theorem transport_pointwise (Sx ux : Fin 3 → ℝ) (dS : Fin 3 → Fin 3 → ℝ) :
    ∑ i, Sx i * ∑ j, ux j * dS i j = (1 / 2) * ∑ j, ux j * ∑ i, 2 * Sx i * dS i j := by
  simp only [Fin.sum_univ_three]
  ring

/-- ∂ⱼ|S|² = Σᵢ 2Sᵢ∂ⱼSᵢ for differentiable components. -/
theorem pd_normSq (S : Field) (hS : ∀ i, Differentiable ℝ (S i)) (j : Fin 3) (x : R3) :
    pd (fun y => ∑ i, S i y ^ 2) j x = ∑ i, 2 * S i x * pd (S i) j x := by
  unfold pd
  have h : HasFDerivAt (fun y => ∑ i, S i y ^ 2) (∑ i, (2 * S i x) • fderiv ℝ (S i) x) x := by
    have := HasFDerivAt.sum (u := Finset.univ) (A := fun i y => S i y ^ 2)
      (A' := fun i => (2 * S i x) • fderiv ℝ (S i) x) fun i _ => by
        have h1 := ((hS i) x).hasFDerivAt.mul ((hS i) x).hasFDerivAt
        convert h1 using 1
        · funext y
          ring
        · ext v
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
          ring
    simpa using this
  rw [h.fderiv]
  simp [ContinuousLinearMap.sum_apply, mul_comm, mul_assoc]

/-- l. 7500 — integration by parts, coordinate by coordinate: ∫ u·∇F = −∫ (div u) F; with
    div u = 0 the transport term ∫ S·(u·∇)S = (1/2)∫ u·∇|S|² vanishes. -/
theorem ibp_div (u : Field) (F : R3 → ℝ) (hu : ∀ j, Differentiable ℝ (u j))
    (hF : Differentiable ℝ F)
    (i1 : ∀ j, Integrable (fun x => pd (u j) j x * F x))
    (i2 : ∀ j, Integrable (fun x => u j x * pd F j x))
    (i3 : ∀ j, Integrable (fun x => u j x * F x)) :
    ∫ x, ∑ j, u j x * pd F j x = -∫ x, divg u x * F x := by
  rw [integral_finset_sum _ fun j _ => i2 j]
  have h : ∀ j, ∫ x, u j x * pd F j x = -∫ x, pd (u j) j x * F x := fun j =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 j) (i2 j) (i3 j) (hu j) hF
  simp only [h, divg, Finset.sum_mul]
  rw [integral_finset_sum _ fun j _ => i1 j, Finset.sum_neg_distrib]

/-- l. 7500 — the transport term vanishes: ∫ S·(u·∇)S dx = (1/2)∫ u·∇|S|² dx = −(1/2)∫(div u)|S|² dx
    = 0. -/
theorem transport_vanishes (u S : Field) (hu : ∀ j, Differentiable ℝ (u j))
    (hS : ∀ i, Differentiable ℝ (S i)) (hdiv : ∀ x, divg u x = 0)
    (i1 : ∀ j, Integrable (fun x => pd (u j) j x * ∑ i, S i x ^ 2))
    (i2 : ∀ j, Integrable (fun x => u j x * pd (fun y => ∑ i, S i y ^ 2) j x))
    (i3 : ∀ j, Integrable (fun x => u j x * ∑ i, S i x ^ 2)) :
    ∫ x, ∑ i, S i x * adv u S i x = 0 := by
  have hF : Differentiable ℝ (fun y => ∑ i, S i y ^ 2) :=
    Differentiable.sum fun i _ => (hS i).pow 2
  have hpt : ∀ x, ∑ i, S i x * adv u S i x =
      (1 / 2) * ∑ j, u j x * pd (fun y => ∑ i, S i y ^ 2) j x := by
    intro x
    simp only [adv, pd_normSq S hS]
    exact transport_pointwise _ _ _
  simp only [hpt]
  rw [integral_mul_left, ibp_div u _ hu hF i1 i2 i3]
  simp [hdiv]

/-- ll. 7500–7501 — integrating by parts, ∫ f ∂ⱼ∂ⱼf dx = −∫ (∂ⱼf)² dx; summed, η∫ S·ΔS dx = −η‖∇S‖². -/
theorem ibp_lapl (f : R3 → ℝ) (j : Fin 3) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fun y => pd f j y))
    (i1 : Integrable (fun x => pd f j x * pd f j x))
    (i2 : Integrable (fun x => f x * pd (fun y => pd f j y) j x))
    (i3 : Integrable (fun x => f x * pd f j x)) :
    ∫ x, f x * pd (fun y => pd f j y) j x = -∫ x, pd f j x ^ 2 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e j) i1 i2 i3 hf hf'
  simpa [pd, sq] using this

/-- ll. 7502–7503 — the stretching term is bounded by Hölder's inequality: if |f| ≤ M then
    |∫ f g h| ≤ M ‖g‖₂‖h‖₂. -/
theorem holder3 (f g h : R3 → ℝ) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hg : Memℒp g 2) (hh : Memℒp h 2) (hfgh : Integrable (fun x => f x * g x * h x)) :
    |∫ x, f x * g x * h x| ≤ M * ((∫ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫ x, h x ^ 2) ^ (1 / 2 : ℝ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hgh : Integrable (fun x => |g x| * |h x|) := by
    have := (hh.abs).mul' (hg.abs) (p := 1) (by rw [one_div_one, ENNReal.add_halves])
    exact memℒp_one_iff_integrable.mp this
  have h22 : Real.IsConjExponent 2 2 := ⟨by norm_num, by norm_num⟩
  calc |∫ x, f x * g x * h x| ≤ ∫ x, |f x * g x * h x| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x * g x * h x)
    _ ≤ ∫ x, M * (|g x| * |h x|) := by
        refine integral_mono hfgh.abs (hgh.const_mul M) fun x => ?_
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM x) (by positivity)
    _ = M * ∫ x, |g x| * |h x| := integral_mul_left M _
    _ ≤ M * ((∫ x, |g x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫ x, |h x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) h22
          (Eventually.of_forall fun x => abs_nonneg (g x))
          (Eventually.of_forall fun x => abs_nonneg (h x))
          (by rw [ENNReal.ofReal_ofNat]; exact hg.abs) (by rw [ENNReal.ofReal_ofNat]; exact hh.abs)
        simpa using this
    _ = M * ((∫ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫ x, h x ^ 2) ^ (1 / 2 : ℝ)) := by
        congr 3 <;> (congr 1; funext x; rw [Real.rpow_two, sq_abs])

/-- ll. 7506–7508 — from (1/2) d/dt X² = X X′ ≤ c X with X = ‖S‖_{L²} ≥ 0: d/dt X ≤ c (where X = 0
    the minimum gives X′ = 0), and so X(t) ≤ X(0) + c t. -/
theorem energy_linear (X : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hX : Differentiable ℝ X)
    (hpos : ∀ t, 0 ≤ X t) (h : ∀ t, X t * deriv X t ≤ c * X t) (t : ℝ) (ht : 0 ≤ t) :
    X t ≤ X 0 + c * t := by
  have hd : ∀ s, deriv X s ≤ c := by
    intro s
    rcases eq_or_lt_of_le (hpos s) with h0 | h0
    · have hmin : IsLocalMin X s := Eventually.of_forall fun y => by rw [← h0]; exact hpos y
      rw [hmin.hasDerivAt_eq_zero (hX s).hasDerivAt]
      exact hc
    · have := h s
      nlinarith
  have := image_sub_le_mul_sub_of_deriv_le hX hd ht
  linarith

/-- ll. 7509–7510 — the product rule ∂ₖ(f g) = (∂ₖf) g + f ∂ₖg. -/
theorem pd_mul (f g : R3 → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (k : Fin 3)
    (x : R3) : pd (fun y => f y * g y) k x = pd f k x * g x + f x * pd g k x := by
  unfold pd
  rw [fderiv_mul (hf x) (hg x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- ll. 7509–7510 — ∂ₖ[(u·∇)S]ᵢ = ((∂ₖu·∇)S)ᵢ + ((u·∇)∂ₖS)ᵢ: the product rule applied to each
    term uⱼ∂ⱼSᵢ; the same with u and S exchanged gives ∂ₖ[(S·∇)u] = (∂ₖS·∇)u + (S·∇)∂ₖu. -/
theorem commutator (u S : Field) (i k : Fin 3) (hu : ∀ j, Differentiable ℝ (u j))
    (hS : ∀ j, Differentiable ℝ (fun y => pd (S i) j y)) (x : R3) :
    pd (adv u S i) k x = ∑ j, (pd (u j) k x * pd (S i) j x + u j x * pd (fun y => pd (S i) j y) k x) := by
  have h : HasFDerivAt (adv u S i)
      (∑ j, (u j x • fderiv ℝ (fun y => pd (S i) j y) x + pd (S i) j x • fderiv ℝ (u j) x)) x := by
    have := HasFDerivAt.sum (u := Finset.univ) (A := fun j y => u j y * pd (S i) j y)
      (A' := fun j => u j x • fderiv ℝ (fun y => pd (S i) j y) x + pd (S i) j x • fderiv ℝ (u j) x)
      fun j _ => ((hu j) x).hasFDerivAt.mul ((hS j) x).hasFDerivAt
    exact this
  unfold pd at *
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- ll. 7517–7518 — Grönwall: d/dt X ≤ 2C_u X + 2C_topo C₀ gives
    X(t) ≤ (X(0) + C_topo C₀/C_u) e^{2C_u t}. -/
theorem gronwall_grad (X X' : ℝ → ℝ) (Cu Ctopo C0 T : ℝ) (hCu : 0 < Cu) (hc : 0 ≤ Ctopo * C0)
    (hcont : ContinuousOn X (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Ici t) t)
    (bound : ∀ t ∈ Ico 0 T, X' t ≤ 2 * Cu * X t + 2 * Ctopo * C0) :
    ∀ t ∈ Icc 0 T, X t ≤ (X 0 + Ctopo * C0 / Cu) * Real.exp (2 * Cu * t) := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (δ := X 0) (K := 2 * Cu)
    (ε := 2 * Ctopo * C0) hcont (fun x hx r hr => (hd x hx).liminf_right_slope_le hr) le_rfl
    (fun x hx => bound x hx) t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 (by positivity)] at h
  simp only at h
  have he : 1 ≤ Real.exp (2 * Cu * t) := Real.one_le_exp (by nlinarith [ht.1])
  have hq : 2 * Ctopo * C0 / (2 * Cu) = Ctopo * C0 / Cu := by field_simp; ring
  rw [hq] at h
  have hnn : 0 ≤ Ctopo * C0 / Cu := div_nonneg hc hCu.le
  nlinarith

/-- l. 7519 — adding the two bounds, ‖S(t)‖_{H¹} ≤ C₁ on [0, T]. -/
theorem H1_bound (a b : ℝ → ℝ) (S0 G0 c Cu D T : ℝ) (hc : 0 ≤ c) (hCu : 0 ≤ Cu)
    (ha : ∀ t ∈ Icc 0 T, a t ≤ S0 + c * t)
    (hb : ∀ t ∈ Icc 0 T, b t ≤ (G0 + D) * Real.exp (2 * Cu * t)) (hG : 0 ≤ G0 + D) :
    ∀ t ∈ Icc 0 T, a t + b t ≤ (S0 + c * T) + (G0 + D) * Real.exp (2 * Cu * T) := by
  intro t ht
  have h1 : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 hc
  have h2 : Real.exp (2 * Cu * t) ≤ Real.exp (2 * Cu * T) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have := ha t ht
  have := hb t ht
  nlinarith [mul_le_mul_of_nonneg_left h2 hG]

/-- ll. 7520–7524 — Step 3: under ‖S‖_{Hᵐ}, ‖u‖_{Hᵐ} ≤ 2C₀, the Sobolev embedding Hᵐ ↪ W^{1,∞} (l. 7521,
    constant C_Sob) gives ‖S‖_{L∞} ≤ 2C_Sob C₀ =: C_topo, ‖∇S‖_{L∞} ≤ 2C_Sob C₀ =: C_geom and
    ‖∇u‖_{L∞} ≤ 2C_Sob C₀ =: C_u. -/
theorem step3_constants (CSob C0 normS normU sInf gSInf gUInf : ℝ) (hC : 0 ≤ CSob)
    (bS : normS ≤ 2 * C0) (bU : normU ≤ 2 * C0)
    (l7521_S : sInf ≤ CSob * normS) (l7524_S : gSInf ≤ CSob * normS)
    (l7524_u : gUInf ≤ CSob * normU) :
    sInf ≤ 2 * CSob * C0 ∧ gSInf ≤ 2 * CSob * C0 ∧ gUInf ≤ 2 * CSob * C0 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left bS hC, mul_le_mul_of_nonneg_left bU hC]

/-- ll. 7526–7531 — the continuity channel [M]. ξ₂ = 0 (5.1) holds the supremum over t of
    ‖φ(I) − R‖ at the finite viscous level νΔ(P + A); the bridge Π₂ of 24.2 carries the gradient flow
    to ∇u (l. 7528), so on the ground state sup_{t ≥ 0} ‖∇u(t)‖_{L²} ≤ B₂ := νΔ(P + A) < ∞, a bound
    that does not depend on the interval. -/
theorem continuity_channel {F : Type*} [NormedAddCommGroup F] (φI R : ℝ → F) (ν lapPA : ℝ)
    (gradU : ℝ → ℝ) (ground : ∀ T, UEF.Channels.xi2 φI R T ν lapPA = 0)
    (l7528 : ∀ t, gradU t ≤ ‖φI t - R t‖) :
    ∀ t, 0 ≤ t → gradU t ≤ ν * lapPA := by
  intro t ht
  exact (l7528 t).trans (UEF.Channels.xi2_all_time φI R ν lapPA ground t ht)

/-! ## Part III: bounding the enstrophy with explicit C_UEF (ll. 7534–7576) -/

/-- ll. 7537–7539 — Step 1, at each point, with aᵢⱼ = ∂ⱼuᵢ and bᵢⱼₖ = ∂ₖ∂ⱼuᵢ (symmetric in j, k):
    curl((u·∇)u) = (u·∇)ω − (ω·∇)u + ω (div u). With div u = 0 this is the vortex term of the
    vorticity equation. -/
theorem vorticity_jet (ux : Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j k, b i j k = b i k j) (i : Fin 3) :
    ∑ k, ∑ l, ε i k l * ∑ j, (a j k * a l j + ux j * b l j k) =
      ∑ j, ux j * (∑ k, ∑ l, ε i k l * b l k j) -
        ∑ j, (∑ k, ∑ l, ε j k l * a l k) * a i j +
          (∑ k, ∑ l, ε i k l * a l k) * ∑ j, a j j := by
  have e1 : ∀ k l, ∑ j, (a j k * a l j + ux j * b l j k) = ∑ j, (a j k * a l j + ux j * b l k j) :=
    fun k l => Finset.sum_congr rfl fun j _ => by rw [hb l j k]
  simp only [e1]
  fin_cases i <;> simp [Fin.sum_univ_three, ε] <;> ring

/-- l. 7538 — the pressure gradient drops out: curl ∇p = 0, since the Hessian hₗₖ = ∂ₖ∂ₗp is
    symmetric. -/
theorem curl_grad (h : Fin 3 → Fin 3 → ℝ) (hs : ∀ k l, h l k = h k l) (i : Fin 3) :
    ∑ k, ∑ l, ε i k l * h l k = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, ε, hs 1 2, hs 0 2, hs 0 1]

/-- ll. 7547–7548 — Step 4: [curl(S·∇S)]ⱼ = εⱼₖₗ(∂ₖSᵢ)(∂ᵢSₗ) + εⱼₖₗ Sᵢ ∂ₖ∂ᵢSₗ: the product rule for
    ∂ₖ(Sᵢ∂ᵢSₗ), at each point. -/
theorem curl_SgradS_jet (Sx : Fin 3 → ℝ) (dS : Fin 3 → Fin 3 → ℝ) (ddS : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (j : Fin 3) :
    ∑ k, ∑ l, ε j k l * ∑ i, (dS i k * dS l i + Sx i * ddS l i k) =
      ∑ k, ∑ l, ε j k l * ∑ i, dS i k * dS l i + ∑ k, ∑ l, ε j k l * ∑ i, Sx i * ddS l i k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]

/-- ll. 7549–7559 — Taking L² norms with the triangle inequality and Hölder:
    ‖curl(S·∇S)‖ ≤ ‖∇S‖_{L∞}‖∇S‖_{L²} + ‖S‖_{L∞}‖∇²S‖_{L²} ≤ C_geom C₁ + C_topo C₅ =: C_curl, with
    ‖∇S‖_{L²} ≤ C₁ (Part II), ‖S‖_{L∞} ≤ C_topo, ‖∇S‖_{L∞} ≤ C_geom, and the ξ₅ = 0 bound
    ‖∇²S‖_{L²} ≤ C₅ := C_K7(1 + ‖S₀‖_{H²}) (ll. 7554–7557, with C_K7 from the couplings [P]). -/
theorem Ccurl_bound {F : Type*} [NormedAddCommGroup F] (A B : F) (gSInf gS2 SInf ggS2 Cgeom C1 Ctopo
    C5 : ℝ) (hA : ‖A‖ ≤ gSInf * gS2) (hB : ‖B‖ ≤ SInf * ggS2) (h1 : gSInf ≤ Cgeom) (h2 : gS2 ≤ C1)
    (h3 : SInf ≤ Ctopo) (l7556 : ggS2 ≤ C5) (p2 : 0 ≤ gS2) (p4 : 0 ≤ ggS2) (p5 : 0 ≤ Cgeom)
    (p6 : 0 ≤ Ctopo) :
    ‖A + B‖ ≤ Cgeom * C1 + Ctopo * C5 := by
  calc ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
    _ ≤ gSInf * gS2 + SInf * ggS2 := add_le_add hA hB
    _ ≤ Cgeom * C1 + Ctopo * C5 := by
        gcongr

/-- ll. 7560–7563 — Cauchy–Schwarz: |B_back| = |κ⟨ω, curl(S·∇S)⟩| ≤ κ‖ω‖ C_curl =: C_UEF‖ω‖, with
    C_UEF = κ[C_geom C₁ + C_topo C₅]. -/
theorem back_reaction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ω c : H)
    (κ Ccurl : ℝ) (hκ : 0 ≤ κ) (hc : ‖c‖ ≤ Ccurl) :
    |κ * @inner ℝ _ _ ω c| ≤ κ * Ccurl * ‖ω‖ := by
  rw [abs_mul, abs_of_nonneg hκ]
  have h := abs_real_inner_le_norm ω c
  calc κ * |@inner ℝ _ _ ω c| ≤ κ * (‖ω‖ * ‖c‖) := mul_le_mul_of_nonneg_left h hκ
    _ ≤ κ * (‖ω‖ * Ccurl) := by gcongr
    _ = κ * Ccurl * ‖ω‖ := by ring

/-- ll. 7567–7568 — Step 5: inserting Steps 3 and 4 into Step 2 and multiplying by 2,
    d/dt‖ω‖² ≤ K₁‖ω‖² + K₂‖ω‖ − 2ν‖∇ω‖², K₁ = 2C_u, K₂ = 2C_UEF. -/
theorem enstrophy_step5 (dy y w stretch Bback diss Cu CUEF ν : ℝ)
    (step2 : dy / 2 = stretch - ν * diss + Bback) (step3 : stretch ≤ Cu * y)
    (step4 : Bback ≤ CUEF * w) :
    dy ≤ 2 * Cu * y + 2 * CUEF * w - 2 * ν * diss := by
  linarith

/-- l. 7569 — √y ≤ (1 + y)/2. -/
theorem sqrt_le_half (y : ℝ) (hy : 0 ≤ y) : Real.sqrt y ≤ (1 + y) / 2 := by
  have h := sq_nonneg (Real.sqrt y - 1)
  rw [sub_sq, Real.sq_sqrt hy] at h
  linarith

/-- ll. 7569–7574 — Step 6 (Grönwall): with y = ‖ω‖², dropping the dissipation and using
    √y ≤ (1 + y)/2, dy/dt ≤ (K₁ + K₂/2)y + K₂/2, and
    y(t) ≤ (y(0) + K₂/(2K₁ + K₂)) e^{(K₁ + K₂/2)t}. -/
theorem enstrophy_gronwall (y y' : ℝ → ℝ) (K1 K2 T : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hK : 0 < K1 + K2 / 2) (hcont : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t) (hy : ∀ t, 0 ≤ y t)
    (bound : ∀ t ∈ Ico 0 T, y' t ≤ K1 * y t + K2 * Real.sqrt (y t)) :
    ∀ t ∈ Icc 0 T, y t ≤ (y 0 + K2 / (2 * K1 + K2)) * Real.exp ((K1 + K2 / 2) * t) := by
  intro t ht
  have bound' : ∀ x ∈ Ico 0 T, y' x ≤ (K1 + K2 / 2) * y x + K2 / 2 := by
    intro x hx
    have := bound x hx
    have hs := sqrt_le_half (y x) (hy x)
    nlinarith [mul_le_mul_of_nonneg_left hs hK2]
  have h := le_gronwallBound_of_liminf_deriv_right_le hcont
    (fun x hx r hr => (hd x hx).liminf_right_slope_le hr) le_rfl bound' t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 hK.ne'] at h
  have hq : K2 / 2 / (K1 + K2 / 2) = K2 / (2 * K1 + K2) := by
    field_simp
    ring
  rw [hq] at h
  have he : 1 ≤ Real.exp ((K1 + K2 / 2) * t) := Real.one_le_exp (by nlinarith [ht.1])
  have hnn : 0 ≤ K2 / (2 * K1 + K2) := div_nonneg hK2 (by linarith)
  nlinarith

/-! ## Part IV: global regularity (ll. 7577–7589) -/

/-- l. 7577 — at each point, |∇u|² − |ω|² = Σᵢⱼ ∂ⱼuᵢ ∂ᵢuⱼ; integrated (by parts twice) this is
    ∫(div u)², which is 0 for div u = 0, so ‖∇u‖_{L²} = ‖ω‖_{L²} (l. 7617, marked [M]). -/
theorem grad_curl_jet (a : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, a i j ^ 2 - ∑ i, (∑ k, ∑ l, ε i k l * a l k) ^ 2 = ∑ i, ∑ j, a i j * a j i := by
  simp [Fin.sum_univ_three, ε]
  ring

/-- l. 7581 — the Sobolev inequality on ℝ³, from Mathlib (Gagliardo–Nirenberg–Sobolev): for a
    continuously differentiable, compactly supported u on ℝ³, ‖u‖_{L⁶} ≤ C_S‖∇u‖_{L²}, since
    1/6 = 1/2 − 1/3. -/
theorem sobolev_R3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (u : R3 → F) (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      SNormLESNormFDerivOfEqConst F (volume : Measure R3) 2 * eLpNorm (fderiv ℝ u) 2 volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure R3) hu h2u (p := 2) (p' := 6)
    (by norm_num) (by simp) (by simp; norm_num)
  simpa using h

/-- ll. 7581–7583 — ‖u‖_{L⁶} ≤ C_S‖∇u‖_{L²} ≤ C_S B₂ for every t, and with q = 6, p = ∞,
    2/p + 3/q = 0 + 3/6 = 1/2 ≤ 1: Serrin's condition. -/
theorem serrin (CS B2 g : ℝ) (hCS : 0 ≤ CS) (hg : g ≤ B2) :
    CS * g ≤ CS * B2 ∧ (0 : ℚ) + 3 / 6 = 1 / 2 ∧ (1 : ℚ) / 2 ≤ 1 :=
  ⟨mul_le_mul_of_nonneg_left hg hCS, by norm_num, by norm_num⟩

/-- ll. 7583–7589 — continuation to all time. `A` is the set of times T up to which the strong
    solution exists. ll. 7584–7586: for the MHD system with magnetic field √κ S, a velocity bounded
    in L⁶ uniformly in time keeps the solution smooth past every finite time it has reached
    (He–Xin [91]; Serrin [92] for S₀ = 0); ll. 7581–7583 give that bound for every t. So the strong
    solution extends to all t ≥ 0. -/
theorem global_regularity (A : Set ℝ) (down : ∀ T ∈ A, ∀ t ≤ T, t ∈ A) (h0 : (0 : ℝ) ∈ A)
    (L6bounded : ℝ → Prop)
    (l7584_l7586 : ∀ T, (∀ t < T, t ∈ A) → L6bounded T → ∃ T' > T, T' ∈ A)
    (l7581 : ∀ T, L6bounded T) : ∀ T, T ∈ A := by
  intro T
  by_contra hT
  have hlt : ∀ a ∈ A, a < T := fun a ha => lt_of_not_le fun hle => hT (down a ha T hle)
  have hbdd : BddAbove A := ⟨T, fun a ha => (hlt a ha).le⟩
  have hne : A.Nonempty := ⟨0, h0⟩
  have below : ∀ t < sSup A, t ∈ A := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup hne ht
    exact down a ha t hta.le
  obtain ⟨T', hT', hA⟩ := l7584_l7586 (sSup A) below (l7581 _)
  exact absurd (le_csSup hbdd hA) (not_le.mpr hT')

end UEF.Ch26
