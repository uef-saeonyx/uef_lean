/-
  THE UNIFIED EXISTENCE FRAMEWORK — Stone's Theorem [88], constructed in Lean 4 with Mathlib

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, 28.3 Phase III: Self-Adjointness via Stone's Theorem,
  ll. 7808–7822, citing [88] M. H. Stone, Ann. Math. 33, 643–648 (1932).

  Mathlib does not contain Stone's theorem, so it is written out here, step by step, from
  Mathlib's definitions: partially defined operators (LinearPMap) and their adjoint, the Bochner
  integral, and the fundamental theorem of calculus. Nothing is assumed.

    l. 7808         U(s), a strongly continuous one-parameter unitary group   UnitaryGroup
    l. 7812         D(H) = {f : lim_{s→0} (U(s)f − f)/s exists}                 D
    l. 7809         the generator H: U(s) = exp(isH)                           H, Generates
    ll. 7814–7819   D(H) dense: f_φ = ∫ φ(s)U(s)f ds, φ_ε(s) = (1/ε)φ(s/ε)       dense_D
    l. 7820         H closed (Hille–Yosida)                                     H_isClosed
    l. 7821         H self-adjoint                                              H_selfAdjoint
    l. 7809         H unique; U the only group with generator H                 H_unique, group_unique
    ll. 7810, 7822  Spec(H) ⊂ ℝ                                                 spectrum_real
                    all of it together                                          stone

  exp(isH) for an unbounded H: Mathlib has no spectral theorem for unbounded operators, so
  U(s) = exp(isH) is built here as the semigroup texts define e^{tA}: (U(s)f − f)/s → iHf on D(H)
  (Generates), and U is the only strongly continuous unitary group with that generator
  (group_unique).
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib

open scoped InnerProductSpace ComplexConjugate LinearPMap ContDiff
open Filter Topology MeasureTheory Complex

noncomputable section

namespace UEF.Stone

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- l. 7808 — a strongly continuous one-parameter unitary group U(s) on a Hilbert space: each U(s)
    preserves the inner product, U(0) = I, U(s + t) = U(s)U(t), and s ↦ U(s)f is continuous. -/
structure UnitaryGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- the operators U(s) -/
  U : ℝ → E →L[ℂ] E
  /-- U(0) = I -/
  U_zero : ∀ x, U 0 x = x
  /-- U(s + t) = U(s)U(t) -/
  U_add : ∀ s t x, U (s + t) x = U s (U t x)
  /-- each U(s) preserves the inner product -/
  inner_map : ∀ s x y, ⟪U s x, U s y⟫ = ⟪x, y⟫
  /-- strong continuity: s ↦ U(s)f is continuous for every f -/
  cont : ∀ x, Continuous fun s => U s x

/-- The resolvent set of a partially defined operator T on D(T): the μ for which T − μ maps D(T)
    one-to-one onto the whole space with a bounded inverse. -/
def ResolventSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →ₗ.[ℂ] E) :
    Set ℂ :=
  {μ | Function.Bijective (fun f : T.domain => T f - μ • (f : E)) ∧
    ∃ C, ∀ f : T.domain, ‖(f : E)‖ ≤ C * ‖T f - μ • (f : E)‖}

/-- Spec(T): the complement of the resolvent set. -/
def Spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →ₗ.[ℂ] E) :
    Set ℂ :=
  (ResolventSet T)ᶜ

namespace UnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (G : UnitaryGroup E)

theorem norm_map (s : ℝ) (x : E) : ‖G.U s x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_inner (𝕜 := ℂ), norm_eq_sqrt_inner (𝕜 := ℂ) x, G.inner_map]

theorem inv_left (s : ℝ) (y : E) : G.U s (G.U (-s) y) = y := by
  rw [← G.U_add, add_neg_cancel, G.U_zero]

/-- Each U(s) is onto: U(s)U(−s) = I. With the inner product preserved, U(s) is unitary. -/
theorem surjective (s : ℝ) : Function.Surjective (G.U s) := fun y => ⟨G.U (-s) y, G.inv_left s y⟩

/-- ⟨U(s)x, y⟩ = ⟨x, U(−s)y⟩. -/
theorem inner_adj (s : ℝ) (x y : E) : ⟪G.U s x, y⟫ = ⟪x, G.U (-s) y⟫ := by
  conv_lhs => rw [← G.inv_left s y]
  exact G.inner_map s x _

theorem comm (s t : ℝ) (x : E) : G.U s (G.U t x) = G.U t (G.U s x) := by
  rw [← G.U_add, ← G.U_add, add_comm]

/-- The difference quotient (U(s)f − f)/s. -/
def q (f : E) (s : ℝ) : E := s⁻¹ • (G.U s f - f)

theorem q_add (f g : E) (s : ℝ) : G.q (f + g) s = G.q f s + G.q g s := by
  rw [q, q, q, ← smul_add, _root_.map_add]
  congr 1
  abel

theorem q_smul (c : ℂ) (f : E) (s : ℝ) : G.q (c • f) s = c • G.q f s := by
  rw [q, q, _root_.map_smul, ← smul_sub, smul_comm]

/-- l. 7812 — D(H) = {f : lim_{s → 0} (U(s)f − f)/s exists}. -/
def D : Submodule ℂ E where
  carrier := {f | ∃ v, Tendsto (G.q f) (𝓝[≠] 0) (𝓝 v)}
  zero_mem' := ⟨0, tendsto_const_nhds.congr fun s => by simp [q]⟩
  add_mem' := by
    rintro f g ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, (hv.add hw).congr fun s => (G.q_add f g s).symm⟩
  smul_mem' := by
    rintro c f ⟨v, hv⟩
    exact ⟨c • v, (hv.const_smul c).congr fun s => (G.q_smul c f s).symm⟩

/-- The limit of the difference quotient. -/
def lim0 (f : E) : E := limUnder (𝓝[≠] (0 : ℝ)) (G.q f)

theorem tendsto_lim0 {f : E} (hf : f ∈ G.D) : Tendsto (G.q f) (𝓝[≠] 0) (𝓝 (G.lim0 f)) := by
  obtain ⟨v, hv⟩ := hf
  rw [lim0, hv.limUnder_eq]
  exact hv

theorem lim0_eq {f v : E} (h : Tendsto (G.q f) (𝓝[≠] 0) (𝓝 v)) : G.lim0 f = v :=
  tendsto_nhds_unique (G.tendsto_lim0 ⟨v, h⟩) h

theorem lim0_add {f g : E} (hf : f ∈ G.D) (hg : g ∈ G.D) :
    G.lim0 (f + g) = G.lim0 f + G.lim0 g :=
  G.lim0_eq (((G.tendsto_lim0 hf).add (G.tendsto_lim0 hg)).congr fun s => (G.q_add f g s).symm)

theorem lim0_smul (c : ℂ) {f : E} (hf : f ∈ G.D) : G.lim0 (c • f) = c • G.lim0 f :=
  G.lim0_eq (((G.tendsto_lim0 hf).const_smul c).congr fun s => (G.q_smul c f s).symm)

/-- l. 7809 — the generator H: U(s) = exp(isH) means (U(s)f − f)/s → iHf, so Hf = −i·lim. -/
def H : E →ₗ.[ℂ] E where
  domain := G.D
  toFun :=
    { toFun := fun f => (-I) • G.lim0 f
      map_add' := fun f g => by
        simp only [Submodule.coe_add, G.lim0_add f.2 g.2, smul_add]
      map_smul' := fun c f => by
        simp only [Submodule.coe_smul, G.lim0_smul c f.2, RingHom.id_apply]
        rw [smul_comm] }

theorem H_apply (f : G.D) : G.H f = (-I) • G.lim0 f := rfl

theorem I_smul_H (f : G.D) : I • G.H f = G.lim0 f := by
  rw [H_apply, smul_smul, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_smul]

theorem tendsto_q (f : G.D) : Tendsto (G.q f) (𝓝[≠] 0) (𝓝 (I • G.H f)) := by
  rw [I_smul_H]
  exact G.tendsto_lim0 f.2

/-- The orbit s ↦ U(s)f of f ∈ D(H) is differentiable, with derivative U(t)(iHf). -/
theorem hasDerivAt_orbit (f : G.D) (t : ℝ) :
    HasDerivAt (fun s => G.U s f) (G.U t (I • G.H f)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((G.U t).continuous.tendsto _).comp (G.tendsto_q f)).congr fun h => ?_
  simp only [Function.comp_apply, q, ContinuousLinearMap.map_smul_of_tower, map_sub,
    G.U_add t h]

/-- D(H) is carried into itself by each U(t), and H commutes with U(t). -/
theorem U_mem_D (f : G.D) (t : ℝ) : G.U t f ∈ G.D :=
  ⟨G.U t (I • G.H f), (((G.U t).continuous.tendsto _).comp (G.tendsto_q f)).congr fun s => by
    simp only [Function.comp_apply, q, ContinuousLinearMap.map_smul_of_tower, map_sub, G.comm]⟩

theorem H_U (f : G.D) (t : ℝ) : G.H ⟨G.U t f, G.U_mem_D f t⟩ = G.U t (G.H f) := by
  have h : Tendsto (G.q (G.U t f)) (𝓝[≠] 0) (𝓝 (G.U t (I • G.H f))) :=
    (((G.U t).continuous.tendsto _).comp (G.tendsto_q f)).congr fun s => by
      simp only [Function.comp_apply, q, ContinuousLinearMap.map_smul_of_tower, map_sub, G.comm]
  rw [H_apply, G.lim0_eq h, _root_.map_smul, smul_smul, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg],
    one_smul]

theorem tendsto_neg_punctured : Tendsto (fun s : ℝ => -s) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds))
    (eventually_nhdsWithin_of_forall fun s hs => by simpa using hs)

theorem inner_q (f g : E) (s : ℝ) : ⟪G.q f s, g⟫ = -⟪f, G.q g (-s)⟫ := by
  simp only [q, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, G.inner_adj, map_inv₀, Complex.conj_ofReal]
  push_cast
  ring

/-- H is symmetric: ⟨Hf, g⟩ = ⟨f, Hg⟩ on D(H). -/
theorem symmetric : G.H.IsFormalAdjoint G.H := by
  intro f g
  have h1 : Tendsto (fun s => ⟪G.q f s, g⟫) (𝓝[≠] 0) (𝓝 ⟪I • G.H f, g⟫) :=
    (G.tendsto_q f).inner tendsto_const_nhds
  have h2 : Tendsto (fun s => ⟪G.q f s, g⟫) (𝓝[≠] 0) (𝓝 (-⟪(f : E), I • G.H g⟫)) := by
    have h3 : Tendsto (fun s => ⟪(f : E), G.q g (-s)⟫) (𝓝[≠] 0) (𝓝 ⟪(f : E), I • G.H g⟫) :=
      tendsto_const_nhds.inner ((G.tendsto_q g).comp tendsto_neg_punctured)
    exact h3.neg.congr fun s => (G.inner_q f g s).symm
  have h := tendsto_nhds_unique h1 h2
  rw [inner_smul_left, inner_smul_right, Complex.conj_I] at h
  have : ⟪G.H f, (g : E)⟫ = ⟪(f : E), G.H g⟫ := by
    have h' : -I * ⟪G.H f, (g : E)⟫ = -I * ⟪(f : E), G.H g⟫ := by rw [h]; ring
    exact mul_left_cancel₀ (by simp [Complex.ext_iff]) h'
  exact this


theorem norm_integral_U_le (b : E) (t : ℝ) : ‖∫ s in (0 : ℝ)..t, G.U s b‖ ≤ ‖b‖ * |t| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖b‖)
    (f := fun s => G.U s b) (fun s _ => (G.norm_map s b).le)
  simpa using this

theorem integral_U_sub (a b : E) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, G.U s a) - ∫ s in (0 : ℝ)..t, G.U s b = ∫ s in (0 : ℝ)..t, G.U s (a - b) := by
  rw [← intervalIntegral.integral_sub ((G.cont a).intervalIntegrable 0 t)
    ((G.cont b).intervalIntegrable 0 t)]
  simp only [map_sub]

section Complete

variable [CompleteSpace E]

/-- For f ∈ D(H): U(t)f − f = ∫₀ᵗ U(s)(iHf) ds (fundamental theorem of calculus along the orbit). -/
theorem ftc (f : G.D) (t : ℝ) : G.U t f - f = ∫ s in (0 : ℝ)..t, G.U s (I • G.H f) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => G.hasDerivAt_orbit f s)
    ((G.cont _).intervalIntegrable 0 t), G.U_zero]

/-- t ↦ ∫₀ᵗ U(s)g ds has derivative g at 0. -/
theorem hasDerivAt_integral (g : E) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, G.U s g) g 0 := by
  have := intervalIntegral.integral_hasDerivAt_right ((G.cont g).intervalIntegrable 0 0)
    ((G.cont g).stronglyMeasurableAtFilter _ _) (G.cont g).continuousAt
  simpa [G.U_zero] using this

/-- If U(t)f − f = ∫₀ᵗ U(s)g ds for every t, then f ∈ D(H) and Hf = −ig. -/
theorem mem_D_of_integral (f g : E) (h : ∀ t, G.U t f - f = ∫ s in (0 : ℝ)..t, G.U s g) :
    ∃ hf : f ∈ G.D, G.H ⟨f, hf⟩ = (-I) • g := by
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (G.hasDerivAt_integral g)
  have ht : Tendsto (G.q f) (𝓝[≠] 0) (𝓝 g) := hd.congr fun t => by
    simp [q, h t]
  exact ⟨⟨g, ht⟩, by rw [H_apply, G.lim0_eq ht]⟩

/-- l. 7819–7820 — Hille–Yosida: the generator is closed. If fₙ ∈ D(H), fₙ → f and Hfₙ → g, then
    f ∈ D(H) and Hf = g. -/
theorem H_isClosed : G.H.IsClosed := by
  apply IsSeqClosed.isClosed
  intro x p hx hlim
  choose y hy1 hy2 using fun n => (LinearPMap.mem_graph_iff _).mp (hx n)
  have ha : Tendsto (fun n => ((y n : G.D) : E)) atTop (𝓝 p.1) := by
    simpa [hy1] using (continuous_fst.tendsto p).comp hlim
  have hb : Tendsto (fun n => G.H (y n)) atTop (𝓝 p.2) := by
    simpa [hy2] using (continuous_snd.tendsto p).comp hlim
  have key : ∀ t, G.U t p.1 - p.1 = ∫ s in (0 : ℝ)..t, G.U s (I • p.2) := by
    intro t
    have h1 : Tendsto (fun n => G.U t (y n) - (y n : E)) atTop (𝓝 (G.U t p.1 - p.1)) :=
      (((G.U t).continuous.tendsto _).comp ha).sub ha
    have h2 : Tendsto (fun n => G.U t (y n) - (y n : E)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, G.U s (I • p.2))) := by
      have e : (fun n => G.U t (y n) - (y n : E)) =
          fun n => ∫ s in (0 : ℝ)..t, G.U s (I • G.H (y n)) := funext fun n => G.ftc (y n) t
      rw [e, tendsto_iff_norm_sub_tendsto_zero]
      have hb' : Tendsto (fun n => ‖I • G.H (y n) - I • p.2‖ * |t|) atTop (𝓝 (0 * |t|)) := by
        have := ((hb.const_smul I).sub_const (I • p.2)).norm
        simp only [sub_self, norm_zero] at this
        exact this.mul_const _
      rw [zero_mul] at hb'
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb'
      rw [G.integral_U_sub]
      exact G.norm_integral_U_le _ t
    exact tendsto_nhds_unique h1 h2
  obtain ⟨hf, hH⟩ := G.mem_D_of_integral p.1 (I • p.2) key
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨p.1, hf⟩, rfl, ?_⟩
  rw [hH, smul_smul, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_smul]


/-! ### Density of D(H) (ll. 7814–7819) -/

/-- l. 7815 — f_φ = ∫_ℝ φ(s) U(s)f ds (a Bochner integral). -/
def smooth (φ : ℝ → ℝ) (f : E) : E := ∫ s, φ s • G.U s f

omit [CompleteSpace E] in
theorem integrable_smul {ψ : ℝ → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) (f : E) :
    Integrable (fun s => ψ s • G.U s f) :=
  (hc.smul (G.cont f)).integrable_of_hasCompactSupport
    (hs.smul_right (f' := fun s => G.U s f))

/-- U(t)f_φ = ∫ φ(s − t)U(s)f ds (shift s → s − t). -/
theorem U_smooth {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) (f : E) (t : ℝ) :
    G.U t (G.smooth φ f) = ∫ s, φ (s - t) • G.U s f := by
  rw [smooth, ← (G.U t).integral_comp_comm (G.integrable_smul hc hs f),
    ← integral_add_right_eq_self (fun s => φ (s - t) • G.U s f) t]
  congr 1
  funext s
  rw [ContinuousLinearMap.map_smul_of_tower, ← G.U_add, add_sub_cancel_right, add_comm t s]

/-- ll. 7816–7818 — f_φ ∈ D(H): (U(t)f_φ − f_φ)/t = ∫ [φ(s − t) − φ(s)]/t · U(s)f ds converges to
    −∫ φ′(s)U(s)f ds as t → 0. -/
theorem smooth_mem_D {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (f : E) :
    G.smooth φ f ∈ G.D := by
  have hc : Continuous φ := hφ.continuous
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hc' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hs' : HasCompactSupport (deriv φ) := hs.deriv
  obtain ⟨C, hC⟩ := hs'.exists_bound_of_continuous hc'
  obtain ⟨R, hR⟩ := hs'.isCompact.isBounded.subset_closedBall 0
  have bound : ∀ s : ℝ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖(-deriv φ (s - t)) • G.U s f‖ ≤
      Set.indicator (Metric.closedBall 0 (R + 1)) (fun _ => C * ‖f‖) s := by
    intro s t ht
    rw [norm_smul, norm_neg, G.norm_map]
    by_cases hsR : s ∈ Metric.closedBall (0 : ℝ) (R + 1)
    · rw [Set.indicator_of_mem hsR]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [Set.indicator_of_not_mem hsR]
      have hz : deriv φ (s - t) = 0 := by
        apply image_eq_zero_of_nmem_tsupport
        intro hmem
        apply hsR
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
        rw [Metric.mem_ball, dist_zero_right] at ht
        calc ‖s‖ = ‖(s - t) + t‖ := by rw [sub_add_cancel]
          _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
          _ ≤ R + 1 := by linarith
      rw [hz, norm_zero, zero_mul]
  have diff : ∀ s t : ℝ, HasDerivAt (fun t => φ (s - t) • G.U s f)
      ((-deriv φ (s - t)) • G.U s f) t := by
    intro s t
    have h1 : HasDerivAt (fun t => φ (s - t)) (deriv φ (s - t) * -1) t :=
      (hd (s - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub s)
    exact (h1.smul_const (G.U s f)).congr_deriv (by rw [mul_neg_one])
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun t s => φ (s - t) • G.U s f) (F' := fun t s => (-deriv φ (s - t)) • G.U s f)
    one_pos
    (Eventually.of_forall fun t =>
      ((hc.comp (continuous_id.sub continuous_const)).smul (G.cont f)).aestronglyMeasurable)
    (by simpa using G.integrable_smul hc hs f)
    (((hc'.comp (continuous_id.sub continuous_const)).neg.smul (G.cont f)).aestronglyMeasurable)
    (Eventually.of_forall fun s t ht => bound s t ht)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)))
    (Eventually.of_forall fun s t _ => diff s t)
  have hF : ∀ t, (∫ s, φ (s - t) • G.U s f) = G.U t (G.smooth φ f) := fun t =>
    (G.U_smooth hc hs f t).symm
  have h0 : (∫ s, φ (s - 0) • G.U s f) = G.smooth φ f := by simp [smooth]
  refine ⟨_, (hasDerivAt_iff_tendsto_slope_zero.mp key.2).congr fun t => ?_⟩
  simp only [zero_add, hF, h0, q, G.U_zero]

/-- l. 7818 — φ_ε(s) = (1/ε)φ(s/ε). -/
def scaled (φ : ℝ → ℝ) (ε : ℝ) (s : ℝ) : ℝ := (1 / ε) * φ (s / ε)

theorem scaled_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ε : ℝ) : ContDiff ℝ ∞ (scaled φ ε) :=
  contDiff_const.mul (hφ.comp (contDiff_id.div_const ε))

theorem scaled_hasCompactSupport {φ : ℝ → ℝ} (hs : HasCompactSupport φ) {ε : ℝ} (hε : ε ≠ 0) :
    HasCompactSupport (scaled φ ε) := by
  have h := hs.comp_smul (inv_ne_zero hε)
  refine h.mono fun s hs' => ?_
  rw [Function.mem_support] at hs' ⊢
  simp only [scaled] at hs'
  show φ (ε⁻¹ • s) ≠ 0
  rw [smul_eq_mul, inv_mul_eq_div]
  exact right_ne_zero_of_mul hs'

theorem integral_scaled (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) : ∫ s, scaled φ ε s = ∫ s, φ s := by
  simp only [scaled]
  rw [integral_mul_left, Measure.integral_comp_div, abs_of_pos hε, smul_eq_mul, ← mul_assoc,
    one_div, inv_mul_cancel₀ hε.ne', one_mul]

theorem integral_abs_scaled (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s, |scaled φ ε s| = ∫ s, |φ s| := by
  simp only [scaled, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
  rw [integral_mul_left, Measure.integral_comp_div (fun s => |φ s|), abs_of_pos hε, smul_eq_mul,
    ← mul_assoc, one_div, inv_mul_cancel₀ hε.ne', one_mul]

/-- ll. 7818–7819 — f_{φ_ε} → f as ε → 0, by strong continuity of U(s): for every δ > 0 some ε > 0
    gives ‖f_{φ_ε} − f‖ ≤ δ ∫|φ|. -/
theorem smooth_approx {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (h1 : ∫ s, φ s = 1) (f : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ‖G.smooth (scaled φ ε) f - f‖ ≤ (∫ s, |φ s|) * δ := by
  have hc : Continuous φ := hφ.continuous
  obtain ⟨η, hη, hU⟩ := Metric.continuousAt_iff.mp (G.cont f).continuousAt δ hδ
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set R0 := max R 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  refine ⟨η / (R0 + 1), div_pos hη (by linarith), ?_⟩
  set ε := η / (R0 + 1) with hεdef
  have hε : 0 < ε := div_pos hη (by linarith)
  have hsc : Continuous (scaled φ ε) := (scaled_contDiff hφ ε).continuous
  have hss : HasCompactSupport (scaled φ ε) := scaled_hasCompactSupport hs hε.ne'
  have hint : Integrable (scaled φ ε) := hsc.integrable_of_hasCompactSupport hss
  have e1 : (∫ s, scaled φ ε s • f) = f := by
    rw [integral_smul_const, integral_scaled φ hε, h1, one_smul]
  have e2 : G.smooth (scaled φ ε) f - f = ∫ s, scaled φ ε s • (G.U s f - f) := by
    simp only [smul_sub]
    rw [integral_sub (G.integrable_smul hsc hss f) (hint.smul_const f), e1, smooth]
  rw [e2]
  have hb : ∀ s, ‖scaled φ ε s • (G.U s f - f)‖ ≤ |scaled φ ε s| * δ := by
    intro s
    rw [norm_smul, Real.norm_eq_abs]
    by_cases h0 : scaled φ ε s = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hne : φ (s / ε) ≠ 0 := right_ne_zero_of_mul h0
      have hmem := hR (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
        abs_of_pos hε, div_le_iff₀ hε] at hmem
      have hlt : dist s 0 < η := by
        rw [dist_zero_right, Real.norm_eq_abs]
        calc |s| ≤ R * ε := hmem
          _ ≤ R0 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
          _ < η := by
            rw [hεdef, mul_div_assoc']
            rw [div_lt_iff₀ (by linarith)]
            nlinarith
      have := hU hlt
      rw [dist_eq_norm, G.U_zero] at this
      exact this.le
  calc ‖∫ s, scaled φ ε s • (G.U s f - f)‖ ≤ ∫ s, |scaled φ ε s| * δ :=
        norm_integral_le_of_norm_le (hint.abs.mul_const δ) (Eventually.of_forall hb)
    _ = (∫ s, |φ s|) * δ := by rw [integral_mul_right, integral_abs_scaled φ hε]

/-- ll. 7814–7819 — D(H) is dense in the Hilbert space. -/
theorem dense_D : Dense (G.D : Set E) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set φ := b.normed volume
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hs : HasCompactSupport φ := b.hasCompactSupport_normed
  have h1 : ∫ s, φ s = 1 := b.integral_normed
  rw [Metric.dense_iff]
  intro f r hr
  set A := ∫ s, |φ s|
  have hA : 0 ≤ A := integral_nonneg fun s => abs_nonneg _
  obtain ⟨ε, hε, hle⟩ := G.smooth_approx hφ hs h1 f (δ := r / (A + 1)) (div_pos hr (by linarith))
  refine ⟨G.smooth (scaled φ ε) f, ?_, G.smooth_mem_D (scaled_contDiff hφ ε)
    (scaled_hasCompactSupport hs hε.ne') f⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc _ ≤ A * (r / (A + 1)) := hle
    _ < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

/-! ### Self-adjointness (ll. 7808–7810, 7820–7821) -/

/-- Every g in the domain of H† lies in D(H), and Hg = H†g. -/
theorem adjoint_domain_le (g : E) (hg : g ∈ G.H†.domain) :
    ∃ hd : g ∈ G.D, G.H ⟨g, hd⟩ = G.H† ⟨g, hg⟩ := by
  set w := G.H† ⟨g, hg⟩
  have hadj : ∀ y : G.D, ⟪G.H y, g⟫ = ⟪(y : E), w⟫ := by
    intro y
    have h := (LinearPMap.adjoint_isFormalAdjoint G.dense_D) ⟨g, hg⟩ y
    rw [← inner_conj_symm (G.H y) g, ← h, inner_conj_symm]
  have key : ∀ t, G.U t g - g = ∫ s in (0 : ℝ)..t, G.U s (I • w) := by
    intro t
    refine G.dense_D.eq_of_inner_right fun x => ?_
    have hψ : ∀ r, HasDerivAt (fun r => ⟪G.U (-r) x, g⟫) ⟪(x : E), G.U r (I • w)⟫ r := by
      intro r
      have h1 : HasDerivAt (fun r => G.U (-r) x) ((-1 : ℝ) • G.U (-r) (I • G.H x)) r :=
        HasDerivAt.scomp r (G.hasDerivAt_orbit x (-r)) (hasDerivAt_neg r)
      have h2 := h1.inner (𝕜 := ℂ) (hasDerivAt_const r g)
      convert h2 using 1
      rw [inner_zero_right, zero_add, neg_one_smul, inner_neg_left,
        _root_.map_smul (G.U (-r)) I (G.H x), inner_smul_left, Complex.conj_I, ← G.H_U x (-r), hadj,
        G.inner_adj, neg_neg, _root_.map_smul (G.U r) I w, inner_smul_right]
      ring
    have hint : IntervalIntegrable (fun r => ⟪(x : E), G.U r (I • w)⟫) volume 0 t :=
      (continuous_const.inner (G.cont _)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hψ r) hint
    have e : (∫ r in (0 : ℝ)..t, ⟪(x : E), G.U r (I • w)⟫) =
        ⟪(x : E), ∫ r in (0 : ℝ)..t, G.U r (I • w)⟫ := by
      have := (innerSL ℂ (x : E)).intervalIntegral_comp_comm ((G.cont (I • w)).intervalIntegrable (μ := volume) 0 t)
      simpa only [innerSL_apply] using this
    rw [← e, hftc, G.inner_adj, G.inner_adj, neg_neg, neg_neg, G.U_zero, inner_sub_right]
  obtain ⟨hd, hH⟩ := G.mem_D_of_integral g (I • w) key
  exact ⟨hd, by rw [hH, smul_smul, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_smul]⟩

/-- ll. 7809, 7820–7821 — Stone's theorem: the generator of a strongly continuous one-parameter
    unitary group, on the dense domain D(H), is self-adjoint: H† = H. -/
theorem H_selfAdjoint : IsSelfAdjoint G.H := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : G.H ≤ G.H† := LinearPMap.IsFormalAdjoint.le_adjoint G.dense_D G.symmetric
  have hdom : G.H.domain = G.H†.domain :=
    le_antisymm hle.1 fun g hg => (G.adjoint_domain_le g hg).1
  exact (LinearPMap.eq_of_le_of_domain_eq hle hdom).symm

/-! ### Spec(H) ⊂ ℝ (ll. 7809–7810, 7821–7822) -/

omit [CompleteSpace E] in
theorem inner_H_real (f : G.D) : (⟪(f : E), G.H f⟫).im = 0 := by
  have h := G.symmetric f f
  rw [← inner_conj_symm] at h
  exact Complex.conj_eq_iff_im.mp h

omit [CompleteSpace E] in
theorem im_bound (μ : ℂ) (f : G.D) : |μ.im| * ‖(f : E)‖ ≤ ‖G.H f - μ • (f : E)‖ := by
  have hreal := G.inner_H_real f
  have h1 : (⟪(f : E), G.H f - μ • (f : E)⟫).im = -(μ.im * ‖(f : E)‖ ^ 2) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, hreal]
    simp [Complex.mul_im, sq]
  have h2 : |μ.im| * ‖(f : E)‖ ^ 2 ≤ ‖(f : E)‖ * ‖G.H f - μ • (f : E)‖ := by
    calc |μ.im| * ‖(f : E)‖ ^ 2 = |(⟪(f : E), G.H f - μ • (f : E)⟫).im| := by
          rw [h1, _root_.abs_neg, _root_.abs_mul, _root_.abs_of_nonneg (sq_nonneg ‖(f : E)‖)]
      _ ≤ ‖⟪(f : E), G.H f - μ • (f : E)⟫‖ :=
          (Complex.abs_im_le_abs _).trans_eq (Complex.norm_eq_abs _).symm
      _ ≤ _ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (f : E)) with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ hpos
    rw [show ‖(f : E)‖ * (|μ.im| * ‖(f : E)‖) = |μ.im| * ‖(f : E)‖ ^ 2 by ring]
    exact h2

/-- For Im μ ≠ 0, H − μ maps D(H) one-to-one onto the space, with ‖f‖ ≤ |Im μ|⁻¹‖(H − μ)f‖. -/
theorem resolvent_of_im_ne (μ : ℂ) (hμ : μ.im ≠ 0) : μ ∈ ResolventSet G.H := by
  have hC : 0 < |μ.im| := abs_pos.mpr hμ
  have bnd : ∀ f : G.D, ‖(f : E)‖ ≤ |μ.im|⁻¹ * ‖G.H f - μ • (f : E)‖ := fun f => by
    rw [le_inv_mul_iff₀ hC]
    exact G.im_bound μ f
  set L : G.H.domain →ₗ[ℂ] E := G.H.toFun - μ • G.H.domain.subtype with hLdef
  have hL : ∀ f : G.H.domain, L f = G.H f - μ • (f : E) := fun f => rfl
  have hLsub : ∀ f g : G.H.domain, L (f - g) = L f - L g := fun f g => map_sub L f g
  refine ⟨⟨?_, ?_⟩, |μ.im|⁻¹, bnd⟩
  · intro f g hfg
    have hz : L (f - g) = 0 := by
      rw [hLsub, hL, hL]
      exact sub_eq_zero.mpr hfg
    have h := bnd (f - g)
    rw [← hL, hz, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (Subtype.ext_iff.mpr (by
      simpa using norm_le_zero_iff.mp h))
  · have hclosed : IsClosed (LinearMap.range L : Set E) := by
      apply IsSeqClosed.isClosed
      intro y z hy hz
      choose f hf using fun n => LinearMap.mem_range.mp (hy n)
      have hcauchy : CauchySeq (fun n => (f n : E)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε * |μ.im|) (mul_pos hε hC)
        refine ⟨N, fun m hm n hn => ?_⟩
        have h := bnd (f m - f n)
        rw [← hL, hLsub, hf, hf] at h
        have hmn := hN m hm n hn
        rw [dist_eq_norm] at hmn ⊢
        calc ‖(f m : E) - f n‖ = ‖((f m - f n : G.D) : E)‖ := by rw [Submodule.coe_sub]
          _ ≤ |μ.im|⁻¹ * ‖y m - y n‖ := h
          _ < |μ.im|⁻¹ * (ε * |μ.im|) := mul_lt_mul_of_pos_left hmn (inv_pos.mpr hC)
          _ = ε := by field_simp
      obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hHf : Tendsto (fun n => G.H (f n)) atTop (𝓝 (z + μ • g)) := by
        have e : ∀ n, G.H (f n) = y n + μ • (f n : E) := fun n => by
          rw [← hf n, hL]
          abel
        simp_rw [e]
        exact hz.add (hg.const_smul μ)
      have hgraph : (g, z + μ • g) ∈ G.H.graph :=
        G.H_isClosed.mem_of_tendsto (hg.prod_mk_nhds hHf)
          (Eventually.of_forall fun n => LinearPMap.mem_graph G.H (f n))
      obtain ⟨g', hg1, hg2⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
      refine ⟨g', ?_⟩
      rw [hL, hg2, hg1]
      simp
    have horth : (LinearMap.range L)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [Submodule.mem_orthogonal] at hv
      have hex : ∀ x : G.H.domain, ⟪(starRingEnd ℂ μ) • v, (x : E)⟫ = ⟪v, G.H x⟫ := by
        intro x
        have h0 : ⟪G.H x - μ • (x : E), v⟫ = 0 := hv _ ⟨x, rfl⟩
        rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h0
        rw [inner_smul_left, Complex.conj_conj, ← inner_conj_symm v (G.H x), h0, map_mul,
          Complex.conj_conj, inner_conj_symm]
      have hv' : v ∈ G.H†.domain := LinearPMap.mem_adjoint_domain_of_exists v ⟨_, hex⟩
      have hHv : G.H† ⟨v, hv'⟩ = (starRingEnd ℂ μ) • v :=
        LinearPMap.adjoint_apply_eq G.dense_D ⟨v, hv'⟩ hex
      obtain ⟨hd, hH⟩ := G.adjoint_domain_le v hv'
      have hb := G.im_bound (starRingEnd ℂ μ) ⟨v, hd⟩
      rw [hH, hHv] at hb
      simp only [sub_self, norm_zero, Complex.conj_im, abs_neg] at hb
      have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
      exact norm_le_zero_iff.mp this
    have htop : LinearMap.range L = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq]
      exact Submodule.topologicalClosure_eq_top_iff.mpr horth
    intro z
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top : z ∈ LinearMap.range L)
    exact ⟨f, (hL f).symm.trans hf⟩

/-- ll. 7810, 7821–7822 — Spec(H) ⊂ ℝ. -/
theorem spectrum_real (μ : ℂ) (hμ : μ ∈ Spec G.H) : μ.im = 0 := by
  by_contra h
  exact hμ (G.resolvent_of_im_ne μ h)

/-! ### U(s) = exp(isH), and H is unique (l. 7809) -/

/-- U(s) = exp(isH) at the generator: for every f in D(T), (U(s)f − f)/s → iTf as s → 0. -/
def Generates (T : E →ₗ.[ℂ] E) : Prop :=
  ∀ f : T.domain, Tendsto (G.q f) (𝓝[≠] 0) (𝓝 (I • T f))

omit [CompleteSpace E] in
theorem generates_H : G.Generates G.H := G.tendsto_q

/-- exp(isH) is determined by H: two strongly continuous unitary groups with the same generator
    are the same group. -/
theorem group_unique (G' : UnitaryGroup E) (h : G'.H = G.H) : G'.U = G.U := by
  have hdom : G'.D = G.D := congrArg LinearPMap.domain h
  have hval : ∀ (y : E) (hy : y ∈ G.D) (hy' : y ∈ G'.D), G'.H ⟨y, hy'⟩ = G.H ⟨y, hy⟩ := by
    intro y hy hy'
    obtain ⟨_, h2⟩ := LinearPMap.ext_iff.mp h
    exact h2 rfl
  have onD : ∀ t, ∀ x : G.D, G'.U t x = G.U t x := by
    intro t x
    have hx' : (x : E) ∈ G'.D := hdom.ge x.2
    have hmem : ∀ τ, G'.U τ x ∈ G.D := fun τ => hdom.le (G'.U_mem_D ⟨x, hx'⟩ τ)
    let a : ℝ → G.D := fun τ => ⟨G'.U τ x, hmem τ⟩
    let b : ℝ → G.D := fun τ => ⟨G.U τ x, G.U_mem_D x τ⟩
    have hHa : ∀ τ, G.H (a τ) = G'.U τ (G'.H ⟨x, hx'⟩) := fun τ => by
      rw [← hval _ (a τ).2 (G'.U_mem_D ⟨x, hx'⟩ τ)]
      exact G'.H_U ⟨x, hx'⟩ τ
    have hHb : ∀ τ, G.H (b τ) = G.U τ (G.H x) := fun τ => G.H_U x τ
    have hw : ∀ τ, HasDerivAt (fun τ => G'.U τ x - G.U τ x) (I • G.H (a τ - b τ)) τ := by
      intro τ
      have h1 := G'.hasDerivAt_orbit ⟨x, hx'⟩ τ
      have h2 := G.hasDerivAt_orbit x τ
      convert h1.sub h2 using 1
      rw [LinearPMap.map_sub, hHa, hHb, smul_sub, _root_.map_smul, _root_.map_smul]
    have hψ : ∀ τ, HasDerivAt (fun τ => ⟪G'.U τ x - G.U τ x, G'.U τ x - G.U τ x⟫) 0 τ := by
      intro τ
      convert (hw τ).inner (𝕜 := ℂ) (hw τ) using 1
      have hab : ((a τ - b τ : G.D) : E) = G'.U τ x - G.U τ x := rfl
      rw [← hab, inner_smul_right, inner_smul_left, Complex.conj_I, G.symmetric (a τ - b τ)]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun τ => (hψ τ).differentiableAt)
      (fun τ => (hψ τ).deriv) t 0
    simp only [G.U_zero, G'.U_zero, sub_self, inner_zero_left] at hconst
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hconst)
  funext t
  refine ContinuousLinearMap.ext fun x => ?_
  have := Continuous.ext_on G.dense_D (G'.U t).continuous (G.U t).continuous
    (fun y hy => onD t ⟨y, hy⟩)
  exact congrFun this x

/-- The generator is unique: a self-adjoint T with U(s) = exp(isT) is H. -/
theorem H_unique (T : E →ₗ.[ℂ] E) (hT : IsSelfAdjoint T) (hgen : G.Generates T) : T = G.H := by
  have hle : T ≤ G.H := by
    refine ⟨fun f hf => ⟨_, hgen ⟨f, hf⟩⟩, fun x y hxy => ?_⟩
    have h1 : Tendsto (G.q y) (𝓝[≠] 0) (𝓝 (I • T x)) := by
      rw [← hxy]
      exact hgen x
    rw [H_apply, G.lim0_eq h1, smul_smul, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg],
      one_smul]
  have hTd : T† = T := LinearPMap.isSelfAdjoint_def.mp hT
  have hHd : G.H† = G.H := LinearPMap.isSelfAdjoint_def.mp G.H_selfAdjoint
  have hfa : T.IsFormalAdjoint G.H† := by
    intro x y
    obtain ⟨x', hx'1, hx'2⟩ := LinearPMap.exists_of_le hle x
    rw [hx'2, ← inner_conj_symm, ← (LinearPMap.adjoint_isFormalAdjoint G.dense_D y x'), hx'1,
      inner_conj_symm]
  have hge : G.H† ≤ T† := LinearPMap.IsFormalAdjoint.le_adjoint hT.dense_domain hfa
  rw [hTd, hHd] at hge
  exact le_antisymm hle hge

/-- l. 7809 — Stone's Theorem [88], constructed. Let U(s) be a strongly continuous one-parameter
    unitary group on a Hilbert space. Its generator H, on the domain D(H) of l. 7812, is densely
    defined (ll. 7814–7819), closed (l. 7820) and self-adjoint (l. 7821); U(s) = exp(isH), with H
    the only self-adjoint operator so generating U and U the only group with generator H; and
    Spec(H) ⊂ ℝ (ll. 7810, 7822). -/
theorem stone :
    Dense (G.H.domain : Set E) ∧ G.H.IsClosed ∧ IsSelfAdjoint G.H ∧ G.Generates G.H ∧
      (∀ T : E →ₗ.[ℂ] E, IsSelfAdjoint T → G.Generates T → T = G.H) ∧
      (∀ G' : UnitaryGroup E, G'.H = G.H → G'.U = G.U) ∧
      (∀ μ ∈ Spec G.H, μ.im = 0) :=
  ⟨G.dense_D, G.H_isClosed, G.H_selfAdjoint, G.generates_H, G.H_unique,
    fun G' h => G.group_unique G' h, G.spectrum_real⟩

end Complete

end UnitaryGroup

end UEF.Stone
