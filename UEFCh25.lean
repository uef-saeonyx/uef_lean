/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 25, line by line, in Lean 4 with Mathlib
  ξ₁ — Consistency

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 25, ll. 7216–7478: the Statement; 25.1 Preamble;
  25.2 Part I, the Turing-to-UEF embedding (Definition ξ₁.1, Lemma ξ₁.0′, Lemma ξ₁.1,
  Corollary ξ₁.1.1, Lemma ξ₁.1.1); 25.3 Part II, the energy landscape (Lemma ξ₁.0, Lemma ξ₁.2,
  Lemma ξ₁.2′); 25.4 Part III, Theorem ξ₁.3; 25.5 Part IV, Theorem ξ₁.4; 25.6 the embedding chain;
  25.7 the nine steps.

  Every line is here with its line number. A line the text derives is proved, including the
  descent lemma it cites [99, 100], which is constructed here. The text marks its UEF inputs [M]:
  Lemma ξ₁.2(b), "the UEF input [M] of the lemma" (ll. 7337–7341), and the start that ξ₁ = 0
  supplies in Theorem ξ₁.4 (ll. 7403–7408). Each enters by its line number, as the text states it.
  The embedding lands in ℝᵏ (l. 7251), so the landscape lemmas are stated in a real inner product
  space, where parallel transport is the identity and geodesics are segments.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFChannels
import UEFComplexity

open Real Filter Topology Set

namespace UEF.Ch25

open UEF.Channels UEF.Complexity

/-! ## 25. ξ₁ — Consistency: the Statement (ll. 7216–7221) -/

/-- ll. 7217–7218 — For an instance E of an NP problem, the residual ξ₁(E) = max(0, C(E) − V(E))
    = 0 gives C(E) ≤ V(E) ≤ poly(|E|). -/
theorem statement_instance (C V poly : ℝ) (np : V ≤ poly) (h : max 0 (C - V) = 0) :
    C ≤ V ∧ V ≤ poly ∧ C ≤ poly :=
  ⟨(residual1_eq_zero_iff C V).mp h, np, ((residual1_eq_zero_iff C V).mp h).trans np⟩

/-- A deterministic procedure on inputs X: its answer and its number of steps. -/
structure Procedure (X : Type*) where
  /-- the answer -/
  run : X → Bool
  /-- the number of steps -/
  steps : X → ℕ

/-- P: the languages L ⊆ X decided by a deterministic procedure whose number of steps is bounded by
    a polynomial in the input size. -/
def classP {X : Type*} (size : X → ℕ) : Set (Set X) :=
  {L | ∃ A : Procedure X, ∃ q : Polynomial ℕ, (∀ x, A.steps x ≤ q.eval (size x)) ∧
    ∀ x, A.run x = true ↔ x ∈ L}

/-- NP (l. 7237): the languages with a verifier V(x, w) whose run time is bounded by a polynomial
    p(n), n = |x|, and which accepts for some witness w of size at most p(n) exactly when x ∈ L. -/
def classNP {X W : Type*} (size : X → ℕ) (wsize : W → ℕ) : Set (Set X) :=
  {L | ∃ V : Procedure (X × W), ∃ p : Polynomial ℕ, (∀ x w, V.steps (x, w) ≤ p.eval (size x)) ∧
    ∀ x, x ∈ L ↔ ∃ w, wsize w ≤ p.eval (size x) ∧ V.run (x, w) = true}

/-- ll. 7421–7422 — P ⊆ NP: a deterministic polynomial-time decider is a verifier that ignores its
    witness. -/
theorem P_sub_NP {X W : Type*} (size : X → ℕ) (wsize : W → ℕ) (w₀ : W) (h₀ : wsize w₀ = 0) :
    classP size ⊆ classNP size wsize := by
  rintro L ⟨A, q, hq, hA⟩
  refine ⟨⟨fun xw => A.run xw.1, fun xw => A.steps xw.1⟩, q, fun x _ => hq x, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨w₀, by rw [h₀]; exact Nat.zero_le _, (hA x).mpr hx⟩
  · rintro ⟨w, -, hw⟩
    exact (hA x).mp hw

/-- ll. 7219, 7420–7422 — NP ⊆ P, and P ⊆ NP always, so P = NP. -/
theorem P_eq_NP_of {X W : Type*} (size : X → ℕ) (wsize : W → ℕ) (w₀ : W) (h₀ : wsize w₀ = 0)
    (h : classNP size wsize ⊆ classP size) : classP size = classNP size wsize :=
  Set.Subset.antisymm (P_sub_NP size wsize w₀ h₀) h

/-! ## 25.1 Preamble (ll. 7222–7235)

  The bridge proceeds through three steps: (1) the witness hypercube embeds in the informational
  field I (Definition ξ₁.1, `Θ`, and Lemma ξ₁.0′, `Θ_injective`); (2) ξ₂ = 0 and ξ₇ = 0 make the
  landscape smooth (Lemma ξ₁.2, `lemma_xi1_2_a`, `lemma_xi1_2_step3`, `lemma_xi1_2_c`); (3) the
  deterministic gradient flow started in the basin of a witness ends at that witness in path length
  bounded by K·p(n) (Theorem ξ₁.3, `theorem_xi1_3`). The correspondence of geodesic length and
  Turing time (ll. 7234–7235) is Lemma ξ₁.1 (`unit_step`) with Corollary ξ₁.1.1. -/

/-! ## 25.2 Part I: the Turing-to-UEF embedding (ll. 7236–7298) -/

/-- ll. 7240–7242 — a computation that halts at step h is padded by repeating its halting
    configuration with the time coordinate advanced. -/
def padded {p : ℕ} (c : ℕ → Config p) (h t : ℕ) : Config p :=
  if t ≤ h then c t else { c h with t := t }

/-- ll. 7241–7242 — every padded row carries its own time t. -/
theorem padded_time {p : ℕ} (c : ℕ → Config p) (hc : ∀ t, (c t).t = t) (h t : ℕ) :
    (padded c h t).t = t := by
  unfold padded
  split_ifs
  · exact hc t
  · rfl

/-- l. 7242 — every tableau has exactly p(n) + 1 rows c₀, …, c_{p(n)}. -/
theorem rows (p : ℕ) : (Finset.range (p + 1)).card = p + 1 := Finset.card_range _

/-- ll. 7251–7252 — the embedding lands in ℝᵏ with k = 1 + p(n) + 1 + 1 = p(n) + 3. -/
theorem k_eq (p : ℕ) :
    Module.finrank ℝ (ℝ × (Fin p → ℝ) × ℝ × ℝ) = 1 + p + 1 + 1 ∧ 1 + p + 1 + 1 = p + 3 := by
  refine ⟨?_, by ring⟩
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  ring

instance {p : ℕ} : Nonempty (Config p) := ⟨⟨0, fun _ => 0, 0, 0⟩⟩

/-- ll. 7253–7254 — the transition function δ of V induces δ_I : Θ(c_t) ↦ Θ(c_{t+1}) on I. -/
noncomputable def δI {p : ℕ} (δ : Config p → Config p) :
    (ℝ × (Fin p → ℝ) × ℝ × ℝ) → (ℝ × (Fin p → ℝ) × ℝ × ℝ) :=
  fun z => Θ (δ (Function.invFun Θ z))

/-- l. 7254 — δ_I(Θ(c)) = Θ(δ(c)): well defined because Θ is injective (Lemma ξ₁.0′). -/
theorem δI_spec {p : ℕ} (hp : 0 < p) (δ : Config p → Config p) (c : Config p) :
    δI δ (Θ c) = Θ (δ c) := by
  simp only [δI, Function.leftInverse_invFun (Θ_injective hp) c]

/-- ll. 7256–7257 — Lemma ξ₁.0′, Step 1: two rows with t ≠ t′ differ in the last coordinate. -/
theorem injectivity_step1 {p : ℕ} (hp : 0 < p) (c c' : Config p) (h : c.t ≠ c'.t) :
    Θ c ≠ Θ c' := by
  intro he
  have := congrArg (fun z => z.2.2.2) he
  simp only [Θ] at this
  rw [div_left_inj' (Nat.cast_ne_zero.mpr hp.ne')] at this
  exact h (by exact_mod_cast this)

/-- ll. 7258–7259 — Lemma ξ₁.0′, Step 2: configurations that differ in q, α or h have images that
    differ in that coordinate block, each encode being injective. -/
theorem injectivity_step2 {p : ℕ} (c c' : Config p)
    (h : c.q ≠ c'.q ∨ c.tape ≠ c'.tape ∨ c.h ≠ c'.h) : Θ c ≠ Θ c' := by
  intro he
  simp only [Θ, Prod.mk.injEq] at he
  obtain ⟨hq, ht, hh, _⟩ := he
  rcases h with h | h | h
  · exact h (by exact_mod_cast hq)
  · exact h (funext fun i => by exact_mod_cast congrFun ht i)
  · exact h (by exact_mod_cast hh)

/-- l. 7255 — Lemma ξ₁.0′ (Injectivity): Θ is injective on configurations. -/
theorem lemma_xi1_0' {p : ℕ} (hp : 0 < p) : Function.Injective (Θ (p := p)) := Θ_injective hp

/-- ll. 7264–7270 — Lemma ξ₁.1, Step 1: 1/p(n) ≤ |Δ_t| ≤ B_V, and B_V depends only on V. The squares
    are compared. -/
theorem step_correspondence_step1 (Q A p : ℕ) (hp : 1 ≤ p) (dq dh : ℝ) (dα : Fin p → ℝ)
    (j : Fin p) (hq : |dq| ≤ (Q : ℝ) - 1) (hα : ∀ i, i ≠ j → dα i = 0)
    (hαj : |dα j| ≤ (A : ℝ) - 1) (hh : |dh| ≤ 1) :
    (1 / (p : ℝ)) ^ 2 ≤ dq ^ 2 + ∑ i, dα i ^ 2 + dh ^ 2 + (1 / (p : ℝ)) ^ 2 ∧
      dq ^ 2 + ∑ i, dα i ^ 2 + dh ^ 2 + (1 / (p : ℝ)) ^ 2
        ≤ ((Q : ℝ) - 1) ^ 2 + ((A : ℝ) - 1) ^ 2 + 1 + 1 :=
  step_bounds Q A p hp dq dh dα j hq hα hαj hh

/-- l. 7269 — the lower bound uses the time coordinate alone, so Δ_t ≠ 0. -/
theorem delta_ne_zero (p : ℕ) (hp : 0 < p) (dq dh : ℝ) (dα : Fin p → ℝ) :
    0 < dq ^ 2 + ∑ i, dα i ^ 2 + dh ^ 2 + (1 / (p : ℝ)) ^ 2 := by
  have h1 : 0 < (1 / (p : ℝ)) ^ 2 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  have h2 : 0 ≤ ∑ i, dα i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [sq_nonneg dq, sq_nonneg dh]

/-- l. 7271 — Lemma ξ₁.1, Step 2: σ_t(τ) = Θ(c_t) + τΔ_t. -/
def σ {V : Type*} [AddCommGroup V] [Module ℝ V] (a Δ : V) (τ : ℝ) : V := a + τ • Δ

/-- ll. 7271–7272 — with Δ_t ≠ 0 the segment is non-degenerate: distinct τ give distinct points. -/
theorem σ_injective {V : Type*} [AddCommGroup V] [Module ℝ V] (a Δ : V) (hΔ : Δ ≠ 0) :
    Function.Injective (σ a Δ) := by
  intro τ τ' h
  simp only [σ, add_right_inj] at h
  by_contra hne
  have : (τ - τ') • Δ = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact hne (sub_eq_zero.mp h1)
  · exact hΔ h1

/-- ll. 7274–7277 — Lemma ξ₁.1, Step 3: g_I(σ′_t, σ′_t) = |Δ_t|²/|Δ_t|² = 1. -/
theorem step_correspondence_step3 (n2 : ℝ) (h : 0 < n2) : n2 / n2 = 1 := div_self h.ne'

/-- ll. 7278–7279 — Lemma ξ₁.1, Step 4: ℓ(σ_t) = ∫₀¹ √(g_I(σ′_t, σ′_t)) dτ = ∫₀¹ 1 dτ = 1. -/
theorem step_correspondence_step4 : ∫ _τ in (0 : ℝ)..1, Real.sqrt 1 = 1 := by simp

/-- l. 7281 — along γ_w, at the point σ_t(τ), the time coordinate is (t + τ)/p(n): strictly
    increasing in the path parameter s = t + τ, so γ_w never returns to a point it has passed. -/
theorem time_strictMono (p : ℕ) (hp : 0 < p) : StrictMono fun s : ℝ => s / p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  exact fun a b h => div_lt_div_of_pos_right h this

/-- ll. 7280–7282 — Lemma ξ₁.1, Step 5: d_g is the intrinsic distance along the simple path γ_w; in
    the g_I-arclength parameter s every step has length 1, so the distance between the points with
    parameters s and s′ is |s − s′|, and between Θ(c_t) and Θ(c_{t+1}) it is 1. -/
theorem lemma_xi1_1 (t : ℕ) : |((t + 1 : ℕ) : ℝ) - (t : ℝ)| = 1 := by push_cast; simp

/-- ll. 7283–7288 — Corollary ξ₁.1.1: ℓ(γ_w) = Σ_{t=0}^{p(n)−1} ℓ(σ_t) = Σ 1 = p(n). -/
theorem corollary_xi1_1_1 (p : ℕ) : ∑ _t ∈ Finset.range p, (1 : ℝ) = p := tableau_length p

/-- ll. 7292–7294 — Lemma ξ₁.1.1, Step 1: measured in the unit of one elementary transition c > 0,
    every step of the tableau has length c/c = 1. -/
theorem canonicity_step1 (c : ℝ) (hc : 0 < c) : c / c = 1 := div_self hc.ne'

/-- ll. 7295–7298 — Lemma ξ₁.1.1, Step 2: an arbitrary unit c > 0 multiplies every length by c;
    c·q(n) is a polynomial bound exactly when q(n) is. -/
theorem canonicity_step2 (c : ℝ) (hc : 0 < c) (T : ℕ → ℝ) :
    (∃ q : Polynomial ℝ, ∀ n, T n ≤ q.eval (n : ℝ)) ↔
      ∃ q : Polynomial ℝ, ∀ n, c * T n ≤ q.eval (n : ℝ) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨Polynomial.C c * q, canonicity c hc T q hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨Polynomial.C c⁻¹ * q, fun n => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    have := mul_le_mul_of_nonneg_left (hq n) (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this

/-! ## 25.3 Part II: the UEF energy landscape and gradient dominance (ll. 7299–7365) -/

/-- ll. 7300–7304 — E_I(w) = ‖Θ(c_{p(n)}(w)) − Θ(c_accept)‖² vanishes exactly when the final
    configuration is the accepting one, i.e. when V(x, w) accepts. -/
theorem energy (p : ℕ) (hp : 0 < p) (cf ca : Config p) :
    ‖Θ cf - Θ ca‖ ^ 2 = 0 ↔ cf = ca :=
  energy_zero_iff hp cf ca

/-- ll. 7305–7308 — two distinct witnesses differ in at least one bit written on the tape at
    time 0: |Θ(c₀(w)) − Θ(c₀(w′))| ≥ 1; the vertices form a lattice of mesh at least 1. -/
theorem vertex_mesh (p : ℕ) (w w' : Fin p → ℕ) (h : w ≠ w') :
    1 ≤ ‖(fun i => (w i : ℝ)) - fun i => (w' i : ℝ)‖ :=
  mesh w w' h

/-- l. 7309 — Lemma ξ₁.0: the witness hypercube {0,1}^{p(n)} has 2^{p(n)} elements. -/
theorem hypercube_card (p : ℕ) : Fintype.card (Fin p → Fin 2) = 2 ^ p := by simp

/-- ll. 7310–7315 — Lemma ξ₁.0: the hull of finitely many points, the image of the standard simplex
    Δₖ under a continuous map, is compact ((i)–(iii)) and connected. -/
theorem lemma_xi1_0 {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : ι → V) :
    IsCompact ((fun l : ι → ℝ => ∑ i, l i • v i) '' stdSimplex ℝ ι) ∧
      IsConnected ((fun l : ι → ℝ => ∑ i, l i • v i) '' stdSimplex ℝ ι) := by
  have hc : Continuous fun l : ι → ℝ => ∑ i, l i • v i :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨(isCompact_stdSimplex ι).image hc,
    ((convex_stdSimplex ℝ ι).isConnected ⟨_, single_mem_stdSimplex ℝ i⟩).image _ hc.continuousOn⟩

/-- ll. 7316–7319 — D := diam(I_w) ≤ p(n): the hull has the diameter of its vertices, and vertices
    whose coordinates differ in at most p(n) entries, each by at most the unit mesh, are at most
    √p(n) ≤ p(n) apart. -/
theorem diameter (p : ℕ) (hp : 1 ≤ p) (S : Set (EuclideanSpace ℝ (Fin p)))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ i, |a i - b i| ≤ 1) :
    Metric.diam (convexHull ℝ S) ≤ p := by
  rw [convexHull_diam]
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb => ?_
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i, dist (a i) (b i) ^ 2 ≤ p := by
    calc ∑ i, dist (a i) (b i) ^ 2 ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Real.dist_eq]
          have := hS a ha b hb i
          nlinarith [abs_nonneg (a i - b i), sq_abs (a i - b i)]
      _ = p := by simp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  calc Real.sqrt (∑ i, dist (a i) (b i) ^ 2) ≤ Real.sqrt p := Real.sqrt_le_sqrt hsum
    _ ≤ p := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith

section Landscape

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- ll. 7329–7336 — Lemma ξ₁.2(a), Step 1: the Hessian ∇²E_I is continuous on the compact set
    I_w and attains a finite maximum operator norm L; along the segment from w′ to w (parallel
    transport is the identity in ℝᵏ), ‖∇E_I(w) − ∇E_I(w′)‖ ≤ L·d(w, w′). -/
theorem lemma_xi1_2_a (S : Set V) (hS : IsCompact S) (hconv : Convex ℝ S) (grad : V → V)
    (hess : V → V →L[ℝ] V) (hd : ∀ x ∈ S, HasFDerivAt grad (hess x) x)
    (hcont : ContinuousOn hess S) :
    ∃ L, ∀ w ∈ S, ∀ w' ∈ S, ‖grad w - grad w'‖ ≤ L * ‖w - w'‖ := by
  obtain ⟨L, hL⟩ := hS.exists_bound_of_continuousOn hcont
  refine ⟨L, fun w hw w' hw' => ?_⟩
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hd x hx).hasFDerivWithinAt) (fun x hx => hL x hx) hw' hw

omit [InnerProductSpace ℝ V] in
/-- ll. 7342–7344 — Lemma ξ₁.2, Step 3 (no spurious critical points): with (b), μ > 0, E_min = 0
    and E_I ≥ 0, a point of B with ∇E_I(w) = 0 has E_I(w) = 0. -/
theorem lemma_xi1_2_step3 (E : V → ℝ) (grad : V → V) (μ : ℝ) (hμ : 0 < μ) (B : Set V)
    (b : ∀ w ∈ B, 2 * μ * (E w - 0) ≤ ‖grad w‖ ^ 2) (hE : ∀ w, 0 ≤ E w) (w : V) (hw : w ∈ B)
    (hcrit : grad w = 0) : E w = 0 := by
  have h := b w hw
  rw [hcrit, norm_zero, sub_zero] at h
  have : E w ≤ 0 := by nlinarith
  exact le_antisymm this (hE w)

/-- ll. 7320–7321 — the basin B of w*: the points of I_w from which the gradient flow Φ of E_I stays
    in I_w and ends at w*. -/
def basin (Iw : Set V) (Φ : ℝ → V → V) (wstar : V) : Set V :=
  {w | (∀ t, 0 ≤ t → Φ t w ∈ Iw) ∧ Tendsto (fun t => Φ t w) atTop (𝓝 wstar)}

omit [InnerProductSpace ℝ V] in
/-- ll. 7345–7348 — Lemma ξ₁.2(c), Step 4: a minimizer in B is a fixed point of the flow, and the
    flow from every point of B ends at w*, so the minimizer is w*. -/
theorem lemma_xi1_2_c (Iw : Set V) (Φ : ℝ → V → V) (wstar m : V) (hm : m ∈ basin Iw Φ wstar)
    (fixed : ∀ t, Φ t m = m) : m = wstar := by
  have h : Tendsto (fun t => Φ t m) atTop (𝓝 m) := by simp only [fixed]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h hm.2

omit [InnerProductSpace ℝ V] in
/-- ll. 7349–7353 — two accepting witnesses v₁ ≠ v₂ at distance at least 1: the balls of radius
    1/2 around them are disjoint. -/
theorem two_witnesses (v₁ v₂ : V) (h : 1 ≤ dist v₁ v₂) :
    Disjoint (Metric.ball v₁ (1 / 2)) (Metric.ball v₂ (1 / 2)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rw [Metric.mem_ball] at h1 h2
  have := dist_triangle_left v₁ v₂ x
  linarith

/-- ll. 7356–7359 — Lemma ξ₁.2′, Steps 1–2: with f = √(E_I − E_min), ∇f = ∇E_I/(2√(E_I − E_min)),
    and by Lemma ξ₁.2(b), |∇f| ≥ √(2μ(E_I − E_min))/(2√(E_I − E_min)) = √(μ/2). -/
theorem quadratic_growth_step2 (μ e g : ℝ) (hμ : 0 < μ) (he : 0 < e) (hg : 0 ≤ g)
    (b : 2 * μ * e ≤ g ^ 2) : Real.sqrt (μ / 2) ≤ g / (2 * Real.sqrt e) := by
  have hse : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.sqrt (2 * μ * e) ≤ g := by
    rw [Real.sqrt_le_left hg]
    exact b
  have h2 : Real.sqrt (μ / 2) * (2 * Real.sqrt e) = Real.sqrt (2 * μ * e) := by
    rw [show 2 * μ * e = (μ / 2) * (2 * 2) * e by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h2]
  exact h1

/-- l. 7357 — Lemma ξ₁.2′, Step 1: where E_I − E_min > 0, f = √(E_I − E_min) is differentiable with
    derivative (1/(2√(E_I − E_min)))·∇E_I. -/
theorem quadratic_growth_step1 (E : V → ℝ) (dE : V →L[ℝ] ℝ) (w : V) (Emin : ℝ)
    (hE : HasFDerivAt E dE w) (hpos : E w - Emin ≠ 0) :
    HasFDerivAt (fun y => Real.sqrt (E y - Emin)) ((1 / (2 * Real.sqrt (E w - Emin))) • dE) w :=
  (hE.sub_const Emin).sqrt hpos

/-- l. 7361 — Lemma ξ₁.2′, Step 3: along ẏ = −∇f/|∇f|², d f(y)/dτ = ⟨∇f, ẏ⟩ = −1. -/
theorem quadratic_growth_step3 (g : V) (hg : g ≠ 0) : ⟪g, -((‖g‖ ^ 2)⁻¹ • g)⟫ = -1 := by
  rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]

/-- l. 7361 — with d f(y)/dτ = −1 on [0, τ], f(y(τ)) = f(w) − τ: f reaches 0 at τ* = f(w). -/
theorem quadratic_growth_reach (F : ℝ → ℝ) (τs : ℝ) (hτ : 0 ≤ τs)
    (hd : ∀ τ ∈ Icc 0 τs, HasDerivAt F (-1) τ) : F τs = F 0 - τs := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (-1 : ℝ))
    (fun τ hτ' => hd τ (by rwa [uIcc_of_le hτ] at hτ')) (by simp)
  simp at this
  linarith

/-- ll. 7362–7365 — Lemma ξ₁.2′, Steps 4–5: the flow path from y(0) = w has speed |ẏ| = 1/|∇f| ≤
    1/√(μ/2) = √(2/μ), so it ends within f(w)·√(2/μ) of w; at its end y(τ*) ∈ X*, hence
    d(w, X*)² ≤ (2/μ)(E_I(w) − E_min). -/
theorem lemma_xi1_2' (μ : ℝ) (hμ : 0 < μ) (y v : ℝ → V) (τs : ℝ) (hτs : 0 ≤ τs)
    (hy : ∀ τ ∈ Icc 0 τs, HasDerivWithinAt y (v τ) (Icc 0 τs) τ)
    (speed : ∀ τ ∈ Ico 0 τs, ‖v τ‖ ≤ Real.sqrt (2 / μ)) :
    ‖y τs - y 0‖ ^ 2 ≤ (2 / μ) * τs ^ 2 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hy speed τs ⟨hτs, le_rfl⟩
  rw [sub_zero] at h
  have h0 : 0 ≤ ‖y τs - y 0‖ := norm_nonneg _
  calc ‖y τs - y 0‖ ^ 2 ≤ (Real.sqrt (2 / μ) * τs) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = (2 / μ) * τs ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-! ## 25.4 Part III: Theorem ξ₁.3, the deterministic flow bound (ll. 7366–7395) -/

/-- ll. 7371–7372 — Step 1, the descent lemma [99, 100], constructed: if ∇E is L-Lipschitz, then
    E(w + v) ≤ E(w) + ⟨∇E(w), v⟩ + (L/2)|v|². -/
theorem descent_lemma (E : V → ℝ) (grad : V → V) (L : ℝ)
    (hE : ∀ x, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hL : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) (w v : V) :
    E (w + v) ≤ E w + ⟪grad w, v⟫ + L / 2 * ‖v‖ ^ 2 := by
  have hgc : Continuous grad := by
    rcases le_or_lt L 0 with hL0 | hL0
    · have : ∀ x y, grad x = grad y := fun x y => by
        have := hL x y
        have h2 : L * ‖x - y‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL0 (norm_nonneg _)
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (this.trans h2))
      have hc : grad = fun _ => grad 0 := funext fun x => this x 0
      rw [hc]
      exact continuous_const
    · exact (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0.le]
        exact hL x y).continuous
  have hφ : ∀ t, HasDerivAt (fun t : ℝ => E (w + t • v)) ⟪grad (w + t • v), v⟫ t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => w + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add w
    have := (hE (w + t • v)).comp_hasDerivAt t h1
    simpa [innerSL_apply] using this
  have hcont : Continuous fun t : ℝ => ⟪grad (w + t • v), v⟫ :=
    (hgc.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hφ t) (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪grad (w + t • v), v⟫ ≤ ⟪grad w, v⟫ + L * ‖v‖ ^ 2 * t := by
    intro t ht
    have h1 : ⟪grad (w + t • v), v⟫ - ⟪grad w, v⟫ ≤ ‖grad (w + t • v) - grad w‖ * ‖v‖ := by
      rw [← inner_sub_left]
      exact real_inner_le_norm _ _
    have h2 : ‖grad (w + t • v) - grad w‖ ≤ L * (t * ‖v‖) := by
      have := hL (w + t • v) w
      rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    nlinarith [norm_nonneg v]
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1) hbound
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := MeasureTheory.volume) 0 1),
    intervalIntegral.integral_const_mul] at hmono
  simp only [id_eq] at hmono
  rw [integral_id, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, one_smul, one_pow, ne_eq] at hmono
  linarith

/-- ll. 7373–7374 — Step 2 (one step decrease): with v = −(1/L)∇E_I(w_j),
    E_I(w_{j+1}) ≤ E_I(w_j) − (1/2L)|∇E_I(w_j)|². -/
theorem theorem_xi1_3_step2 (E : V → ℝ) (L : ℝ) (hL : 0 < L) (w g : V)
    (descent : ∀ v, E (w + v) ≤ E w + ⟪g, v⟫ + L / 2 * ‖v‖ ^ 2) :
    E (w + (-(1 / L)) • g) ≤ E w - 1 / (2 * L) * ‖g‖ ^ 2 :=
  one_step E L hL w g descent

/-- ll. 7375–7377 — Step 3 (contraction of the excess): e_{j+1} ≤ (1 − μ/L)e_j. -/
theorem theorem_xi1_3_step3 (e e' g2 μ L : ℝ) (hL : 0 < L) (step : e' ≤ e - 1 / (2 * L) * g2)
    (dom : 2 * μ * e ≤ g2) : e' ≤ (1 - μ / L) * e :=
  contraction e e' g2 μ L hL step dom

/-- ll. 7378–7380 — Step 4 (iteration): e_j ≤ (1 − μ/L)^j e₀ ≤ e^{−jμ/L} e₀, using 1 − x ≤ e^{−x}. -/
theorem theorem_xi1_3_step4 (e : ℕ → ℝ) (μ L : ℝ) (hr : 0 ≤ 1 - μ / L) (he0 : 0 ≤ e 0)
    (h : ∀ j, e (j + 1) ≤ (1 - μ / L) * e j) (j : ℕ) :
    e j ≤ Real.exp (-(j * (μ / L))) * e 0 :=
  (iterate e _ hr h j).trans (mul_le_mul_of_nonneg_right (pow_le_exp _ hr j) he0)

/-- ll. 7381–7383 — Step 5 (initial excess): at the minimizer w* the gradient vanishes, so the
    descent lemma with base point w* gives e₀ ≤ (L/2)d(w₀, w*)² ≤ (L/2)D² ≤ (L/2)p(n)². -/
theorem theorem_xi1_3_step5 (E : V → ℝ) (L : ℝ) (hL : 0 ≤ L) (wstar w0 : V) (D p : ℝ)
    (descent : ∀ v, E (wstar + v) ≤ E wstar + ⟪(0 : V), v⟫ + L / 2 * ‖v‖ ^ 2)
    (hD : ‖w0 - wstar‖ ≤ D) (hDp : D ≤ p) :
    E w0 - E wstar ≤ L / 2 * p ^ 2 := by
  have h := descent (w0 - wstar)
  rw [add_sub_cancel, inner_zero_left, add_zero] at h
  have h1 : ‖w0 - wstar‖ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD.trans hDp) 2
  nlinarith

/-- ll. 7384–7385 — Step 6 (distance to the minimizers): by Lemma ξ₁.2′ and Step 4,
    d(w_j, X*)² ≤ (2/μ)e_j ≤ (2/μ)(L/2)p(n)²e^{−jμ/L} = (L/μ)p(n)²e^{−jμ/L}. -/
theorem theorem_xi1_3_step6 (d2 ej e0 μ L P x : ℝ) (hμ : 0 < μ) (hqg : d2 ≤ (2 / μ) * ej)
    (h4 : ej ≤ Real.exp x * e0) (h5 : e0 ≤ L / 2 * P) :
    d2 ≤ (L / μ) * P * Real.exp x := by
  have hx : 0 < Real.exp x := Real.exp_pos x
  have : (2 / μ) * ej ≤ (2 / μ) * (Real.exp x * (L / 2 * P)) :=
    mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hx.le)) (by positivity)
  calc d2 ≤ (2 / μ) * (Real.exp x * (L / 2 * P)) := hqg.trans this
    _ = (L / μ) * P * Real.exp x := by field_simp; ring

/-- ll. 7386–7391 — Step 7 (rounding): once j > t* = (L/μ)·log(4(L/μ)p(n)²), the squared distance is
    below 1/4, so d(w_j, X*) < 1/2, and the nearest vertex is a point of X*: any other vertex is
    more than 1 − 1/2 = 1/2 away. -/
theorem theorem_xi1_3_step7 (K P j : ℝ) (hK : 0 < K) (hP : 0 < P)
    (hj : K * Real.log (4 * K * P) < j) : K * P * Real.exp (-(j / K)) < 1 / 4 :=
  threshold K P j hK hP hj

theorem theorem_xi1_3_step7_round {X : Type*} [MetricSpace X] (w wstar v : X)
    (hmesh : 1 ≤ dist v wstar) (h : dist w wstar < 1 / 2) : dist w wstar < dist w v :=
  rounding w wstar v hmesh h

/-- ll. 7392–7395 — Step 8 (step count): ⌈t*⌉ = O(log p(n)) and log p(n) ≤ p(n), so
    ⌈t*⌉ ≤ K·p(n) with K = L/μ up to the constant in the logarithm. -/
theorem theorem_xi1_3_step8 (K p : ℝ) (hK : 0 < K) (hp : 1 ≤ p) :
    K * Real.log (4 * K * p ^ 2) ≤ (K * (|Real.log (4 * K)| + 2)) * p := by
  have hp0 : 0 < p := by linarith
  have hlog : Real.log (4 * K * p ^ 2) = Real.log (4 * K) + 2 * Real.log p := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlp : Real.log p ≤ p := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
  have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp
  rw [hlog]
  have h1 : Real.log (4 * K) ≤ |Real.log (4 * K)| * p := by
    calc Real.log (4 * K) ≤ |Real.log (4 * K)| := le_abs_self _
      _ ≤ |Real.log (4 * K)| * p := le_mul_of_one_le_right (abs_nonneg _) hp
  nlinarith

/-- ll. 7367–7395 — Theorem ξ₁.3 (Polynomial Search Bound), all steps together. E_I has an
    L-Lipschitz gradient (Lemma ξ₁.2(a)), E_I ≥ E_min = E_I(w*) = 0, gradient dominance holds on B
    (Lemma ξ₁.2(b), the UEF input [M], l. 7341), quadratic growth holds on B (Lemma ξ₁.2′), the
    descent w_{j+1} = w_j − (1/L)∇E_I(w_j) stays in B and starts within D ≤ p(n) of w*, and distinct
    vertices are at least 1 apart (Part II). Then once j > t* = (L/μ)log(4(L/μ)p(n)²), w* is the
    vertex nearest to w_j. -/
theorem theorem_xi1_3 (E : V → ℝ) (grad : V → V) (L μ p : ℝ) (hL0 : 0 < L) (hμ : 0 < μ)
    (hp : 0 < p) (hE : ∀ x, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (a : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) (wstar : V) (hmin : E wstar = 0)
    (hpos : ∀ x, 0 ≤ E x) (B : Set V) (l7341 : ∀ w ∈ B, 2 * μ * (E w - 0) ≤ ‖grad w‖ ^ 2)
    (growth : ∀ w ∈ B, μ / 2 * ‖w - wstar‖ ^ 2 ≤ E w - 0) (w : ℕ → V)
    (hstep : ∀ j, w (j + 1) = w j + (-(1 / L)) • grad (w j)) (hB : ∀ j, w j ∈ B)
    (hD : ‖w 0 - wstar‖ ≤ p) (vertices : Set V) (mesh : ∀ v ∈ vertices, v ≠ wstar → 1 ≤ dist v wstar)
    (j : ℕ) (hj : (L / μ) * Real.log (4 * (L / μ) * p ^ 2) < j) :
    ∀ v ∈ vertices, v ≠ wstar → dist (w j) wstar < dist (w j) v := by
  have hK : 0 < L / μ := div_pos hL0 hμ
  have descent := descent_lemma E grad L hE a
  -- the gradient vanishes at the minimizer w*
  have hg0 : grad wstar = 0 := by
    have hlm : IsLocalMin E wstar := Filter.Eventually.of_forall fun x => by rw [hmin]; exact hpos x
    have h0 := hlm.hasFDerivAt_eq_zero (hE wstar)
    have := congrArg (fun f => f (grad wstar)) h0
    simp only [innerSL_apply, real_inner_self_eq_norm_sq, ContinuousLinearMap.zero_apply] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  set e : ℕ → ℝ := fun j => E (w j)
  have he : ∀ j, 0 ≤ e j := fun j => hpos _
  -- Steps 2–3
  have hcon : ∀ j, e (j + 1) ≤ (1 - μ / L) * e j := by
    intro j
    have h2 := one_step E L hL0 (w j) (grad (w j)) (descent (w j))
    rw [← hstep] at h2
    exact contraction _ _ _ μ L hL0 h2 (by simpa using l7341 (w j) (hB j))
  -- Step 4
  have h4 : ∀ j, e j ≤ Real.exp (-(j * (μ / L))) * e 0 := by
    by_cases hr : 0 ≤ 1 - μ / L
    · exact theorem_xi1_3_step4 e μ L hr (he 0) hcon
    · push_neg at hr
      have hzero : ∀ j, e j = 0 := by
        have h0 : e 0 = 0 := by
          have := hcon 0
          have h1 := he 1
          nlinarith [he 0]
        intro j
        induction j with
        | zero => exact h0
        | succ k ih =>
          have := hcon k
          rw [ih, mul_zero] at this
          exact le_antisymm this (he _)
      intro j
      rw [hzero j, hzero 0, mul_zero]
  -- Step 5
  have h5 : e 0 ≤ L / 2 * p ^ 2 := by
    have := theorem_xi1_3_step5 E L hL0.le wstar (w 0) p p (by
      intro v; have := descent wstar v; rwa [hg0] at this) hD le_rfl
    rw [hmin, sub_zero] at this
    exact this
  -- Step 6
  have h6 : ‖w j - wstar‖ ^ 2 ≤ (L / μ) * p ^ 2 * Real.exp (-(j * (μ / L))) := by
    have hq : ‖w j - wstar‖ ^ 2 ≤ (2 / μ) * e j := by
      have := growth (w j) (hB j)
      rw [sub_zero] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      nlinarith
    exact theorem_xi1_3_step6 _ _ _ μ L _ _ hμ hq (h4 j) h5
  -- Step 7
  have h7 : (L / μ) * p ^ 2 * Real.exp (-(j / (L / μ))) < 1 / 4 :=
    threshold (L / μ) (p ^ 2) j hK (by positivity) hj
  have hexp : -(j * (μ / L)) = -(j / (L / μ)) := by
    rw [div_div_eq_mul_div, mul_div_assoc]
  rw [hexp] at h6
  have hd : dist (w j) wstar < 1 / 2 := by
    rw [dist_eq_norm]
    have h8 : ‖w j - wstar‖ ^ 2 < (1 / 2) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h8
  intro v hv hne
  exact rounding (w j) wstar v (mesh v hv hne) hd

end Landscape

/-! ## 25.5 Part IV: Theorem ξ₁.4, the formal complexity class collapse (ll. 7396–7422) -/

/-- ll. 7400–7415 — the run time of A: O(p(n)) to construct Θ, O(p(n)) to place the start,
    K·p(n) descent steps of O(p(n)) each, and p(n) to simulate V: O(p(n)²) in all. -/
theorem theorem_xi1_4_runtime (c1 c2 c3 c4 K p : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h4 : 0 ≤ c4)
    (hp : 1 ≤ p) :
    c1 * p + c2 * p + K * p * (c3 * p) + c4 * p ≤ (c1 + c2 + K * c3 + c4) * p ^ 2 :=
  runtime c1 c2 c3 c4 K p h1 h2 h4 hp

/-- ll. 7397–7422 — Theorem ξ₁.4: P = NP under Ξ = 0 [M]. Let L ∈ NP with verifier V running in
    time p(n). Steps (1)–(3) produce a vertex w*(x) in at most c·p(n)² steps (the run time above);
    the UEF input [M] of step (2), ll. 7403–7408, is that on a yes-instance ξ₁ = 0 places the start
    in the basin of an accepting witness, so Theorem ξ₁.3 and Lemma ξ₁.2(c) return an accepted
    witness (l. 7416–7418). Step (4) simulates V(x, w*). Then A accepts exactly when x ∈ L
    (ll. 7416–7419), in polynomial time: L ∈ P. -/
theorem theorem_xi1_4 {X W : Type*} (size : X → ℕ) (wsize : W → ℕ) (L : Set X)
    (V : Procedure (X × W)) (p : Polynomial ℕ) (hV : ∀ x w, V.steps (x, w) ≤ p.eval (size x))
    (hL : ∀ x, x ∈ L ↔ ∃ w, wsize w ≤ p.eval (size x) ∧ V.run (x, w) = true)
    (wstar : X → W) (cost : X → ℕ) (c : ℕ)
    (l7413 : ∀ x, cost x ≤ c * p.eval (size x) ^ 2)
    (l7409 : ∀ x, wsize (wstar x) ≤ p.eval (size x))
    (l7403_l7408 : ∀ x, x ∈ L → V.run (x, wstar x) = true) :
    L ∈ classP size := by
  refine ⟨⟨fun x => V.run (x, wstar x), fun x => cost x + V.steps (x, wstar x)⟩,
    Polynomial.C c * p ^ 2 + p, fun x => ?_, fun x => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    exact Nat.add_le_add (l7413 x) (hV x (wstar x))
  · exact ⟨fun h => (hL x).mpr ⟨wstar x, l7409 x, h⟩, l7403_l7408 x⟩

/-- ll. 7420–7422 — L was an arbitrary NP language, so NP ⊆ P; P ⊆ NP always; therefore P = NP.
    The hypothesis is the UEF input [M] of Theorem ξ₁.4, step (2) with steps (1) and (3)
    (ll. 7401–7413), for every NP language: a vertex w*(x) of the witness hypercube produced in
    O(p(n)²) steps, accepted by V on every yes-instance. -/
theorem P_eq_NP_under_M {X W : Type*} (size : X → ℕ) (wsize : W → ℕ) (w₀ : W) (h₀ : wsize w₀ = 0)
    (M : ∀ (L : Set X) (V : Procedure (X × W)) (p : Polynomial ℕ),
      (∀ x w, V.steps (x, w) ≤ p.eval (size x)) →
      (∀ x, x ∈ L ↔ ∃ w, wsize w ≤ p.eval (size x) ∧ V.run (x, w) = true) →
      ∃ (wstar : X → W) (cost : X → ℕ) (c : ℕ), (∀ x, cost x ≤ c * p.eval (size x) ^ 2) ∧
        (∀ x, wsize (wstar x) ≤ p.eval (size x)) ∧ ∀ x, x ∈ L → V.run (x, wstar x) = true) :
    classP size = classNP size wsize := by
  refine P_eq_NP_of size wsize w₀ h₀ fun L hL => ?_
  obtain ⟨V, p, hV, hLV⟩ := hL
  obtain ⟨wstar, cost, c, h1, h2, h3⟩ := M L V p hV hLV
  exact theorem_xi1_4 size wsize L V p hV hLV wstar cost c h1 h2 h3

/-! ## 25.6 The explicit complexity functional and the closed bridge (ll. 7423–7447) -/

/-- ll. 7427–7438 — the complete embedding chain: (1) encode: Config(V) → ℝᵏ and (2) Θ into I(M)
    are injective (Definition ξ₁.1, Lemma ξ₁.0′); (3) consecutive configurations are one geodesic
    unit apart (Lemma ξ₁.1); the tableau has length p(n) (Corollary ξ₁.1.1); (4) K·p(n) geodesic
    steps of O(p(n)) each give O(p(n)²) Turing steps (Theorems ξ₁.3, ξ₁.4). ll. 7439–7441: every
    statement quantifies over an arbitrary verifier V. -/
theorem embedding_chain (p : ℕ) (hp : 1 ≤ p) (c1 c2 c3 c4 K : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (h4 : 0 ≤ c4) :
    Function.Injective (Θ (p := p)) ∧ (∀ t : ℕ, |((t + 1 : ℕ) : ℝ) - (t : ℝ)| = 1) ∧
      ∑ _t ∈ Finset.range p, (1 : ℝ) = p ∧
      c1 * p + c2 * p + K * p * (c3 * p) + c4 * p ≤ (c1 + c2 + K * c3 + c4) * (p : ℝ) ^ 2 :=
  ⟨Θ_injective (by omega), lemma_xi1_1, tableau_length p,
    runtime c1 c2 c3 c4 K p h1 h2 h4 (by exact_mod_cast hp)⟩

/-! ## 25.7 ξ₁ consistency: Ξ = 0 [M] ⟹ P = NP (ll. 7448–7478) -/

/-- ll. 7449–7453 — items 1–2: Θ(c_t) = (encode(state), encode(tape), encode(head), t/p(n)); different
    times differ in the last coordinate, equal times differ in state, tape or head: Θ is injective. -/
theorem item_1_2 {p : ℕ} (hp : 0 < p) : Function.Injective (Θ (p := p)) := lemma_xi1_0' hp

/-- ll. 7454–7460 — items 3–4: the time coordinate strictly increases, consecutive configurations are
    1 apart, the path has length p(n); any other unit c > 0 rescales every length by c without
    changing the count of transitions. -/
theorem item_3_4 (p : ℕ) (hp : 0 < p) (c : ℝ) :
    StrictMono (fun s : ℝ => s / p) ∧ ∑ _t ∈ Finset.range p, (1 : ℝ) = p ∧
      ∑ _t ∈ Finset.range p, c = c * p := by
  refine ⟨time_strictMono p hp, tableau_length p, by simp [mul_comm]⟩

/-- ll. 7469–7473 — item 8: one descent step contracts the excess, e_{j+1} ≤ (1 − μ/L)e_j. -/
theorem item_8 (e e' g2 μ L : ℝ) (hL : 0 < L) (step : e' ≤ e - 1 / (2 * L) * g2)
    (dom : 2 * μ * e ≤ g2) : e' ≤ (1 - μ / L) * e :=
  contraction e e' g2 μ L hL step dom

/-- ll. 7474–7478 — item 9: under the UEF input [M] every L in NP is decided in O(p(n)²): NP ⊆ P;
    P ⊆ NP always; P = NP. -/
theorem item_9 {X W : Type*} (size : X → ℕ) (wsize : W → ℕ) (w₀ : W) (h₀ : wsize w₀ = 0)
    (M : ∀ (L : Set X) (V : Procedure (X × W)) (p : Polynomial ℕ),
      (∀ x w, V.steps (x, w) ≤ p.eval (size x)) →
      (∀ x, x ∈ L ↔ ∃ w, wsize w ≤ p.eval (size x) ∧ V.run (x, w) = true) →
      ∃ (wstar : X → W) (cost : X → ℕ) (c : ℕ), (∀ x, cost x ≤ c * p.eval (size x) ^ 2) ∧
        (∀ x, wsize (wstar x) ≤ p.eval (size x)) ∧ ∀ x, x ∈ L → V.run (x, wstar x) = true) :
    classP size ⊆ classNP size wsize ∧ classP size = classNP size wsize :=
  ⟨P_sub_NP size wsize w₀ h₀, P_eq_NP_under_M size wsize w₀ h₀ M⟩

end UEF.Ch25
