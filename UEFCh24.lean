/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 24, line by line, in Lean 4 with Mathlib

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Part VI — The Seven Channels, ll. 7088–7215:
  24. Binary Existence: Counterfactual Tests and Bridge Theorems; 24.1 Counterfactual Stability
  Tests for Ξ = 0; Theorem CF; Remark CF; Corollary CF.1; 24.2 Explicit Bridge Theorems,
  Theorems B.1–B.7; 24.3 The seven channels, step by step, and Theorem 24.1.

  The global Ξ = 0 holds, and each channel is the bridge from that zero back to its classical
  face. Every line is here with its line number. A line the text derives is proved. A line that
  states something without deriving it on the page (l. 7169, ll. 7170–7171, ll. 7196–7197) is
  written as the text states it and enters by its line number.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFGlobal
import UEFChannels
import UEFBridges
import UEFRiemann

open Complex

namespace UEF.Ch24

open UEF.Global UEF.Channels

/-! ## Part VI — The Seven Channels; 24. Binary Existence (ll. 7088–7100) -/

/-- ll. 7090–7097 — the seven defect channels of the Equation of Seven (Chapter 5). -/
def channelName : Fin 7 → String :=
  !["Consistency", "Continuity", "Causality", "Boundedness", "Non-divergence",
    "Moral Alignment", "Integrability"]

/-- ll. 7090–7097 — each channel's classical face. -/
def classicalFace : Fin 7 → String :=
  !["computation: constructing against verifying",
    "fluid flow: smoothness of incompressible flow",
    "gauge fields: the spectral gap",
    "the zeros of ζ(s)",
    "elliptic curves: rank against order of vanishing",
    "algebraic cycles: rational classes of type (p, p)",
    "three-manifolds: closed and simply connected"]

/-- ll. 7091–7097, 7100 — Chapters 25–31 give the full proof for each channel in turn. -/
def chapterOf : Fin 7 → ℕ := ![25, 26, 27, 28, 29, 30, 31]

/-- l. 7100 — the chapters run in turn: channel ξ₍ᵢ₊₁₎ in Chapter 25 + i. -/
theorem chapters_in_turn : ∀ i : Fin 7, chapterOf i = 25 + i := by decide

/-! ## 24.1 Counterfactual Stability Tests for Ξ = 0 (ll. 7101–7113) -/

/-- ll. 7104–7112 — where each test says the open channel propagates; ξ₁, …, ξ₇ are 0, …, 6. -/
def propagates : Fin 7 → Finset (Fin 7) := UEF.Bridges.pushes

/-- l. 7104 — Test 1 (ξ₄) propagates to ξ₃, ξ₂, ξ₇. -/
theorem test1_propagates : propagates 3 = {2, 1, 6} := by decide
/-- ll. 7106–7107 — Test 2 (ξ₃) propagates to ξ₂, ξ₅, ξ₆. -/
theorem test2_propagates : propagates 2 = {1, 4, 5} := by decide
/-- l. 7108 — Test 3 (ξ₂) destabilizes ξ₁, ξ₇, ξ₄. -/
theorem test3_propagates : propagates 1 = {0, 6, 3} := by decide
/-- l. 7109 — Test 4 (ξ₁) propagates to ξ₃, ξ₅, ξ₆. -/
theorem test4_propagates : propagates 0 = {2, 4, 5} := by decide
/-- l. 7110 — Test 5 (ξ₅) perturbs ξ₄, ξ₆, ξ₃. -/
theorem test5_propagates : propagates 4 = {3, 5, 2} := by decide
/-- l. 7111 — Test 6 (ξ₆) breaks ξ₇, ξ₅, ξ₂. -/
theorem test6_propagates : propagates 5 = {6, 4, 1} := by decide
/-- l. 7112 — Test 7 (ξ₇) propagates into ξ₁, ξ₃, ξ₆. -/
theorem test7_propagates : propagates 6 = {0, 2, 5} := by decide

/-- ll. 7102–7112 — whichever channel is violated, all seven are open within three steps. -/
theorem violate_one_violates_all : ∀ i : Fin 7,
    UEF.Bridges.spread (UEF.Bridges.spread (UEF.Bridges.spread {i})) = Finset.univ :=
  UEF.Bridges.one_opens_all

/-- l. 7104 — Test 1 (ξ₄): Re(ρ) ≠ 1/2 ⇒ γρ falls outside the real spectrum of H ⇒ ξ₄ > 0. -/
theorem test1 {ι : Type*} (lam : ι → ℂ) (n : ι) (h : (lam n).re ≠ 1 / 2) :
    (-I * (lam n - 1 / 2)).im ≠ 0 ∧ xi4 lam ≠ 0 :=
  ⟨fun h0 => h ((gamma_real_iff (lam n)).mp h0),
    fun h0 => h ((xi4_eq_zero_iff lam).mp h0 n)⟩

/-- ll. 7106–7107 — Test 2 (ξ₃): no mass gap ⇒ m_UEF = 0. The gap bounds m_UEF = gλκ ≥ 0 from
    above, so with no gap, m_UEF = 0. -/
theorem test2_no_gap (m Δ₀ : ℝ) (hm : 0 ≤ m) (gap : m ≤ Δ₀) (none : Δ₀ = 0) : m = 0 := by
  linarith

/-- ll. 7106–7107 — Test 2 (ξ₃): m_UEF = gλκ = 0 with g > 0 decouples S from ψ: λ = 0 or κ = 0. -/
theorem test2_decoupling (g lam κ : ℝ) (hg : 0 < g) (h : g * lam * κ = 0) : lam = 0 ∨ κ = 0 := by
  rcases mul_eq_zero.mp h with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hg.ne'
    · exact Or.inl h2
  · exact Or.inr h1

/-- ll. 7106–7107 — Test 2 (ξ₃): with the couplings [P] λ, κ > 0 and no mass gap, Δ₀ = 0, the
    residual ξ₃ = max(0, m_UEF − Δ₀) is m_UEF > 0. -/
theorem test2 (g lam κ : ℝ) (hg : 0 < g) (hl : 0 < lam) (hk : 0 < κ) :
    0 < max 0 (g * lam * κ - 0) := by
  have : 0 < g * lam * κ := by positivity
  rw [sub_zero]
  exact lt_max_of_lt_right this

/-- l. 7108 — Test 3 (ξ₂): finite-time blow-up makes the supremum of ‖φ(I) − R‖ infinite, and an
    infinite supremum less the finite level νΔ(P + A) is not 0: ξ₂ > 0. -/
theorem test3 {E : Type*} [NormedAddCommGroup E] (φI R : ℝ → E) (T ν lapPA : ℝ)
    (blowup : (⨆ t ∈ Set.Icc 0 T, ((‖φI t - R t‖ : ℝ) : EReal)) = ⊤) :
    xi2 φI R T ν lapPA ≠ 0 := by
  rw [ne_eq, xi2_eq_zero_iff, blowup]
  exact (EReal.coe_ne_top _).symm

/-- l. 7109 — Test 4 (ξ₁): P ≠ NP, constructing costing more than verifying at some level,
    C(E) > V(E), gives ξ₁ > 0. -/
theorem test4 (C V : ℝ → ℝ) (E : ℝ) (h : V E < C E) : xi1 C V ≠ 0 := fun h0 =>
  (ne_of_gt h) ((xi1_eq_zero_iff C V).mp h0 E)

/-- l. 7110 — Test 5 (ξ₅): rank ≠ ord with the divergence term zero (A4) gives ξ₅ ≠ 0. With the
    minus signs of §5.1, ξ₅ = rank − ord here. -/
theorem test5 {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure M) (divS : M → E) (A4 : ∀ x, divS x = 0) (rank ord : ℝ)
    (h : rank ≠ ord) : xi5 rank ord (∫ x, ‖divS x‖ ^ 2 ∂μ) ≠ 0 := fun h0 =>
  h ((xi5_ground μ divS A4 rank ord).mp h0)

/-- l. 7111 — Test 6 (ξ₆): a non-algebraic Hodge class gives ξ₆ > 0. -/
theorem test6 {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Hdg Alg : Submodule ℚ V) (h : Alg ≤ Hdg) (α : V) (hα : α ∈ Hdg) (hna : α ∉ Alg) :
    0 < xi6 Hdg Alg := by
  have hne : xi6 Hdg Alg ≠ 0 := fun h0 => hna ((xi6_eq_zero_iff Hdg Alg h).mp h0 ▸ hα)
  exact lt_of_le_of_ne (xi6_nonneg Hdg Alg h) (Ne.symm hne)

/-- l. 7112 — Test 7 (ξ₇): M³ simply connected and not ≅ S³, topinv(γ) ≠ inv(S³), gives ξ₇ > 0
    in the form ‖R(g) − R_round‖ + |topinv(γ) − inv(S³)| of 31.1. -/
theorem test7 {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ)
    (h : topinv ≠ inv) : 0 < xi7sum Rg Rround topinv inv := by
  unfold xi7sum
  have h1 := norm_nonneg (Rg - Rround)
  have h2 : 0 < |topinv - inv| := abs_pos.mpr (sub_ne_zero.mpr h)
  linarith

/-- ll. 7102–7112 — each test: violate one classical constraint ⇒ ξᵢ > 0 ⇒ by K7 locking [M],
    Ξ ≠ 0 ⇒ the state does not exist. -/
theorem tests {State : Type*} (B : Fin 7 → Bridge State) (s : State) :
    ∀ i : Fin 7, ¬ (B i).claim ((B i).proj s) → 0 < (B i).ξ s ∧ Xi B s ≠ 0 := fun i fails =>
  ⟨pos_iff_ne_zero.mpr fun h => fails ((bridge_identity (B i) s).mp h),
    UEF.Channels.tests B s i fails⟩

/-- l. 7113 — Channel i is solved when its certificate holds; the certificate is the one F* of
    the whole Ξ. -/
def Solve {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State) (s : State)
    (_i : Fin 7) : Prop :=
  m.Fstar (Xi B s) = 0

/-- l. 7113 — By the Global Closure Theorem (8.4): Solve(i) iff Solve(all) [M], for all i.
    Existence in the UEF is binary: both are Ξ = 0. -/
theorem solve_iff_all {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State) (s : State)
    (i : Fin 7) : (Solve m B s i ↔ ∀ j, Solve m B s j) ∧ (Solve m B s i ↔ Xi B s = 0) :=
  ⟨⟨fun h _ => h, fun h => h i⟩, lemma5 m (Xi B s)⟩

/-! ## Theorem CF (Counterfactual Propagation) (ll. 7114–7130) -/

/-- ll. 7114–7120 — Theorem CF, Steps 1–2: the violation is a defect, ξᵢ > 0; Ξ ≠ 0; F* > 0. -/
theorem CF_steps_1_2 {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State) (s : State)
    (i : Fin 7) (fails : ¬ (B i).claim ((B i).proj s)) :
    0 < (B i).ξ s ∧ Xi B s ≠ 0 ∧ 0 < m.Fstar (Xi B s) :=
  counterfactual m B s i fails

/-- ll. 7121–7124 — Theorem CF, Step 3: the defect spreads. Along the collapse sequence an open
    channel stays open and opens the channels it propagates to (ll. 7104–7112); one channel open at
    step n gives all seven open at step n + 3. -/
theorem CF_step_3 (ξ : ℕ → Fin 7 → ℝ) (stays : ∀ n i, 0 < ξ n i → 0 < ξ (n + 1) i)
    (push : ∀ n i j, j ∈ propagates i → 0 < ξ n i → 0 < ξ (n + 1) j) (n : ℕ) (i : Fin 7)
    (hi : 0 < ξ n i) : ∀ j, 0 < ξ (n + 3) j :=
  UEF.Bridges.tests_spread ξ stays push n i hi

/-- ll. 7125–7127 — Theorem CF, Step 4: no channel survives alone; no channel is certifiable. -/
theorem CF_step_4 {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State) (s : State)
    (i : Fin 7) (fails : ¬ (B i).claim ((B i).proj s)) : ∀ j, ¬ Solve m B s j := fun _ =>
  no_channel_alone m B s i fails

/-- ll. 7128–7129 — Theorem CF, Step 5: Ξ ≠ 0 at the transport coordinates gives ∏ w_Δ > 1. -/
theorem CF_step_5_product {r : ℕ} (ℰ : Fin 7 → Transport r) (h : Ξ ℰ ≠ 0) :
    1 < ∏ j, w (ℰ j).Δ :=
  not_ground ℰ h

/-- ll. 7128–7130 — Theorem CF, Step 5: some transport has w_Δ > 1 and the defect Σ δ_Δ is
    positive. -/
theorem CF_step_5_defect {r : ℕ} (ℰ : Fin 7 → Transport r) (h : Ξ ℰ ≠ 0) :
    ∃ j, 1 < w (ℰ j).Δ := by
  by_contra hall
  push_neg at hall
  have h1 : ∀ j, w (ℰ j).Δ = 1 := fun j => le_antisymm (hall j) (w_ge_one (ℰ j))
  exact h ((global_closure ℰ).mp (by simp [h1]))

/-- ll. 7128–7130 — Theorem CF, Step 5: by 8.6, V_K = ΞᵀΞ > 0. -/
theorem CF_step_5_VK (Ξv : Defects) (h : Ξv ≠ 0) : 0 < ∑ i, (Ξv i : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hi' : (Ξv i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hi
  have hpos : 0 < (Ξv i : ℝ) ^ 2 := by positivity
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => (Ξv j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))

/-! ## Remark CF and Corollary CF.1 (ll. 7131–7149) -/

/-- ll. 7131–7139 — Remark CF: the state in Theorem CF is the observer's realized observable
    quotient Ω_λ = Ω / ~λ. Ξ ≠ 0 makes the realized state inadmissible within that observer's
    quotient; "global" means global to that Ω_λ. -/
theorem remark_CF {Ω : Type*} (obs : Setoid Ω) (m : DefectMeasure)
    (B : Fin 7 → Bridge (Quotient obs)) (s : Quotient obs) (i : Fin 7)
    (fails : ¬ (B i).claim ((B i).proj s)) : Xi B s ≠ 0 ∧ ∀ j, ¬ Solve m B s j :=
  ⟨(counterfactual m B s i fails).2.1, CF_step_4 m B s i fails⟩

/-- ll. 7141–7149 — Corollary CF.1 (Refutation Criterion): the seven channels stand or fall
    together. The UEF asserts Ξ = 0 for the realized ground state; a single established
    counterexample to any one classical statement gives Ξ ≠ 0. The two cannot both hold. -/
theorem corollary_CF1 {State : Type*} (B : Fin 7 → Bridge State) (s : State) (i : Fin 7)
    (counterexample : ¬ (B i).claim ((B i).proj s)) : ¬ Xi B s = 0 := fun ground =>
  counterexample (refutation B s ground i)

/-! ## 24.2 Explicit Bridge Theorems (ll. 7150–7198) -/

/-- ll. 7151–7156 — the bridge identity ξᵢ = Rᵢ^class ∘ Πᵢ; with all seven in place,
    Ξ = 0 ⇔ every ξᵢ = 0 ⇔ every classical residual vanishes. -/
theorem complete_projection_closure {State : Type*} (B : Fin 7 → Bridge State) (s : State) :
    Xi B s = 0 ↔ ∀ i, (B i).claim ((B i).proj s) :=
  projection_closure B s

/-- ll. 7157–7161 — Theorem B.1 (i): the transport determinant realizes ζ(s), for Re(s) > 1. -/
theorem B1_i (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (∑' k : ℕ, UEF.Riemann.Z (k + 1) s / ((k + 1 : ℕ) : ℂ)) = riemannZeta s :=
  UEF.Riemann.transport_determinant s hs

/-- ll. 7158–7160 — Theorem B.1 (ii): γρ is real exactly when Re(ρ) = 1/2. -/
theorem B1_ii (ρ : ℂ) : (UEF.Riemann.γ ρ).im = 0 ↔ ρ.re = 1 / 2 :=
  UEF.Riemann.gamma_real_iff ρ

/-- ll. 7160–7161 — Theorem B.1 (iii): Ξ = 0 gives ξ₄ = 0, so Re(ρ) = 1/2 for all non-trivial
    zeros. -/
theorem B1_iii (h : UEF.Riemann.ξ₄ = 0) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  UEF.Riemann.xi4_zero_iff.mp h

/-- ll. 7164–7165 — Theorem B.2: Δ_YM = inf(Spec(H_YM) ∖ {E₀}) − E₀. -/
noncomputable def ΔYM (SpecH : Set ℝ) (E₀ : ℝ) : ℝ := sInf (SpecH \ {E₀}) - E₀

/-- ll. 7162–7167 — Theorem B.2: with g, λ, κ > 0, m_UEF = gλκ > 0, and ξ₃ = max(0, m_UEF − Δ_YM)
    = 0 gives Δ_YM ≥ m_UEF > 0. -/
theorem B2 (SpecH : Set ℝ) (E₀ g lam κ : ℝ) (hg : 0 < g) (hl : 0 < lam) (hk : 0 < κ)
    (h : max 0 (g * lam * κ - ΔYM SpecH E₀) = 0) :
    g * lam * κ ≤ ΔYM SpecH E₀ ∧ 0 < g * lam * κ :=
  ⟨(gap_positive g lam κ _ hg hl hk h).1, (gap_positive g lam κ _ hg hl hk h).2.1⟩

/-- ll. 7168–7173 — Theorem B.3. l. 7169, by standard continuation theory: a smooth solution whose
    H^k norm stays bounded up to time T extends past T. ll. 7170–7171, the bridge: ξ₂ = 0 gives
    the bound at every time. So the solution exists for all t ≥ 0. Here `A` is the set of times T
    up to which the solution exists, and `bounded T` is the H^k bound up to T. -/
theorem B3 (A : Set ℝ) (down : ∀ T ∈ A, ∀ t ≤ T, t ∈ A) (h0 : (0 : ℝ) ∈ A)
    (bounded : ℝ → Prop)
    (l7169 : ∀ T, (∀ t < T, t ∈ A) → bounded T → ∃ T' > T, T' ∈ A)
    (l7170 : ∀ T, bounded T) : ∀ T, T ∈ A := by
  intro T
  by_contra hT
  have hlt : ∀ a ∈ A, a < T := fun a ha => lt_of_not_le fun hle => hT (down a ha T hle)
  have hbdd : BddAbove A := ⟨T, fun a ha => (hlt a ha).le⟩
  have hne : A.Nonempty := ⟨0, h0⟩
  set S := sSup A with hS
  have below : ∀ t < S, t ∈ A := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup hne ht
    exact down a ha t hta.le
  obtain ⟨T', hT', hA⟩ := l7169 S below (l7170 S)
  exact absurd (le_csSup hbdd hA) (not_le.mpr hT')

/-- ll. 7171–7172 — Theorem B.3: by the Sobolev inequality u is in Serrin's class: with q = 6 and
    p = ∞, 2/p + 3/q = 0 + 3/6 = 1/2 ≤ 1. -/
theorem B3_serrin : (0 : ℚ) + 3 / 6 = 1 / 2 ∧ (1 : ℚ) / 2 ≤ 1 := by norm_num

/-- ll. 7174–7178 — Theorem B.4: by A4, ∫_M ‖div(S)‖² dV = 0 and ξ₅ reduces to
    rankval(V) − ordacc(A); with rankval(V) = r_alg and ordacc(A) = r_an, ξ₅ = 0 says r_alg = r_an. -/
theorem B4 {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure M) (divS : M → E) (A4 : ∀ x, divS x = 0)
    (rankval ordacc r_alg r_an : ℝ) (h1 : rankval = r_alg) (h2 : ordacc = r_an)
    (h : xi5 rankval ordacc (∫ x, ‖divS x‖ ^ 2 ∂μ) = 0) : r_alg = r_an := by
  rw [← h1, ← h2]
  exact (xi5_ground μ divS A4 rankval ordacc).mp h

/-- ll. 7181–7184 — Theorem B.5: an injective linear map between finite-dimensional spaces of equal
    dimension is an isomorphism, hence surjective. -/
theorem B5_linear {U W : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (cl : U →ₗ[ℚ] W)
    (hinj : Function.Injective cl) (hdim : Module.finrank ℚ U = Module.finrank ℚ W) :
    Function.Surjective cl :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

/-- ll. 7179–7185 — Theorem B.5: Alg^p ⊆ Hdg^p(X), and ξ₆ = 0 is dim_ℚ Alg^p = dim_ℚ Hdg^p(X), so
    Alg^p = Hdg^p(X): every rational Hodge class is algebraic. -/
theorem B5 {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Hdg Alg : Submodule ℚ V) (h : Alg ≤ Hdg) (h0 : xi6 Hdg Alg = 0) : Alg = Hdg :=
  (xi6_eq_zero_iff Hdg Alg h).mp h0

/-- ll. 7186–7192 — Theorem B.6: ξ₁ = 0 gives C(E) ≤ V(E) ≤ poly at every level. The full
    argument is Chapter 25. -/
theorem B6 (C V poly : ℝ → ℝ) (np : ∀ E, V E ≤ poly E) (h : xi1 C V = 0) : ∀ E, C E ≤ poly E :=
  xi1_poly C V poly np h

/-- ll. 7195–7196 — Theorem B.7: in three dimensions the Ricci tensor determines the curvature.
    In an orthonormal frame Ric_ii = Σ_{j≠i} K_ij. If the metric is Einstein, Ric = (R/3)g, each
    coordinate plane has the same sectional curvature R/6: constant, here positive for R > 0. -/
theorem B7_einstein (K12 K13 K23 R : ℝ) (r1 : K12 + K13 = R / 3) (r2 : K12 + K23 = R / 3)
    (r3 : K13 + K23 = R / 3) : K12 = R / 6 ∧ K13 = R / 6 ∧ K23 = R / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- ll. 7193–7198 — Theorem B.7: ξ₇ = 0 is reached at the end state of Chapter 31. l. 7196, the
    universal cover of a closed manifold with constant positive sectional curvature is the round S³
    (Killing–Hopf); l. 7197, M³ is simply connected, so it is its own universal cover, and
    M³ ≅ S³. Here `cover`, `roundS3` and `homeo` stand for those objects. -/
theorem B7 {Mfd : Type*} (M3 S3 : Mfd) (cover : Mfd → Mfd) (homeo : Mfd → Mfd → Prop)
    (l7196 : homeo (cover M3) S3) (l7197 : cover M3 = M3) : homeo M3 S3 := by
  rw [← l7197]
  exact l7196

/-! ## 24.3 The seven channels, step by step (ll. 7199–7215) -/

/-- ll. 7203–7206 — ξᵢ = Rᵢ ∘ Πᵢ, so ξᵢ = 0 is the classical claim, and
    Ξ = 0 ⟺ every ξᵢ = 0 ⟺ every classical residual vanishes. -/
theorem bridge_step {State : Type*} (B : Fin 7 → Bridge State) (s : State) :
    (∀ i, (B i).ξ s = 0 ↔ (B i).claim ((B i).proj s)) ∧
      (Xi B s = 0 ↔ ∀ i, (B i).claim ((B i).proj s)) :=
  ⟨fun i => bridge_identity (B i) s, projection_closure B s⟩

/-- ll. 7207–7213 — Theorem 24.1 (counterfactual propagation), items 1–4: a failure of any one
    classical statement gives ξᵢ > 0, then Ξ ≠ 0 with the global defect positive (Lemma 5), and no
    channel certifiable. -/
theorem theorem_24_1 {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State) (s : State)
    (i : Fin 7) (fails : ¬ (B i).claim ((B i).proj s)) :
    0 < (B i).ξ s ∧ Xi B s ≠ 0 ∧ 0 < m.Fstar (Xi B s) ∧ ∀ j, ¬ Solve m B s j :=
  ⟨(counterfactual m B s i fails).1, (counterfactual m B s i fails).2.1,
    (counterfactual m B s i fails).2.2, CF_step_4 m B s i fails⟩

/-- ll. 7214–7215 — Theorem 24.1, item 5: Ξ ≠ 0 gives a product of indices above 1; some transport
    has index above 1, and the state is not the ground state. -/
theorem theorem_24_1_item5 {r : ℕ} (ℰ : Fin 7 → Transport r) (h : Ξ ℰ ≠ 0) :
    1 < ∏ j, w (ℰ j).Δ ∧ ∃ j, 1 < w (ℰ j).Δ :=
  ⟨not_ground ℰ h, CF_step_5_defect ℰ h⟩

end UEF.Ch24
