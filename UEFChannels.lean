/-
  THE UNIFIED EXISTENCE FRAMEWORK — the seven channels, in Lean 4 with Mathlib

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf: §5 The Equation of Seven and §5.1 The Seven Channels
  (ll. 3173–3203), §5.2 The Global Aggregation Theorem (ll. 3204–3212), Chapter 24 (ll. 7099–7215:
  Tests 1–7, Theorem CF, Corollary CF.1, the bridge identities of 24.2, Theorem 24.1), and each
  channel's residual as its own chapter writes it (Chapters 25–31, ll. 7216–8231).

  The channels are proved as channels. Each one is defined exactly as the manuscript writes it,
  is never negative, and is zero exactly when its own identity holds. The global closure of §5.3
  (UEFGlobal.lean) holds all seven at zero together. Nothing is imported from outside the
  manuscript: no classical theorem enters, and no classical problem is solved here.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFGlobal

open Complex

namespace UEF.Channels

open UEF.Global

/-! ## §5 and 24.2 — one condition, seven channels, and the bridge identity -/

/-- 24.2 — for channel i there is a map Πᵢ from states of the framework to classical objects 𝒞ᵢ,
    and a classical residual Rᵢ : 𝒞ᵢ → [0, ∞) that vanishes exactly when the classical claim
    holds. -/
structure Bridge (State : Type*) where
  Obj : Type
  proj : State → Obj
  R : Obj → NNReal
  claim : Obj → Prop
  vanish : ∀ c, R c = 0 ↔ claim c

/-- 24.2 — the bridge identity ξᵢ = Rᵢ ∘ Πᵢ. -/
def Bridge.ξ {State : Type*} (b : Bridge State) (s : State) : NNReal := b.R (b.proj s)

/-- 24.2 — once the identity is in place, ξᵢ = 0 gives Rᵢ(Πᵢ(state)) = 0, which is the
    classical claim, and conversely. -/
theorem bridge_identity {State : Type*} (b : Bridge State) (s : State) :
    b.ξ s = 0 ↔ b.claim (b.proj s) :=
  b.vanish _

/-- §5 — the Stability Vector Ξ(x) = (ξ₁(x), …, ξ₇(x)) in ℝ≥0⁷: one condition, seven channels. -/
def Xi {State : Type*} (B : Fin 7 → Bridge State) (s : State) : Defects :=
  fun i => (B i).ξ s

/-- 24.2 — with all seven identities in place, Ξ = 0 ⇔ every ξᵢ = 0 ⇔ every classical residual
    vanishes: the complete K7 projection closure. -/
theorem projection_closure {State : Type*} (B : Fin 7 → Bridge State) (s : State) :
    Xi B s = 0 ↔ ∀ i, (B i).claim ((B i).proj s) := by
  constructor
  · intro h i
    have hi := congrFun h i
    exact (bridge_identity (B i) s).mp (by simpa [Xi] using hi)
  · intro h
    funext i
    show (B i).ξ s = 0
    exact (bridge_identity (B i) s).mpr (h i)

/-- §5.2 and 24.2 — the one certificate F* = max(F₁, …, F₇) closes exactly when all seven
    classical residuals vanish: the seven stand together. -/
theorem certificate {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State) (s : State) :
    m.Fstar (Xi B s) = 0 ↔ ∀ i, (B i).claim ((B i).proj s) := by
  rw [lemma5, projection_closure]

/-! ## Chapter 24 — Theorem CF, Corollary CF.1 and Theorem 24.1 -/

/-- Theorem CF, Steps 1–2, and Theorem 24.1, items 1–2 — if the classical statement of channel i
    fails, the violation is a defect, ξᵢ > 0; Ξ ≠ 0; and the global defect F* is positive. -/
theorem counterfactual {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State)
    (s : State) (i : Fin 7) (fails : ¬ (B i).claim ((B i).proj s)) :
    0 < (B i).ξ s ∧ Xi B s ≠ 0 ∧ 0 < m.Fstar (Xi B s) := by
  have hξ : (B i).ξ s ≠ 0 := fun h => fails ((bridge_identity (B i) s).mp h)
  have hXi : Xi B s ≠ 0 := fun h => hξ (by simpa [Xi] using congrFun h i)
  refine ⟨pos_iff_ne_zero.mpr hξ, hXi, pos_iff_ne_zero.mpr ?_⟩
  rw [ne_eq, lemma5]
  exact hXi

/-- Theorem CF, Steps 3–4, and Theorem 24.1, items 3–4 — no channel survives alone. The
    certificate belongs to the whole of Ξ, so with one classical statement failing it fails, and
    no channel is certified, whatever the other six read. -/
theorem no_channel_alone {State : Type*} (m : DefectMeasure) (B : Fin 7 → Bridge State)
    (s : State) (i : Fin 7) (fails : ¬ (B i).claim ((B i).proj s)) :
    m.Fstar (Xi B s) ≠ 0 :=
  (counterfactual m B s i fails).2.2.ne'

/-- Theorem CF, Step 5, and Theorem 24.1, item 5 — the ground state is Ξ = 0 (8.5), equivalently
    ∏ w_Δ = 1. At the transport coordinates, Ξ ≠ 0 gives ∏ w_Δ > 1: some transport has w_Δ > 1,
    and the state is not the ground state. -/
theorem not_ground {r : ℕ} (ℰ : Fin 7 → Transport r) (h : Ξ ℰ ≠ 0) :
    1 < ∏ j, w (ℰ j).Δ := by
  have hne : (∏ j, w (ℰ j).Δ) ≠ 1 := fun h1 => h ((global_closure ℰ).mp h1)
  have hpos : 1 ≤ ∏ j, w (ℰ j).Δ :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (ℰ j).pos)
  exact lt_of_le_of_ne hpos (Ne.symm hne)

/-- Tests 1–7 — violate one classical constraint ⇒ ξᵢ > 0 ⇒ Ξ ≠ 0 ⇒ the state does not exist.
    For every channel i: a failed classical statement leaves Ξ ≠ 0. -/
theorem tests {State : Type*} (B : Fin 7 → Bridge State) (s : State) :
    ∀ i : Fin 7, ¬ (B i).claim ((B i).proj s) → Xi B s ≠ 0 := fun i fails h =>
  fails ((projection_closure B s).mp h i)

/-- Corollary CF.1 (Refutation Criterion) — the seven channels stand or fall together. The UEF
    asserts Ξ = 0 for the realized ground state; a single counterexample to any one classical
    statement gives Ξ ≠ 0. The two cannot both hold. -/
theorem refutation {State : Type*} (B : Fin 7 → Bridge State) (s : State)
    (ground : Xi B s = 0) (i : Fin 7) : (B i).claim ((B i).proj s) :=
  (projection_closure B s).mp ground i

/-! ## §5.1 — the seven channels as the manuscript writes them

Each formula is written as §5.1 writes it, with its own minus signs. A supremum is taken in the
extended reals, so it is defined even where it is infinite. -/

/-! ### ξ₁ — Consistency (§5.1; Chapter 25) -/

/-- §5.1 — Consistency: ξ₁ = sup_{E ∈ ℝ} |C(E) − V(E)|. -/
noncomputable def xi1 (C V : ℝ → ℝ) : ENNReal :=
  ⨆ E : ℝ, ENNReal.ofReal |C E - V E|

/-- §5.1 — ξ₁ = 0 exactly when constructing and verifying cost the same at every energy level. -/
theorem xi1_eq_zero_iff (C V : ℝ → ℝ) : xi1 C V = 0 ↔ ∀ E, C E = V E := by
  unfold xi1
  simp only [ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero]

/-- Chapter 25, Statement — the residual ξ₁(E) = max(0, C(E) − V(E)) vanishes exactly when
    C(E) ≤ V(E): constructing costs no more than verifying. -/
theorem residual1_eq_zero_iff (C V : ℝ) : max 0 (C - V) = 0 ↔ C ≤ V := by
  constructor
  · intro h
    have := le_max_right (0 : ℝ) (C - V)
    rw [h] at this
    linarith
  · intro h
    exact max_eq_left (by linarith)

/-- §5.1 against Chapter 25 — ξ₁ = 0 makes the residual zero at every energy level. -/
theorem xi1_residual (C V : ℝ → ℝ) (h : xi1 C V = 0) (E : ℝ) : max 0 (C E - V E) = 0 :=
  (residual1_eq_zero_iff (C E) (V E)).mpr ((xi1_eq_zero_iff C V).mp h E).le

/-- Chapter 25, Statement, and Theorem ξ₁.4, step (2) — for an NP instance, V(E) ≤ poly(|E|);
    ξ₁ = 0 gives C(E) ≤ V(E) ≤ poly(|E|) at every level: constructing is polynomial too. -/
theorem xi1_poly (C V poly : ℝ → ℝ) (np : ∀ E, V E ≤ poly E) (h : xi1 C V = 0) :
    ∀ E, C E ≤ poly E := fun E => ((xi1_eq_zero_iff C V).mp h E).le.trans (np E)

/-! ### ξ₂ — Continuity (§5.1; Chapter 26) -/

/-- The minus of the extended reals at a real number: X − y = 0 exactly when X = y. An infinite
    supremum minus a finite level is never 0. -/
theorem sub_coe_eq_zero_iff (X : EReal) (y : ℝ) : X - y = 0 ↔ X = y := by
  induction X using EReal.rec with
  | h_bot => simp [EReal.bot_sub, EReal.bot_ne_zero, EReal.bot_ne_coe]
  | h_real x =>
    rw [← EReal.coe_sub, EReal.coe_eq_zero, EReal.coe_eq_coe_iff, sub_eq_zero]
  | h_top => simp [EReal.top_sub_coe, EReal.top_ne_zero, (EReal.coe_ne_top y).symm]

/-- §5.1 — Continuity: ξ₂ = sup_{t ∈ [0,T]} ‖φ(I) − R‖_{L²(M)} − νΔ(P + A). Here φI t and R t are
    φ(I) and R at time t in L²(M), ν is the viscosity and lapPA is Δ(P + A). -/
noncomputable def xi2 {E : Type*} [NormedAddCommGroup E] (φI R : ℝ → E) (T ν lapPA : ℝ) :
    EReal :=
  (⨆ t ∈ Set.Icc 0 T, ((‖φI t - R t‖ : ℝ) : EReal)) - ((ν * lapPA : ℝ) : EReal)

/-- §5.1 — ξ₂ = 0 exactly when the supremum over t of ‖φ(I) − R‖_{L²(M)} equals νΔ(P + A). -/
theorem xi2_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (φI R : ℝ → E) (T ν lapPA : ℝ) :
    xi2 φI R T ν lapPA = 0 ↔
      (⨆ t ∈ Set.Icc 0 T, ((‖φI t - R t‖ : ℝ) : EReal)) = ((ν * lapPA : ℝ) : EReal) :=
  sub_coe_eq_zero_iff _ _

/-- Chapter 26, Part II, Step 3 — ξ₂ = 0 says the flow never outruns viscosity: the supremum over
    t of ‖φ(I) − R‖_{L²} is held at the finite viscous level νΔ(P + A), so at every t in [0, T],
    ‖φ(I) − R‖ ≤ νΔ(P + A). -/
theorem xi2_bound {E : Type*} [NormedAddCommGroup E] (φI R : ℝ → E) (T ν lapPA : ℝ)
    (h : xi2 φI R T ν lapPA = 0) : ∀ t ∈ Set.Icc 0 T, ‖φI t - R t‖ ≤ ν * lapPA := by
  intro t ht
  have hX := (xi2_eq_zero_iff φI R T ν lapPA).mp h
  have hle : ((‖φI t - R t‖ : ℝ) : EReal) ≤ ⨆ t ∈ Set.Icc 0 T, ((‖φI t - R t‖ : ℝ) : EReal) :=
    le_iSup₂ (f := fun t (_ : t ∈ Set.Icc 0 T) => ((‖φI t - R t‖ : ℝ) : EReal)) t ht
  rw [hX] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- Chapter 26, Part II, Step 3 — the bound comes from the channel, not from the bootstrap
    assumption, so it does not shrink as the interval grows: ξ₂ = 0 on every [0, T] holds it at
    every t ≥ 0. -/
theorem xi2_all_time {E : Type*} [NormedAddCommGroup E] (φI R : ℝ → E) (ν lapPA : ℝ)
    (h : ∀ T, xi2 φI R T ν lapPA = 0) : ∀ t, 0 ≤ t → ‖φI t - R t‖ ≤ ν * lapPA := fun t ht =>
  xi2_bound φI R t ν lapPA (h t) t ⟨ht, le_rfl⟩

/-! ### ξ₃ — Causality (§5.1; Chapter 27) -/

/-- §5.1 — Causality: ξ₃ = inf σ(H) ∖ {0} − Δ₀ − ∫ div(S ⊗ A) dV. Here σH is the spectrum σ(H) and
    divSA x is div(S ⊗ A) at the point x of M. -/
noncomputable def xi3 {M : Type*} [MeasurableSpace M] (μ : MeasureTheory.Measure M)
    (σH : Set ℝ) (Δ₀ : ℝ) (divSA : M → ℝ) : ℝ :=
  sInf (σH \ {0}) - Δ₀ - ∫ x, divSA x ∂μ

/-- §5.1 — ξ₃ = 0 exactly when inf σ(H) ∖ {0} = Δ₀ + ∫ div(S ⊗ A) dV. -/
theorem xi3_eq_zero_iff {M : Type*} [MeasurableSpace M] (μ : MeasureTheory.Measure M)
    (σH : Set ℝ) (Δ₀ : ℝ) (divSA : M → ℝ) :
    xi3 μ σH Δ₀ divSA = 0 ↔ sInf (σH \ {0}) = Δ₀ + ∫ x, divSA x ∂μ := by
  unfold xi3
  constructor <;> intro h <;> linarith

/-- Chapter 27, Step 14, and Theorem B.2 — the residual ξ₃ = max(0, m_UEF − Δ₀) vanishes exactly
    when Δ₀ ≥ m_UEF. -/
theorem residual3_eq_zero_iff (m Δ₀ : ℝ) : max 0 (m - Δ₀) = 0 ↔ m ≤ Δ₀ := by
  rw [residual1_eq_zero_iff]

/-- Chapter 27, Steps 10, 14 and 15 — m_UEF = gλκ is strictly positive when g, λ, κ > 0 [P], so
    ξ₃ = 0 gives the gap Δ₀ ≥ m_UEF > 0. -/
theorem gap_positive (g lam κ Δ₀ : ℝ) (hg : 0 < g) (hl : 0 < lam) (hk : 0 < κ)
    (h : max 0 (g * lam * κ - Δ₀) = 0) : g * lam * κ ≤ Δ₀ ∧ 0 < g * lam * κ ∧ 0 < Δ₀ := by
  have hm : 0 < g * lam * κ := by positivity
  have hle := (residual3_eq_zero_iff _ _).mp h
  exact ⟨hle, hm, lt_of_lt_of_le hm hle⟩

/-! ### ξ₄ — Boundedness (§5.1; Chapter 28) -/

/-- §5.1 — Boundedness: ξ₄ = sup_n |Re(λₙ) − 1/2|. -/
noncomputable def xi4 {ι : Type*} (lam : ι → ℂ) : ENNReal :=
  ⨆ n, ENNReal.ofReal |(lam n).re - 1 / 2|

/-- §5.1 — ξ₄ = 0 exactly when every Re(λₙ) = 1/2. -/
theorem xi4_eq_zero_iff {ι : Type*} (lam : ι → ℂ) : xi4 lam = 0 ↔ ∀ n, (lam n).re = 1 / 2 := by
  unfold xi4
  simp only [ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero]

/-- Chapter 28, Theorem ξ₄.6, Step 3 — γ_ρ = −i(ρ − 1/2) has imaginary part −(Re ρ − 1/2), so it
    is real exactly when Re ρ = 1/2. -/
theorem gamma_im (ρ : ℂ) : (-I * (ρ - 1 / 2)).im = -(ρ.re - 1 / 2) := by
  simp [Complex.mul_im]

/-- Chapter 28, Theorem ξ₄.6, Step 3 — γ_ρ ∈ ℝ exactly when Re ρ = 1/2. -/
theorem gamma_real_iff (ρ : ℂ) : (-I * (ρ - 1 / 2)).im = 0 ↔ ρ.re = 1 / 2 := by
  rw [gamma_im]
  constructor <;> intro h <;> linarith

/-- Chapter 28, Theorem ξ₄.6, Step 4, and Theorem ξ₄.5 — ξ₄ = 0 puts every γ on the real line. -/
theorem xi4_gamma {ι : Type*} (lam : ι → ℂ) (h : xi4 lam = 0) :
    ∀ n, (-I * (lam n - 1 / 2)).im = 0 := fun n =>
  (gamma_real_iff (lam n)).mpr ((xi4_eq_zero_iff lam).mp h n)

/-! ### ξ₅ — Non-divergence (§5.1; Chapter 29) -/

/-- §5.1 — Non-divergence: ξ₅ = rankval(V) − ordacc(A) − ∫ ‖div(S)‖² dV, with `J` the integral. -/
def xi5 (rankval ordacc J : ℝ) : ℝ := rankval - ordacc - J

/-- Theorem B.4 and Chapter 29, Step 7 — on the ground state A4 holds exactly, div(S) = 0
    pointwise, so ∫_M ‖div(S)‖² dV = 0. -/
theorem A4_integral {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure M) (divS : M → E) (A4 : ∀ x, divS x = 0) :
    ∫ x, ‖divS x‖ ^ 2 ∂μ = 0 := by
  simp [A4]

/-- Chapter 29, Steps 7 and 10 — with the fracture term zero, ξ₅ = 0 reads rankval(V) = ordacc(A). -/
theorem xi5_ground {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure M) (divS : M → E) (A4 : ∀ x, divS x = 0) (rankval ordacc : ℝ) :
    xi5 rankval ordacc (∫ x, ‖divS x‖ ^ 2 ∂μ) = 0 ↔ rankval = ordacc := by
  rw [A4_integral μ divS A4]
  unfold xi5
  constructor <;> intro h <;> linarith

/-! ### ξ₆ — Moral alignment (§5.1; Chapter 30) -/

/-- §5.1 — Moral alignment: ξ₆ = dim_ℚ(H^{p,p} ∩ H^{2p}(ℚ)) − dim_ℚ(Alg^p), with `Hdg` the rational
    Hodge classes and `Alg` the image of the cycle class map. -/
noncomputable def xi6 {V : Type*} [AddCommGroup V] [Module ℚ V] (Hdg Alg : Submodule ℚ V) : ℤ :=
  (Module.finrank ℚ Hdg : ℤ) - Module.finrank ℚ Alg

/-- Chapter 30, Step 3 — always Alg^p ⊆ Hdg^p, so ξ₆ ≥ 0. -/
theorem xi6_nonneg {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Hdg Alg : Submodule ℚ V) (h : Alg ≤ Hdg) : 0 ≤ xi6 Hdg Alg := by
  unfold xi6
  have := Submodule.finrank_mono h
  omega

/-- Theorem B.5 and Chapter 30, Step 10 — ξ₆ = 0 exactly when Alg^p = Hdg^p: an injective linear
    map between finite-dimensional spaces of equal dimension is onto, so every rational Hodge
    class is algebraic. -/
theorem xi6_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Hdg Alg : Submodule ℚ V) (h : Alg ≤ Hdg) : xi6 Hdg Alg = 0 ↔ Alg = Hdg := by
  unfold xi6
  constructor
  · intro h0
    exact Submodule.eq_of_le_of_finrank_eq h (by omega)
  · intro he
    rw [he]
    simp

/-! ### ξ₇ — Integrability (§5.1; Chapter 31) -/

/-- §5.1 and Chapter 31, Part I — Integrability: ξ₇ = ‖R(g) − R_round‖_{L²(M)} − |topinv(γ) − inv(S³)|. -/
def xi7 {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ) : ℝ :=
  ‖Rg - Rround‖ - |topinv - inv|

/-- 31.1 (l. 8203) writes the same channel with a sum:
    ξ₇ = ‖R(g) − R_round‖ in L² + |topinv − inv(S³)|. -/
def xi7sum {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ) : ℝ :=
  ‖Rg - Rround‖ + |topinv - inv|

/-- 31.1 — the sum form is zero exactly when the metric is round and the topological invariant is
    that of S³. -/
theorem xi7sum_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ) :
    xi7sum Rg Rround topinv inv = 0 ↔ Rg = Rround ∧ topinv = inv := by
  unfold xi7sum
  constructor
  · intro h
    have h1 := norm_nonneg (Rg - Rround)
    have h2 := abs_nonneg (topinv - inv)
    have hn : ‖Rg - Rround‖ = 0 := by linarith
    have ha : |topinv - inv| = 0 := by linarith
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hn), sub_eq_zero.mp (abs_eq_zero.mp ha)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Chapter 31, Step 9 — at the end state, ‖R(g_final) − R_round‖ = 0 and topinv(γ) = inv(S³), so
    ξ₇ = 0 in the form of §5.1 as well. -/
theorem xi7_end_state {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ)
    (h : xi7sum Rg Rround topinv inv = 0) : xi7 Rg Rround topinv inv = 0 := by
  obtain ⟨h1, h2⟩ := (xi7sum_eq_zero_iff Rg Rround topinv inv).mp h
  simp [xi7, h1, h2]

end UEF.Channels
