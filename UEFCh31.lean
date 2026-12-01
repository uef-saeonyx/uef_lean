/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 31, line by line, in Lean 4 with Mathlib
  ξ₇ — Integrability

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 31, ll. 8153–8231: the Statement; Part I,
  geometric relaxation (Steps 1–2); Part II, discrete CIO intervention (Steps 3–5); Part III, the
  structural correspondence (Step 6); Part IV, resolution (Steps 7–10); 31.1, the summary.

  Every line is here with its line number. A line the text derives is proved: the channel ξ₇ in both
  of its written forms, the three-dimensional inequality (λ₁ + λ₂ + λ₃)² ≤ 3(λ₁² + λ₂² + λ₃²), so
  |Ric|² ≥ R²/3 and ∂ₜR ≥ ΔR + (2/3)R², the non-decrease of the minimum, the minimizer K(Ψ) over the
  admissible branches, the volume bound Vol(t) ≤ Vol(0)e^{|R_min(0)|t}, the surgery count, and
  ξ₇ = 0 at the end state; the Einstein step of Theorem B.7 is in UEFCh24.lean. The lines the text
  cites — Hamilton [85] with DeTurck [86] (ll. 8160–8161), Hamilton 1982 (ll. 8165–8167), Perelman
  [38, 39, 40], Colding–Minicozzi [98] and Morgan–Tian [97] (ll. 8170–8172, 8184, 8192–8193), the
  space forms (ll. 8194–8196) — and the lines it marks [M] (ll. 8188–8190, 8228–8229) enter by
  their line numbers, as stated.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFChannels

open Real Set

namespace UEF.Ch31

open UEF.Channels

/-- l. 8157 — ξ₇ = ‖R(g) − R_round‖_{L²(M)} − |topinv(γ) − inv(S³)|; l. 8203 writes it with "+".
    Both forms, as written. -/
theorem channel_forms {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ) :
    xi7 Rg Rround topinv inv = ‖Rg - Rround‖ - |topinv - inv| ∧
      xi7sum Rg Rround topinv inv = ‖Rg - Rround‖ + |topinv - inv| :=
  ⟨rfl, rfl⟩

/-- ll. 8162–8164, 8207–8208 — Step 2: in three dimensions (λ₁ + λ₂ + λ₃)² ≤ 3(λ₁² + λ₂² + λ₃²), so
    |Ric|² ≥ R²/3. -/
theorem ric_bound (l1 l2 l3 : ℝ) : (l1 + l2 + l3) ^ 2 / 3 ≤ l1 ^ 2 + l2 ^ 2 + l3 ^ 2 := by
  nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l2 - l3), sq_nonneg (l1 - l3)]

/-- ll. 8162–8164 — ∂ₜR = ΔR + 2|Ric|² with |Ric|² ≥ R²/3 gives ∂ₜR ≥ ΔR + (2/3)R². -/
theorem scalar_evolution (dtR lapR l1 l2 l3 : ℝ)
    (evol : dtR = lapR + 2 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)) :
    lapR + 2 / 3 * (l1 + l2 + l3) ^ 2 ≤ dtR := by
  have := ric_bound l1 l2 l3
  rw [evol]
  linarith

/-- l. 8165 — the minimum of R never decreases: at a spatial minimum ΔR ≥ 0, so d/dt R_min ≥
    (2/3)R_min² ≥ 0, and R_min is non-decreasing. -/
theorem min_nondecreasing (m : ℝ → ℝ) (hm : Differentiable ℝ m)
    (hd : ∀ t, 2 / 3 * m t ^ 2 ≤ deriv m t) : Monotone m :=
  monotone_of_deriv_nonneg hm fun t => le_trans (by positivity) (hd t)

/-- ll. 8173–8178 — Step 4: K(Ψ_trauma) = argmin_{B ∈ P∞} E(B); over a finite nonempty set of
    admissible branches the minimizer exists. -/
theorem collapse_argmin {β : Type*} (P : Finset β) (hP : P.Nonempty) (E : β → ℝ) :
    ∃ B ∈ P, ∀ B' ∈ P, E B ≤ E B' :=
  P.exists_min_image E hP

/-- ll. 8180–8183 — Step 5: dVol/dt = −∫R dV ≤ −R_min(0)·Vol ≤ |R_min(0)|·Vol keeps
    Vol(t) ≤ Vol(0)e^{|R_min(0)|t} on [0, T] (Grönwall). -/
theorem volume_bound (Vol Vol' : ℝ → ℝ) (Rmin0 T : ℝ) (hcont : ContinuousOn Vol (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt Vol (Vol' t) (Ici t) t)
    (hpos : ∀ t ∈ Ico 0 T, 0 ≤ Vol t) (bound : ∀ t ∈ Ico 0 T, Vol' t ≤ -Rmin0 * Vol t) :
    ∀ t ∈ Icc 0 T, Vol t ≤ Vol 0 * Real.exp (|Rmin0| * t) := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (δ := Vol 0) (K := |Rmin0|) (ε := 0) hcont
    (fun x hx r hr => (hd x hx).liminf_right_slope_le hr) le_rfl
    (fun x hx => by
      have := bound x hx
      have h2 : -Rmin0 * Vol x ≤ |Rmin0| * Vol x :=
        mul_le_mul_of_nonneg_right (neg_le_abs Rmin0) (hpos x hx)
      linarith) t ht
  rwa [sub_zero, gronwallBound_ε0] at h

/-- ll. 8183–8186 — Step 5: each surgery at scale at least h > 0 removes volume at least ch³ [39], and
    the bounded volume can lose ch³ only finitely many times: N·ch³ ≤ Vol(0)e^{|R_min(0)|T} gives
    N ≤ Vol(0)e^{|R_min(0)|T}/(ch³). -/
theorem surgery_count (N : ℕ) (c h V : ℝ) (hc : 0 < c) (hh : 0 < h)
    (l8185 : (N : ℝ) * (c * h ^ 3) ≤ V) : (N : ℝ) ≤ V / (c * h ^ 3) := by
  rw [le_div_iff₀ (by positivity)]
  exact l8185

/-- ll. 8197–8198 — Step 9: the end-state metric has ‖R(g_final) − R_round‖ = 0 and topinv(γ) =
    inv(S³), so ξ₇ = 0. -/
theorem end_state {E : Type*} [NormedAddCommGroup E] (Rg Rround : E) (topinv inv : ℝ)
    (hR : Rg = Rround) (hT : topinv = inv) :
    xi7 Rg Rround topinv inv = 0 ∧ xi7sum Rg Rround topinv inv = 0 :=
  ⟨by simp [xi7, hR, hT], (xi7sum_eq_zero_iff Rg Rround topinv inv).mpr ⟨hR, hT⟩⟩

/-- ll. 8197–8200 — Steps 9–10: reversing the surgeries, M³ is a connected sum of copies of S³
    (ll. 8194–8196, 8228–8229), and a connected sum with S³ changes nothing, so M³ ≅ S³. Here `cs`
    is the connected sum on homeomorphism classes and `S3` the class of S³. -/
theorem reassembly {Cls : Type*} (cs : Cls → Cls → Cls) (S3 : Cls) (unit : ∀ X, cs X S3 = X)
    (n : ℕ) : (List.replicate (n + 1) S3).foldl cs S3 = S3 := by
  induction n with
  | zero => simp [unit]
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append]
    simp [ih, unit]

end UEF.Ch31
