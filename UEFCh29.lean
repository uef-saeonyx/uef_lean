/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 29, line by line, in Lean 4 with Mathlib
  ξ₅ — Non-Divergence

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 29, ll. 8012–8085: the Statement; Part I, the two
  ranks and the channel (Steps 1–3); Part II, fractures and the Tate–Shafarevich group (Steps 4–5);
  Part III, finiteness (Steps 6–7); Part IV, the exact sequence and the rank equality (Steps 8–10);
  29.1, the summary.

  Every line is here with its line number. A line the text derives is proved: the channel with its
  identifications, the energy count e₀(|Sha| − 1) ≤ ℰ_frac, the finiteness |Sha| ≤ 1 + ℰ_frac/e₀,
  the vanishing divergence term, |T/pT| = |T[p]| for the torsion, the vanishing of Sha[p] for every
  p not dividing |Sha|, the collapse of the exact sequence, and r_alg = r_an. The lines the text
  cites — Mordell–Weil [95] (l. 8015), modularity [35, 96] (l. 8017), the Selmer sequence (l. 8047)
  — and the lines it marks [M] — the identifications rankval(V) = r_alg, ordacc(A) = r_an
  (l. 8022), finite total energy (l. 8022–8023), and the fracture bridge (ll. 8028–8034) — enter by
  their line numbers, as stated.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFChannels

namespace UEF.Ch29

open UEF.Channels

/-! ## Part I: the two ranks and the channel (ll. 8014–8023) -/

/-- ll. 8020–8022 — Step 3: ξ₅ = rankval(V) − ordacc(A) − ∫_M ‖div S‖² dV = 0, with the bridge
    identifications rankval(V) = r_alg and ordacc(A) = r_an (l. 8022): r_alg − r_an − ∫‖div S‖² = 0. -/
theorem step3 (rankval ordacc J r_alg r_an : ℝ) (h : xi5 rankval ordacc J = 0)
    (l8022a : rankval = r_alg) (l8022b : ordacc = r_an) : r_alg - r_an - J = 0 := by
  rw [← l8022a, ← l8022b]
  exact h

/-! ## Part II: fractures and the Tate–Shafarevich group (ll. 8024–8036) -/

/-- ll. 8031–8034 — Step 5: each nontrivial σ ∈ Sha carries fracture energy e(σ) ≥ e₀ > 0; distinct
    elements give disjoint fractures whose energies add, and all of them together are at most
    ℰ_frac. So for every finite set T of elements, e₀(|T| − 1) ≤ ℰ_frac. -/
theorem step5 {Sha : Type*} [AddCommGroup Sha] [DecidableEq Sha] (e : Sha → ℝ) (e₀ ℰ : ℝ)
    (he₀ : 0 ≤ e₀) (l8032 : ∀ σ, σ ≠ 0 → e₀ ≤ e σ) (T : Finset Sha)
    (l8033 : ∑ σ ∈ T.erase 0, e σ ≤ ℰ) : e₀ * ((T.card : ℝ) - 1) ≤ ℰ := by
  have h1 : e₀ * ((T.erase 0).card : ℝ) ≤ ∑ σ ∈ T.erase 0, e σ := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun σ hσ => l8032 σ (Finset.ne_of_mem_erase hσ)
  have h2 : (T.card : ℝ) - 1 ≤ ((T.erase 0).card : ℝ) := by
    have := Finset.pred_card_le_card_erase (s := T) (a := 0)
    have h3 : (T.card : ℝ) - 1 ≤ ((T.card - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos T.card with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    exact h3.trans (by exact_mod_cast this)
  calc e₀ * ((T.card : ℝ) - 1) ≤ e₀ * ((T.erase 0).card : ℝ) := mul_le_mul_of_nonneg_left h2 he₀
    _ ≤ _ := h1
    _ ≤ ℰ := l8033

/-! ## Part III: finiteness of Sha (ll. 8037–8044) -/

/-- ll. 8038–8041 — Step 6: if Sha were infinite, the bound of Step 5 would force ℰ_frac → ∞; the
    UEF demands finite total energy, so Sha is finite and |Sha| ≤ 1 + ℰ_frac/e₀. -/
theorem step6 {Sha : Type*} (e₀ ℰ : ℝ) (he₀ : 0 < e₀)
    (bound : ∀ T : Finset Sha, e₀ * ((T.card : ℝ) - 1) ≤ ℰ) :
    Finite Sha ∧ (Nat.card Sha : ℝ) ≤ 1 + ℰ / e₀ := by
  have hb : ∀ T : Finset Sha, (T.card : ℝ) ≤ 1 + ℰ / e₀ := by
    intro T
    have h := bound T
    have h' : (T.card : ℝ) - 1 ≤ ℰ / e₀ := by
      rw [le_div_iff₀ he₀]
      linarith
    linarith
  have hfin : Finite Sha := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨T, -, hT⟩ := (Set.infinite_univ (α := Sha)).exists_subset_card_eq (⌈1 + ℰ / e₀⌉₊ + 1)
    have := hb T
    rw [hT] at this
    push_cast at this
    have := Nat.le_ceil (1 + ℰ / e₀)
    linarith
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite Sha
  have h := hb Finset.univ
  rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at h

/-- ll. 8042–8044 — Step 7: on the ground state A4 holds exactly, div(S) = 0, so ∫_M ‖div S‖² dV = 0. -/
theorem step7 {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure M) (divS : M → E) (A4 : ∀ x, divS x = 0) :
    ∫ x, ‖divS x‖ ^ 2 ∂μ = 0 :=
  A4_integral μ divS A4

/-! ## Part IV: collapse of the exact sequence and the rank equality (ll. 8045–8058) -/

/-- ll. 8048–8049 — Step 8: for a finite abelian group T, |T/pT| = |T[p]|: the map x ↦ p•x has
    kernel T[p] and image pT. With E(ℚ) ≅ ℤ^{r_alg} ⊕ E(ℚ)_tors this gives
    dim E(ℚ)/pE(ℚ) = r_alg + dim E(ℚ)[p]. -/
theorem step8_torsion (T : Type*) [AddCommGroup T] [Finite T] (n : ℕ) :
    Nat.card (T ⧸ (n • AddMonoidHom.id T).range) = Nat.card (n • AddMonoidHom.id T).ker := by
  set φ := n • AddMonoidHom.id T
  have h1 := AddSubgroup.card_mul_index φ.ker
  have h2 := AddSubgroup.card_mul_index φ.range
  have h3 : φ.ker.index = Nat.card φ.range := by
    rw [AddSubgroup.index]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  rw [AddSubgroup.index] at h2
  rw [h3] at h1
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have : Nat.card φ.range * Nat.card (T ⧸ φ.range) = Nat.card φ.range * Nat.card φ.ker := by
    rw [h2, ← h1, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-- ll. 8048–8049 — the free part: (ℤ^r)/p(ℤ^r) has p^r elements, so over 𝔽_p its dimension is r. -/
theorem step8_free (r p : ℕ) (hp : p.Prime) :
    Nat.card ((Fin r → ZMod p)) = p ^ r := by
  have : Fact p.Prime := ⟨hp⟩
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- ll. 8050–8051 — Step 9: a finite group has trivial p-torsion for every prime p not dividing its
    order: Sha[p] = 0. -/
theorem step9_torsion (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hd : ¬p ∣ Nat.card G) (x : G) (hx : p • x = 0) : x = 0 := by
  have h1 : addOrderOf x ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hx
  rcases (Nat.dvd_prime hp).mp h1 with h | h
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h
  · exact absurd (h ▸ addOrderOf_dvd_natCard x) hd

/-- l. 8051 — all but finitely many p: the primes dividing |Sha| are finitely many. -/
theorem step9_finitely_many (n : ℕ) : {p : ℕ | p.Prime ∧ p ∣ n ∧ n ≠ 0}.Finite :=
  (n.primeFactors.finite_toSet).subset fun _p ⟨hp, hd, hn⟩ => Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩

/-- ll. 8046–8052 — Step 9: in the exact sequence 0 → E(ℚ)/pE(ℚ) →f Sel⁽ᵖ⁾ →g Sha[p] → 0 (l. 8047),
    with Sha[p] = 0 the sequence collapses: f is an isomorphism E(ℚ)/pE(ℚ) ≅ Sel⁽ᵖ⁾(E/ℚ). -/
theorem step9_collapse {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f)
    (exact : ∀ b, g b = 0 ↔ ∃ a, f a = b) (hC : ∀ c : C, c = 0) : Function.Bijective f :=
  ⟨hf, fun b => (exact b).mp (hC _)⟩

/-- l. 8053 — then r_alg = dim Sel⁽ᵖ⁾(E/ℚ) − dim E(ℚ)[p]. -/
theorem step9_rank (r_alg dimQuot dimSel dimTors : ℕ) (l8048 : dimQuot = r_alg + dimTors)
    (iso : dimQuot = dimSel) : r_alg = dimSel - dimTors := by
  omega

/-- ll. 8055–8058 — Step 10: with the fracture term zero (Step 7), ξ₅ = 0 reads rankval(V) = ordacc(A),
    which under the identifications of Step 3 is r_alg = r_an. -/
theorem step10 {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure M) (divS : M → E) (A4 : ∀ x, divS x = 0)
    (rankval ordacc r_alg r_an : ℝ) (h : xi5 rankval ordacc (∫ x, ‖divS x‖ ^ 2 ∂μ) = 0)
    (l8022a : rankval = r_alg) (l8022b : ordacc = r_an) : r_alg = r_an := by
  rw [← l8022a, ← l8022b]
  exact (xi5_ground μ divS A4 rankval ordacc).mp h

end UEF.Ch29
