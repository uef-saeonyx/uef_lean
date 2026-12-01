/-
  THE UNIFIED EXISTENCE FRAMEWORK — §5.3 K7 Global Closure, in Lean 4 with Mathlib

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, §5.3 K7 Global Closure (pp. 126–127, l. 2720–2749),
  with the lines it rests on: §8.2 (each gᵢ : [0, ∞) → [0, ∞)), §8.5 (the seven channel defects
  are the complete set of defect coordinates), Chapter 28 Definition 1 and Lemma 1.1 (the
  weight is the lattice index, and weights multiply), E44, and §8.7 (l. 3513–3515).

  The global closure is locked [M]. Nothing in this file is a flow and nothing is coupled:
  the certificate belongs to the whole defect vector Ξ, and it closes exactly at Ξ = 0.
  l. 2733–2740 state the lock and Theorem 6 and send their proof to Chapter 8; the integrated
  transport form "reaches the same result" (l. 2741) on its own, and that is what is checked here.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib

open Matrix

namespace UEF.Global

/-! ## The defect vector and the global defect (l. 2721–2732) -/

/-- l. 2721–2722 — the defect vector Ξ = (ξ₁, …, ξ₇). Each defect lies in [0, ∞) (§8.2). -/
abbrev Defects := Fin 7 → NNReal

/-- l. 2723–2724 — for each channel a nonnegative monotone defect measure Fᵢ = gᵢ(ξᵢ),
    gᵢ(0) = 0, gᵢ strictly increasing, gᵢ : [0, ∞) → [0, ∞) (§8.2). -/
structure DefectMeasure where
  g : Fin 7 → NNReal → NNReal
  zero : ∀ i, g i 0 = 0
  strict : ∀ i, StrictMono (g i)

/-- l. 2725–2726 — the global defect F* = max(F₁, …, F₇). -/
noncomputable def DefectMeasure.Fstar (m : DefectMeasure) (Ξ : Defects) : NNReal :=
  Finset.univ.sup' Finset.univ_nonempty fun i => m.g i (Ξ i)

/-- l. 2727–2732 — Lemma 5 (Zero-Max Equivalence): F* = 0 if and only if every ξᵢ = 0.
    If F* = 0, then Fᵢ ≤ 0 for every i. Since Fᵢ ≥ 0, each Fᵢ = 0. Strict monotonicity and
    gᵢ(0) = 0 give ξᵢ = 0. Conversely, ξᵢ = 0 for every i gives Fᵢ = 0 for every i, hence F* = 0. -/
theorem lemma5 (m : DefectMeasure) (Ξ : Defects) : m.Fstar Ξ = 0 ↔ Ξ = 0 := by
  constructor
  · intro h
    funext i
    have hle : m.g i (Ξ i) ≤ m.Fstar Ξ :=
      Finset.le_sup' (fun i => m.g i (Ξ i)) (Finset.mem_univ i)
    rw [h] at hle
    have hF : m.g i (Ξ i) = 0 := le_antisymm hle (zero_le _)
    rw [← m.zero i] at hF
    exact (m.strict i).injective hF
  · intro h
    subst h
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (zero_le _)
    simp [m.zero i]

/-- l. 2749 — the ground state exists and is the only one: exactly one Ξ has F* = 0, Ξ = 0. -/
theorem unique_ground (m : DefectMeasure) : ∃! Ξ : Defects, m.Fstar Ξ = 0 :=
  ⟨0, (lemma5 m 0).mpr rfl, fun Ξ h => (lemma5 m Ξ).mp h⟩

/-- §8.7, l. 3513–3515 — the seven channels are equal and none is weighted.
    Ξ = (0, 1, 0, 0, 0, 0, 0) has six channels at zero and one open, and it does not certify. -/
theorem one_open_does_not_certify (m : DefectMeasure) :
    m.Fstar (Pi.single 1 1) ≠ 0 := by
  rw [ne_eq, lemma5]
  intro h
  have := congrFun h 1
  simp at this

/-! ## The integrated transport form (l. 2741–2749) -/

variable {r : ℕ}

/-- Ch. 28, Phase I setting — Λ is a free ℤ-module of finite rank r. In a basis Λ = ℤʳ, and a
    transport Δ ∈ End(Λ) is an integer r × r matrix acting on Λ. -/
def act (Δ : Matrix (Fin r) (Fin r) ℤ) : (Fin r → ℤ) →+ (Fin r → ℤ) :=
  (Matrix.mulVecLin Δ).toAddMonoidHom

/-- l. 2742, Ch. 28 Definition 1 — the weight w_Δ = [Λ : Δ(Λ)], the lattice index. -/
noncomputable def w (Δ : Matrix (Fin r) (Fin r) ℤ) : ℕ := (act Δ).range.index

/-- Ch. 28 Definition 1 — a transport has w_Δ ∈ ℕ⁺: its image is a sublattice of finite
    index (E44). -/
structure Transport (n : ℕ) where
  Δ : Matrix (Fin n) (Fin n) ℤ
  pos : w Δ ≠ 0

/-- Lemma 1.1, proof — "because Δ₁ is injective". Each (w_Δ)·eⱼ lies in Δ(Λ), so Δ·Y = w_Δ·1
    for an integer matrix Y, det Δ · det Y = w_Δʳ ≠ 0, and det Δ ≠ 0. -/
theorem det_ne_zero (T : Transport r) : T.Δ.det ≠ 0 := by
  obtain ⟨Δ, h⟩ := T
  show Δ.det ≠ 0
  have hmem : ∀ j : Fin r, ∃ y, Δ *ᵥ y = (w Δ : ℤ) • Pi.single j 1 := by
    intro j
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp
      (AddSubgroup.nsmul_index_mem (act Δ).range (Pi.single j (1 : ℤ)))
    refine ⟨y, ?_⟩
    have hy' : Δ *ᵥ y = (act Δ).range.index • Pi.single j (1 : ℤ) := hy
    rw [hy', w, Nat.cast_smul_eq_nsmul]
  choose y hy using hmem
  let Y : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => y j i
  have hY : Δ * Y = (w Δ : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    have hij := congrFun (hy j) i
    calc (Δ * Y) i j = (Δ *ᵥ y j) i := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
      _ = ((w Δ : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) i j := by
          rw [hij]
          simp [Matrix.one_apply, Pi.single_apply]
  have hdet : Δ.det * Y.det = (w Δ : ℤ) ^ r := by
    rw [← Matrix.det_mul, hY, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hw : (w Δ : ℤ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast h)
  rw [← hdet] at hw
  exact left_ne_zero_of_mul hw

/-- Lemma 1.1, proof — a transport is injective: adj Δ · Δ = det Δ · 1 and det Δ ≠ 0. -/
theorem injective (T : Transport r) : Function.Injective (act T.Δ) := by
  obtain ⟨Δ, h⟩ := T
  show Function.Injective (act Δ)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : Δ *ᵥ v = 0 := hv
  have hd : Δ.det • v = 0 := by
    have := congrArg (fun u => Δ.adjugate *ᵥ u) h0
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec] using this
  exact (smul_eq_zero.mp hd).resolve_left (det_ne_zero ⟨Δ, h⟩)

/-- Ch. 28 Lemma 1.1, E44 — w_{Δ₁∘Δ₂} = w_{Δ₁} · w_{Δ₂}. By the tower property of lattice
    indices, and because Δ₁ is injective, so that [Δ₁(Λ) : (Δ₁ ∘ Δ₂)(Λ)] = [Λ : Δ₂(Λ)]:
    [Λ : (Δ₁ ∘ Δ₂)(Λ)] = [Λ : Δ₁(Λ)] · [Δ₁(Λ) : (Δ₁ ∘ Δ₂)(Λ)]. -/
theorem lemma_1_1 (T₁ T₂ : Transport r) : w (T₁.Δ * T₂.Δ) = w T₁.Δ * w T₂.Δ := by
  have hcomp : act (T₁.Δ * T₂.Δ) = (act T₁.Δ).comp (act T₂.Δ) :=
    AddMonoidHom.ext fun v => by
      show (T₁.Δ * T₂.Δ) *ᵥ v = T₁.Δ *ᵥ (T₂.Δ *ᵥ v)
      rw [Matrix.mulVec_mulVec]
  unfold w
  rw [hcomp, ← AddMonoidHom.map_range,
    AddSubgroup.index_map_of_injective _ (injective T₁), mul_comm]

/-- The composite of two transports is a transport: w_{Δ₁∘Δ₂} = w_{Δ₁} w_{Δ₂} ∈ ℕ⁺. -/
def Transport.comp (T₁ T₂ : Transport r) : Transport r :=
  ⟨T₁.Δ * T₂.Δ, by rw [lemma_1_1 T₁ T₂]; exact mul_ne_zero T₁.pos T₂.pos⟩

/-- l. 2742 — the defect δ_Δ = log w_Δ. -/
noncomputable def δ (Δ : Matrix (Fin r) (Fin r) ℤ) : ℝ := Real.log (w Δ)

/-- l. 2742 — w_Δ ≥ 1. -/
theorem w_ge_one (T : Transport r) : 1 ≤ w T.Δ := Nat.one_le_iff_ne_zero.mpr T.pos

/-- l. 2742 — δ_Δ ≥ 0. -/
theorem δ_nonneg (T : Transport r) : 0 ≤ δ T.Δ :=
  Real.log_nonneg (by exact_mod_cast w_ge_one T)

/-- l. 2743–2744 — composition multiplies indices and adds defects:
    w_{Δ₁∘Δ₂} = w_{Δ₁} w_{Δ₂}, δ_{Δ₁∘Δ₂} = δ_{Δ₁} + δ_{Δ₂}. -/
theorem compose (T₁ T₂ : Transport r) :
    w (T₁.comp T₂).Δ = w T₁.Δ * w T₂.Δ ∧ δ (T₁.comp T₂).Δ = δ T₁.Δ + δ T₂.Δ := by
  have hw : w (T₁.comp T₂).Δ = w T₁.Δ * w T₂.Δ := lemma_1_1 T₁ T₂
  refine ⟨hw, ?_⟩
  unfold δ
  rw [hw, Nat.cast_mul, Real.log_mul (by exact_mod_cast T₁.pos) (by exact_mod_cast T₂.pos)]

/-- l. 2745–2746 — for a finite transport set ℰ, ∏_{Δ∈ℰ} w_Δ = exp(Σ_{Δ∈ℰ} δ_Δ). -/
theorem prod_eq_exp_sum {ι : Type*} (ℰ : Finset ι) (T : ι → Transport r) :
    ((∏ i ∈ ℰ, w (T i).Δ : ℕ) : ℝ) = Real.exp (∑ i ∈ ℰ, δ (T i).Δ) := by
  rw [Real.exp_sum, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold δ
  rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (T i).pos)]

/-- l. 2747–2748 — since every δ_Δ ≥ 0: ∏ w_Δ = 1 ⇔ Σ δ_Δ = 0 ⇔ ∀Δ: δ_Δ = 0. -/
theorem prod_one_iff {ι : Type*} (ℰ : Finset ι) (T : ι → Transport r) :
    ((∏ i ∈ ℰ, w (T i).Δ) = 1 ↔ ∑ i ∈ ℰ, δ (T i).Δ = 0) ∧
      (∑ i ∈ ℰ, δ (T i).Δ = 0 ↔ ∀ i ∈ ℰ, δ (T i).Δ = 0) := by
  refine ⟨?_, Finset.sum_eq_zero_iff_of_nonneg fun i _ => δ_nonneg (T i)⟩
  rw [← Real.exp_eq_one_iff, ← prod_eq_exp_sum]
  exact_mod_cast Iff.rfl

/-- §8.5 — the seven channel defects are the complete set of defect coordinates:
    ξᵢ = δ_{Δᵢ} for the seven transports ℰ = (Δ₁, …, Δ₇). -/
noncomputable def Ξ (ℰ : Fin 7 → Transport r) : Defects := fun i => ⟨δ (ℰ i).Δ, δ_nonneg (ℰ i)⟩

/-- §8.5 — all δ_Δ = 0 is the statement Ξ = 0. -/
theorem Ξ_eq_zero_iff (ℰ : Fin 7 → Transport r) : Ξ ℰ = 0 ↔ ∀ i, δ (ℰ i).Δ = 0 := by
  constructor
  · intro h i
    have := congrArg (fun x : NNReal => (x : ℝ)) (congrFun h i)
    simpa [Ξ] using this
  · intro h
    funext i
    exact Subtype.ext (by simpa [Ξ] using h i)

/-- l. 2748–2749 — ∏_{Δ∈ℰ} w_Δ = 1 ⇔ Σ δ_Δ = 0 ⇔ ∀Δ: δ_Δ = 0 ⇔ Ξ = 0. Therefore Ξ = 0 is the
    only closed certifiable ground state. -/
theorem global_closure (ℰ : Fin 7 → Transport r) : (∏ i, w (ℰ i).Δ) = 1 ↔ Ξ ℰ = 0 := by
  rw [(prod_one_iff Finset.univ ℰ).1, (prod_one_iff Finset.univ ℰ).2, Ξ_eq_zero_iff]
  simp

/-- l. 2741 — the integrated transport form reaches the same result as Lemma 5: the closed
    product and the global defect close together, for every defect measure. -/
theorem same_result (m : DefectMeasure) (ℰ : Fin 7 → Transport r) :
    (∏ i, w (ℰ i).Δ) = 1 ↔ m.Fstar (Ξ ℰ) = 0 := by
  rw [global_closure, lemma5]

end UEF.Global
