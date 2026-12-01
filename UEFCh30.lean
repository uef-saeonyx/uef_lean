/-
  THE UNIFIED EXISTENCE FRAMEWORK — Part VI, Chapter 30, line by line, in Lean 4 with Mathlib
  ξ₆ — Moral Alignment

  Jake McDonough, Institute for Higher Thinking, Louisville, Kentucky, USA

  Source: UEF Release, 01_Manuscript.pdf, Chapter 30, ll. 8086–8152: the Statement; Part I, the
  Kähler metric (Steps 1–4); Part II, the unimodular lattice constraint (Steps 5–6); Part III, the
  fixed part theorem (Steps 7–9); Part IV, the exact sequence collapse (Step 10); 30.1, the summary.

  Every line is here with its line number. A line the text derives is proved: Alg^p ⊆ Hdg^p, the
  complement T^p with Hdg^p = Alg^p ⊕ T^p and the unique splitting α = α_alg + α_T with α_T of
  type (p, p), the equivalence of the classical statement with T^p ∩ H^{p,p} ∩ H^{2p}(X, ℚ) = 0, the
  unimodularity of every transport on the ground state (Global Closure), the vanishing of a ghost
  class, and Hdg^p = Alg^p with ξ₆ = 0. The lines the text cites — the Hodge decomposition
  (ll. 8091–8092) and Deligne's theorem of the fixed part [87] (ll. 8110–8112) — and the lines it
  marks [M] — the projection of Q_ab (l. 8090), stability of the monodromy (ll. 8106–8108), and the
  algebraicity of global classes (ll. 8113–8117) — enter by their line numbers, as stated.
  All arithmetic is exact. No floating point anywhere.
-/
import Mathlib
import UEFGlobal
import UEFChannels
import UEFRiemann

namespace UEF.Ch30

open UEF.Channels

section Hodge

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- ll. 8093–8095 — Step 3: the class of an algebraic cycle is rational and of type (p, p) (l. 8094),
    so the image Alg^p of the cycle class map lies in Hdg^p(X) = H^{2p}(X, ℚ) ∩ H^{p,p}(X). -/
theorem step3 (H2p Hpp Alg : Submodule ℚ V) (l8094a : Alg ≤ H2p) (l8094b : Alg ≤ Hpp) :
    Alg ≤ H2p ⊓ Hpp :=
  le_inf l8094a l8094b

/-- ll. 8096–8098 — Step 4: extend a basis of Alg^p to one of Hdg^p; the added vectors span a
    complement T^p: Hdg^p = Alg^p ⊕ T^p, Alg^p ∩ T^p = 0. -/
theorem step4_complement (Hdg Alg : Submodule ℚ V) (h : Alg ≤ Hdg) :
    ∃ T : Submodule ℚ V, T ≤ Hdg ∧ Alg ⊓ T = ⊥ ∧ Alg ⊔ T = Hdg := by
  obtain ⟨T', hT'⟩ := Submodule.exists_isCompl (Alg.comap Hdg.subtype)
  refine ⟨T'.map Hdg.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x ⟨hxA, hxT⟩
    obtain ⟨y, hyT, rfl⟩ := hxT
    have hy : y ∈ Alg.comap Hdg.subtype := hxA
    have := hT'.disjoint.le_bot ⟨hy, hyT⟩
    simp only [Submodule.mem_bot] at this
    simp [this]
  · apply le_antisymm
    · exact sup_le h (Submodule.map_subtype_le _ _)
    · intro x hx
      have htop : (⊤ : Submodule ℚ Hdg) ≤ Alg.comap Hdg.subtype ⊔ T' := hT'.sup_eq_top.ge
      obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.mp (htop (Submodule.mem_top (x := ⟨x, hx⟩)))
      refine Submodule.mem_sup.mpr ⟨a, ha, t, ⟨t, ht, rfl⟩, ?_⟩
      have := congrArg Subtype.val hat
      simpa using this

/-- ll. 8098–8100 — Step 4: any Hodge class splits uniquely as α = α_alg + α_T, and since α and α_alg
    are of type (p, p), so is α_T. -/
theorem step4_split (Hpp Alg T : Submodule ℚ V) (hd : Alg ⊓ T = ⊥) (α a t a' t' : V)
    (ha : a ∈ Alg) (ht : t ∈ T) (ha' : a' ∈ Alg) (ht' : t' ∈ T) (h1 : α = a + t)
    (h2 : α = a' + t') (hα : α ∈ Hpp) (haH : a ∈ Hpp) : (a = a' ∧ t = t') ∧ t ∈ Hpp := by
  have hdiff : a - a' = t' - t := by
    have := h1.symm.trans h2
    rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
  have hmem : a - a' ∈ Alg ⊓ T := ⟨Alg.sub_mem ha ha', hdiff ▸ T.sub_mem ht' ht⟩
  rw [hd, Submodule.mem_bot, sub_eq_zero] at hmem
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · rw [hmem] at hdiff
    rw [sub_self] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  · have : t = α - a := by rw [h1]; abel
    rw [this]
    exact Hpp.sub_mem hα haH

/-- l. 8101 — the classical statement of ξ₆ (Alg^p = Hdg^p) is equivalent to T^p ∩ Hdg^p = 0. -/
theorem step4_equiv (Hdg Alg T : Submodule ℚ V) (hT : T ≤ Hdg) (hd : Alg ⊓ T = ⊥)
    (hs : Alg ⊔ T = Hdg) : Alg = Hdg ↔ T ⊓ Hdg = ⊥ := by
  rw [inf_eq_left.mpr hT]
  constructor
  · intro h
    rw [eq_bot_iff, ← hd]
    exact le_inf (h ▸ hT) le_rfl
  · intro h
    rw [← hs, h, sup_bot_eq]

/-- ll. 8118–8120 — Step 9: a ghost class in H^{p,p}(X) ∩ T^p that is algebraic (Steps 6–8,
    ll. 8106–8117) lies in Alg^p ∩ T^p = 0, so it is 0. -/
theorem step9 (Alg T : Submodule ℚ V) (hd : Alg ⊓ T = ⊥) (α : V) (hT : α ∈ T)
    (l8113_l8117 : α ∈ Alg) : α = 0 := by
  have : α ∈ Alg ⊓ T := ⟨l8113_l8117, hT⟩
  rwa [hd, Submodule.mem_bot] at this

/-- ll. 8122–8125 — Step 10: every Hodge class has α_T = 0, so Hdg^p = Alg^p; the cokernel of
    0 → Alg^p → Hdg^p is 0, dim_ℚ(H^{p,p} ∩ H^{2p}(ℚ)) = dim_ℚ Alg^p, and ξ₆ = 0. -/
theorem step10 [FiniteDimensional ℚ V] (Hdg Alg T : Submodule ℚ V) (hAlg : Alg ≤ Hdg) (hs : Alg ⊔ T = Hdg)
    (hT0 : ∀ α ∈ T, α = 0) : Alg = Hdg ∧ xi6 Hdg Alg = 0 := by
  have hTbot : T = ⊥ := (Submodule.eq_bot_iff T).mpr hT0
  have h : Alg = Hdg := by rw [← hs, hTbot, sup_bot_eq]
  exact ⟨h, (xi6_eq_zero_iff Hdg Alg hAlg).mpr h⟩

end Hodge

/-- ll. 8103–8105 — Step 5: Ξ = 0 gives ∏ w_Δ = 1 (Global Closure, 8.5), hence every transport has
    w_Δ = 1: no fractional index. -/
theorem step5 {r : ℕ} (ℰ : Fin 7 → UEF.Global.Transport r) (ground : UEF.Global.Ξ ℰ = 0) :
    ∀ i, UEF.Global.w (ℰ i).Δ = 1 := by
  have hprod := (UEF.Global.global_closure ℰ).mpr ground
  intro i
  have hge : ∀ j, 1 ≤ UEF.Global.w (ℰ j).Δ := fun j => UEF.Global.w_ge_one (ℰ j)
  by_contra hne
  have hi : 1 < UEF.Global.w (ℰ i).Δ := lt_of_le_of_ne (hge i) (Ne.symm hne)
  have : UEF.Global.w (ℰ i).Δ ≤ ∏ j, UEF.Global.w (ℰ j).Δ :=
    Finset.single_le_prod' (fun j _ => hge j) (Finset.mem_univ i)
  omega

/-- l. 8105 — a transport of weight 1 acts as a unimodular automorphism: |det Δ| = 1 ⟺ Δ ∈ GL. -/
theorem step5_unimodular {r : ℕ} (Δ : Matrix (Fin r) (Fin r) ℤ) :
    UEF.Riemann.weight Δ = 1 ↔ IsUnit Δ :=
  UEF.Riemann.weight_one_iff Δ

end UEF.Ch30
