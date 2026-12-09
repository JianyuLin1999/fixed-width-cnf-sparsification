import DensityRate

/-! Exact reduction from covers with existential auxiliary variables to
same-variable covers. Fixing every assignment to a auxiliary variables expands
each output into at most 2^a same-variable pieces without increasing clause
width or clause count. -/
namespace ExplicitCNF.Aux
open Finset Filter Phase3.StandardModel Phase3.DensityRate
open scoped Classical

/-- Existential projection of a signed CNF with a auxiliary variables onto V. -/
def modelsAux {V : Type*} {a : ℕ} (G : Formula (V ⊕ Fin a)) (v : V → Bool) : Prop :=
  ∃ y : Fin a → Bool, models G (Sum.elim v y)

/-- Project one clause onto its original variables in V. -/
noncomputable def projClause {V : Type*} {a : ℕ} (c : Clause (V ⊕ Fin a)) : Clause V :=
  c.biUnion fun l => match l with
    | (Sum.inl x, b) => {(x, b)}
    | (Sum.inr _, _) => ∅

theorem mem_projClause {V : Type*} {a : ℕ} (c : Clause (V ⊕ Fin a)) (x : V) (b : Bool) :
    (x, b) ∈ projClause c ↔ (Sum.inl x, b) ∈ c := by
  unfold projClause
  simp only [mem_biUnion]
  constructor
  · rintro ⟨⟨v | j, s⟩, hc, hl⟩
    · simp only [mem_singleton, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact hc
    · simp at hl
  · intro hc
    exact ⟨(Sum.inl x, b), hc, by simp⟩

theorem card_projClause_le {V : Type*} {a : ℕ} (c : Clause (V ⊕ Fin a)) :
    (projClause c).card ≤ c.card := by
  apply Finset.card_le_card_of_injOn (fun x : V × Bool => (Sum.inl x.1, x.2))
  · intro ⟨x, b⟩ hx
    exact (mem_projClause c x b).mp hx
  · intro ⟨x1, b1⟩ _ ⟨x2, b2⟩ _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2

/-- Specialize a formula with a auxiliary variables to a fixed assignment y. -/
noncomputable def restrictAux {V : Type*} {a : ℕ}
    (G : Formula (V ⊕ Fin a)) (y : Fin a → Bool) : Formula V :=
  (G.filter fun c => ¬ ∃ j : Fin a, (Sum.inr j, y j) ∈ c).image projClause

theorem models_restrictAux {V : Type*} {a : ℕ}
    (G : Formula (V ⊕ Fin a)) (y : Fin a → Bool) (v : V → Bool) :
    models (restrictAux G y) v ↔ models G (Sum.elim v y) := by
  constructor
  · intro h c hc
    by_cases hy : ∃ j : Fin a, (Sum.inr j, y j) ∈ c
    · obtain ⟨j, hj⟩ := hy
      exact ⟨(Sum.inr j, y j), hj, rfl⟩
    · have hmem : projClause c ∈ restrictAux G y :=
        mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, hy⟩, rfl⟩
      obtain ⟨⟨x, b⟩, hl, hv⟩ := h (projClause c) hmem
      exact ⟨(Sum.inl x, b), (mem_projClause c x b).mp hl, hv⟩
  · intro h c' hc'
    obtain ⟨c, hcf, rfl⟩ := mem_image.mp hc'
    obtain ⟨hc, hny⟩ := mem_filter.mp hcf
    obtain ⟨⟨x | j, b⟩, hl, hv⟩ := h c hc
    · exact ⟨(x, b), (mem_projClause c x b).mpr hl, hv⟩
    · exfalso
      have hb : y j = b := hv
      subst hb
      exact hny ⟨j, hl⟩

theorem width_restrictAux {V : Type*} {a k : ℕ}
    (G : Formula (V ⊕ Fin a)) (y : Fin a → Bool)
    (hw : ∀ c ∈ G, c.card ≤ k) : ∀ c' ∈ restrictAux G y, c'.card ≤ k := by
  intro c' hc'
  obtain ⟨c, hcf, rfl⟩ := mem_image.mp hc'
  exact (card_projClause_le c).trans (hw c (mem_filter.mp hcf).1)

theorem card_restrictAux_le {V : Type*} {a : ℕ}
    (G : Formula (V ⊕ Fin a)) (y : Fin a → Bool) :
    (restrictAux G y).card ≤ G.card :=
  Finset.card_image_le.trans (Finset.card_filter_le G _)

/-- An exact width-k cover with at most a auxiliary existential variables per piece. -/
def AuxCover {V : Type*} (F : Formula V) (k n a : ℕ) (C : ℝ) (M : ℕ) : Prop :=
  ∃ G : Fin M → Formula (V ⊕ Fin a),
    (∀ v, models F v ↔ ∃ o, modelsAux (G o) v) ∧
    (∀ o, ∀ c ∈ G o, c.card ≤ k) ∧
    (∀ o, ((G o).card : ℝ) ≤ C * n)

/-- Eliminating a existential auxiliary variables multiplies the cover size by 2^a. -/
theorem elim_aux_cover {V : Type*} {F : Formula V} {k n a M : ℕ} {C : ℝ}
    (h : AuxCover F k n a C M) : Cover F k n C (M * 2^a) := by
  obtain ⟨G, hcov, hwid, hsz⟩ := h
  have hcard : Fintype.card (Fin M × (Fin a → Bool)) = M * 2^a := by
    simp [Fintype.card_prod]
  let e : Fin (M * 2^a) ≃ Fin M × (Fin a → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun idx => restrictAux (G (e idx).1) (e idx).2, ?_, ?_, ?_⟩
  · intro v
    refine (hcov v).trans ⟨?_, ?_⟩
    · rintro ⟨o, y, hy⟩
      refine ⟨e.symm (o, y), ?_⟩
      simpa only [Equiv.apply_symm_apply] using (models_restrictAux (G o) y v).mpr hy
    · rintro ⟨idx, hidx⟩
      exact ⟨(e idx).1, (e idx).2, (models_restrictAux (G (e idx).1) (e idx).2 v).mp hidx⟩
  · intro idx
    exact width_restrictAux (G (e idx).1) (e idx).2 (hwid (e idx).1)
  · intro idx
    have hle : ((restrictAux (G (e idx).1) (e idx).2).card : ℝ) ≤ ((G (e idx).1).card : ℝ) := by
      exact_mod_cast card_restrictAux_le (G (e idx).1) (e idx).2
    exact hle.trans (hsz (e idx).1)

/-- General signed sparsification allowing up to γ*n auxiliary existential variables per piece. -/
def AuxSparsifiesAt (k : ℕ) (C ε γ : ℝ) : Prop :=
  ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Formula (Fin n), Proper F → UsesAll F → (∀ c ∈ F, c.card ≤ k) →
      ∃ M a : ℕ, (a : ℝ) ≤ γ * n ∧ AuxCover F k n a C M ∧
        (M : ℝ) ≤ A * (1 + (n:ℝ))^p * (2:ℝ)^(ε * n)

theorem aux_to_same_var {k : ℕ} {C ε γ : ℝ}
    (hyp : AuxSparsifiesAt k C ε γ) : SparsifiesAt k C (ε + γ) := by
  obtain ⟨A, p, hA, oracle⟩ := hyp
  refine ⟨A, p, hA, ?_⟩
  filter_upwards [oracle] with n hn
  intro F hprop hall hwid
  obtain ⟨M, a, ha, hcov, hM⟩ := hn F hprop hall hwid
  refine ⟨M * 2^a, elim_aux_cover hcov, ?_⟩
  have h2a : ((2^a : ℕ):ℝ) ≤ (2:ℝ)^(γ * n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two ha
  calc
    ((M * 2^a : ℕ):ℝ) = (M:ℝ) * ((2^a : ℕ):ℝ) := by push_cast; ring
    _ ≤ (A * (1 + (n:ℝ))^p * (2:ℝ)^(ε * n)) * (2:ℝ)^(γ * n) :=
      mul_le_mul hM h2a (by positivity) (by positivity)
    _ = A * (1 + (n:ℝ))^p * ((2:ℝ)^(ε * n) * (2:ℝ)^(γ * n)) := by ring
    _ = A * (1 + (n:ℝ))^p * (2:ℝ)^((ε + γ) * n) := by
      rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 2; ring

#print axioms elim_aux_cover
#print axioms aux_to_same_var
end ExplicitCNF.Aux
