import StandardModel

/-! The clause-density model and the passage from finite block covers to a
lower bound at fixed width. The size of an output is its number of clauses. -/

namespace Phase3.DensityRate

open Filter StandardModel

/-- A width-k exact cover on the same variables, with at most C*n clauses
per output. The pieces may overlap and need not use every variable. -/
def Cover {V : Type*} (F : Formula V) (k n : ℕ) (C : ℝ) (M : ℕ) : Prop :=
  ∃ G : Fin M → Formula V,
    (∀ v, models F v ↔ ∃ o, models (G o) v) ∧
    (∀ o, ∀ c ∈ G o, c.card ≤ k) ∧
    (∀ o, ((G o).card : ℝ) ≤ C * n)

/-- Uniformity in the input size permits a polynomial prefactor and an
arbitrary threshold. Every variable counted in the input size occurs. -/
def SparsifiesAt (k : ℕ) (C ε : ℝ) : Prop :=
  ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Formula (Fin n), Proper F → UsesAll F → (∀ c ∈ F, c.card ≤ k) →
      ∃ M : ℕ, Cover F k n C M ∧ (M : ℝ) ≤ A*(1+(n:ℝ))^p*(2:ℝ)^(ε*n)

/-- On d*t original variables, compare an exponential lower bound on the
number of pieces with a uniform polynomial times the proposed upper bound. -/
theorem rate_of_finite {b A ε : ℝ} {d p : ℕ} (hb : 0 < b) (hA : 0 < A)
    (bound : ∀ᶠ t : ℕ in atTop,
      b^t ≤ A*(1+((d*t:ℕ):ℝ))^p*(2:ℝ)^(ε*((d*t:ℕ):ℝ))) :
    Real.logb 2 b ≤ ε*d := by
  let base : ℝ := (2:ℝ)^(ε*d)
  have bbase : 0 < base := Real.rpow_pos_of_pos (by norm_num) _
  have hr : b ≤ base := by
    apply CoverRate.exponential_rate (a:=b) (b:=base) (C:=A*(1+(d:ℝ))^p)
      p hb bbase.le (by positivity)
    filter_upwards [bound,eventually_ge_atTop (1:ℕ)] with t ht htpos
    have tr : (1:ℝ) ≤ t := by exact_mod_cast htpos
    have poly : 1+(d:ℝ)*t ≤ (1+d)*t := by linarith
    have epow : (2:ℝ)^(ε*((d*t:ℕ):ℝ)) = base^t := by
      dsimp [base]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Nat.cast_mul]
      congr 1
      ring
    rw [epow,Nat.cast_mul] at ht
    calc
      b^t ≤ _ := ht
      _ ≤ A*((1+(d:ℝ))*t)^p*base^t := by gcongr
      _ = A*(1+(d:ℝ))^p*((t:ℝ)^p*base^t) := by rw [mul_pow]; ring
  have hx := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hb hr
  simpa [base,Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] using hx

/-- A choice of side length just below the forbidden exponential rate yields
an explicit bound, including its rounding loss. -/
theorem explicit_lower {k : ℕ} {C ε δ : ℝ} (hk : 2 ≤ k) (hC : 0 ≤ C) (he : 0 < ε)
    (rate : ∀ h : ℕ, 0 < h → 2*(k:ℝ)*C ≤ (h:ℝ)^(k-1) → δ ≤ ε*((k:ℝ)*h)) :
    (max 0 (δ/(ε*k)-1))^(k-1)/(2*k) ≤ C := by
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ek : 0 < ε*(k:ℝ) := mul_pos he kpos
  let x := δ/(ε*k)
  by_cases hx : 1 < x
  · let h := ⌈x⌉₊ - 1
    have cge : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
    have hs : h + 1 = ⌈x⌉₊ := by dsimp [h]; omega
    have hn : 0 < h := by omega
    have hsmall : (h:ℝ) < x := Nat.lt_ceil.mp (by omega)
    have hlarge : x ≤ (h:ℝ) + 1 := by
      have hceil := Nat.le_ceil x
      rwa [← hs, Nat.cast_add, Nat.cast_one] at hceil
    have pr : ¬ 2*(k:ℝ)*C ≤ (h:ℝ)^(k-1) := by
      intro hbudget
      have hr := rate h hn hbudget
      have hEx := (lt_div_iff₀ ek).mp hsmall
      nlinarith only [hr,hEx]
    apply (div_le_iff₀ (mul_pos (by norm_num) kpos)).mpr
    calc
      (max 0 (x-1))^(k-1) ≤ (h:ℝ)^(k-1) := by
        apply pow_le_pow_left₀ (le_max_left _ _)
        exact max_le (Nat.cast_nonneg h) (by linarith)
      _ ≤ C*(2*k) := by linarith [lt_of_not_ge pr]
  · have z : max 0 (x-1) = 0 := max_eq_left (by linarith)
    change (max 0 (x-1))^(k-1)/(2*k) ≤ C
    rw [z, zero_pow (by omega : k-1 ≠ 0), zero_div]
    exact hC

/-- Quantitative small-epsilon bound. The coefficient depends only on the
width and the positive rate delta, independently of C and epsilon. -/
theorem power_lower {k : ℕ} {C ε δ : ℝ} (hk : 2 ≤ k) (he : 0 < ε) (hδ : 0 < δ)
    (small : ε*k ≤ δ/2)
    (rate : ∀ h : ℕ, 0 < h → 2*(k:ℝ)*C ≤ (h:ℝ)^(k-1) → δ ≤ ε*((k:ℝ)*h)) :
    (δ/(2*(k:ℝ)))^(k-1)/(2*k) ≤ C*ε^(k-1) := by
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ek : 0 < ε*(k:ℝ) := mul_pos he kpos
  have cp : 0 ≤ C := by
    by_contra! neg
    have low : 2*(k:ℝ)*C ≤ (1:ℝ)^(k-1) := by
      have := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<2) kpos) neg
      rw [one_pow]
      linarith
    have bad := rate 1 (by omega) (by simpa using low)
    simp only [Nat.cast_one,mul_one] at bad
    linarith
  have bound := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) kpos)).mp
    (explicit_lower hk cp he rate)
  have hx : δ / (2*(k:ℝ)) ≤ (max 0 (δ/(ε*k)-1))*ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 _) he.le)
    field_simp
    nlinarith only [small,hδ]
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ δ/(2*(k:ℝ))) hx (k-1)
  rw [mul_pow] at hp
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) kpos)).mpr
  exact hp.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_right bound (pow_nonneg he.le (k-1)))

/-- The variant with an occurrence bound on each signed literal, allowing
different signs of one variable to have independent occurrence budgets. -/
def OccurrenceSparsifiesAt (k D : ℕ) (ε : ℝ) : Prop :=
  ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Formula (Fin n), Proper F → UsesAll F → (∀ c ∈ F, c.card ≤ k) →
      ∃ (M : ℕ) (G : Fin M → Formula (Fin n)),
        (∀ v, models F v ↔ ∃ o, models (G o) v) ∧
        (∀ o, ∀ c ∈ G o, c.card ≤ k) ∧ (∀ o l, literalCount (G o) l ≤ D) ∧
        (M : ℝ) ≤ A*(1+(n:ℝ))^p*(2:ℝ)^(ε*n)

private theorem card_of_occurrences {n D : ℕ} (G : Formula (Fin n))
    (nonempty : ∀ c ∈ G, c.Nonempty) (occ : ∀ l, literalCount G l ≤ D) :
    G.card ≤ 2*n*D := by
  classical
  let slice (l : Fin n × Bool) := G.filter (fun c => l ∈ c)
  have incl : G ⊆ Finset.univ.biUnion slice := by
    intro c hc
    obtain ⟨l,hl⟩ := nonempty c hc
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,hl⟩⟩
  calc
    G.card ≤ _ := Finset.card_le_card incl
    _ ≤ ∑ l, (slice l).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n × Bool, D := Finset.sum_le_sum (fun l _ => occ l)
    _ = 2*n*D := by simp [Nat.mul_comm]

/-- Discard pieces containing an empty clause, which accept no assignment.
Every surviving piece has at most 2*n*D clauses by counting its literals. -/
theorem density_of_occurrences {k D : ℕ} {ε : ℝ} (hyp : OccurrenceSparsifiesAt k D ε) :
    SparsifiesAt k (2*(D:ℝ)) ε := by
  classical
  obtain ⟨A,p,hA,oracle⟩ := hyp
  refine ⟨A,p,hA, ?_⟩
  filter_upwards [oracle] with n hn
  intro F hprop hall hw
  obtain ⟨M,G,hm,hwidth,occ,budget⟩ := hn F hprop hall hw
  let keep := Finset.univ.filter (fun o : Fin M => ∀ c ∈ G o, c.Nonempty)
  let index := (Fintype.equivFin ↥keep).symm
  let G' := fun (j : Fin (Fintype.card ↥keep)) => G (index j).1
  refine ⟨Fintype.card ↥keep, ⟨G', ?_, ?_, ?_⟩, ?_⟩
  · intro v
    refine (hm v).trans ⟨?_, ?_⟩
    · rintro ⟨o,ho⟩
      have mem : o ∈ keep := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, fun c hc => ?_⟩
        obtain ⟨l,hl,_⟩ := ho c hc
        exact ⟨l,hl⟩
      exact ⟨index.symm ⟨o,mem⟩, by simpa [G'] using ho⟩
    · rintro ⟨j,hj⟩
      exact ⟨(index j).1,hj⟩
  · intro j
    exact hwidth (index j).1
  · intro j
    have hn := (Finset.mem_filter.mp (index j).property).2
    have hc := card_of_occurrences _ hn (occ (index j).1)
    change ((G (index j).1).card : ℝ) ≤ 2*D*n
    rw [mul_right_comm (2:ℝ)]
    exact_mod_cast hc
  · have leM : Fintype.card ↥keep ≤ M := by
      simpa using (Finset.card_le_univ keep)
    exact (show (Fintype.card ↥keep:ℝ) ≤ M by exact_mod_cast leM).trans budget

end Phase3.DensityRate
