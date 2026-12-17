import Flagship
import Projected

/-!
# Trading auxiliary bits against the logarithm of the cover size

Each piece is a signed width-k CNF in the original variables and up to b
Boolean witnesses. Padding the witness alphabet with unused bits is harmless.
Witnesses are existentially quantified separately in each piece. They need
not be unique and the projected pieces may overlap.

The proof enumerates all assignments of the witness bits. A width-k clause
that still has size k after substitution must already have been present
verbatim on the original variables. Hence the lower bounds on internal
positive clauses and on occurrences hold even inside the original-only
subformula of a single projected piece.
-/

namespace Flagship.Existential

open Rate Filter
open scoped Classical
noncomputable section

variable {n b k m M : ℕ}

abbrev Piece (n b : ℕ) := Projected.CNF (Fin n ⊕ Fin b)

/-- Union after existential quantification of each piece's witness variables. -/
def projected (G : Fin M → Piece n b) : Set (Assignment n) :=
  {x | ∃ i, x ∈ Projected.Proj (G i)}

/-- A substitution that keeps each observed coordinate and fixes all witnesses. -/
def pin (y : Assignment b) : Fin n ⊕ Fin b → Projected.Atom (Fin n)
  | .inl i => .inr (i, true)
  | .inr a => .inl (y a)

def slice (F : Piece n b) (y : Assignment b) : CNF n :=
  Projected.substCNF F (pin y)

theorem slice_sol (F : Piece n b) (y : Assignment b) (x : Assignment n) :
    x ∈ sol (slice F y) ↔ Projected.Sat F (Sum.elim x y) := by
  change Projected.Sat (Projected.substCNF F (pin y)) x ↔ _
  rw [Projected.subst_sat]
  have h : (fun v : Fin n ⊕ Fin b => Projected.value x (pin y v)) = Sum.elim x y := by
    funext v
    cases v with
    | inl i => simp [pin, Projected.value]
    | inr a => rfl
  rw [h]

theorem slice_width {F : Piece n b} (hw : Projected.Width F k) (y : Assignment b) :
    width k (slice F y) :=
  hw.subst (pin y)

theorem slice_card (F : Piece n b) (y : Assignment b) : (slice F y).card ≤ F.card :=
  Projected.subst_card F (pin y)

/-- The enumeration works also for M = 0 or b = 0. -/
def unrollIndex (M b : ℕ) : Fin (M * 2 ^ b) ≃ Fin M × Assignment b :=
  (Fintype.equivFinOfCardEq (α := Fin M × Assignment b)
    (by simp [Assignment, Fintype.card_prod])).symm

def unroll (G : Fin M → Piece n b) (j : Fin (M * 2 ^ b)) : CNF n :=
  slice (G (unrollIndex M b j).1) (unrollIndex M b j).2

theorem unroll_width {G : Fin M → Piece n b} (hw : ∀ i, Projected.Width (G i) k) :
    ∀ j, width k (unroll G j) :=
  fun j => slice_width (hw (unrollIndex M b j).1) _

theorem unroll_cover (G : Fin M → Piece n b) : covered (unroll G) = projected G := by
  ext x
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(unrollIndex M b j).1, (unrollIndex M b j).2, (slice_sol _ _ x).mp hj⟩
  · rintro ⟨i,y,hy⟩
    obtain ⟨j,hj⟩ := (unrollIndex M b).surjective (i,y)
    refine ⟨j, ?_⟩
    rw [unroll, hj]
    exact (slice_sol _ _ x).mpr hy

/-! ## A full-width clause remains unchanged -/

def embedLit (n b : ℕ) : Fin n × Bool ↪ (Fin n ⊕ Fin b) × Bool where
  toFun l := (.inl l.1, l.2)
  inj' := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    simpa using h

/-- All clauses of the projected CNF using only original coordinates,
identified with clauses on those coordinates. -/
def observed (F : Piece n b) : CNF n :=
  Finset.univ.filter fun C : Clause n => C.map (embedLit n b) ∈ F

@[simp] theorem mem_observed {F : Piece n b} {C : Clause n} :
    C ∈ observed F ↔ C.map (embedLit n b) ∈ F := by
  simp [observed]

theorem observed_card (F : Piece n b) : (observed F).card ≤ F.card :=
  Finset.card_le_card_of_injOn (Finset.map (embedLit n b))
    (fun _ hc => mem_observed.mp hc) (Finset.map_injective _).injOn

theorem observed_occurs (F : Piece n b) (v : Fin n) :
    occurs (observed F) v ≤ (F.filter fun C => (.inl v, true) ∈ C).card := by
  apply Finset.card_le_card_of_injOn (Finset.map (embedLit n b)) _
    (Finset.map_injective _).injOn
  intro C hc
  obtain ⟨hc,hv⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨mem_observed.mp hc, Finset.mem_map.mpr ⟨(v,true),hv,rfl⟩⟩

private theorem repl_source {l : (Fin n ⊕ Fin b) × Bool} {p : Fin n × Bool}
    {y : Assignment b} (hp : p ∈ Projected.repl (pin y) l) :
    embedLit n b p = l := by
  rcases l with ⟨i,s⟩
  cases i with
  | inr a => simp [Projected.repl, pin] at hp
  | inl i =>
    cases s <;> simp [Projected.repl, pin] at hp <;> subst p <;> rfl

private theorem subst_source {V U : Type*} {F : Projected.CNF V} {σ : V → Projected.Atom U}
    {C : Projected.Clause U} (hc : C ∈ Projected.substCNF F σ) :
    ∃ D ∈ F, ∀ p ∈ C, ∃ q ∈ D, p ∈ Projected.repl σ q := by
  obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨D, (Finset.mem_filter.mp hd).1, fun _ hp => Finset.mem_biUnion.mp hp⟩

theorem full_width_observed {F : Piece n b} {C : Clause n} {y : Assignment b}
    (hw : Projected.Width F k) (hc : C ∈ slice F y) (hcard : C.card = k) :
    C ∈ observed F := by
  obtain ⟨D,hD,he⟩ := subst_source hc
  have hs : C.map (embedLit n b) ⊆ D := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨q,hq,hpq⟩ := he p hp
    rwa [repl_source hpq]
  have heq := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_map,hcard]; exact hw D hD)
  rwa [mem_observed,heq]

theorem charged_subset {F : Piece (size k m) b} (hw : Projected.Width F k)
    (y : Assignment b) :
    charged k m (slice F y) ⊆ charged k m (observed F) := by
  intro C hc
  obtain ⟨hc,hs⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨full_width_observed hw hc hs.1,hs⟩

/-- After expansion, the whole witness budget goes into the exponent.
The count itself forces the prefactor to be nonnegative at this n. -/
theorem unroll_count {ε ρ p : ℝ} (hn : 0 < n)
    (hε : ε + (b : ℝ) / n ≤ ρ) (hM : (M : ℝ) ≤ p * (2 : ℝ)^(ε * n)) :
    ((M * 2 ^ b : ℕ) : ℝ) ≤ p * (2 : ℝ)^(ρ * n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ p := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ε * n))
    rw [zero_mul]
    exact (Nat.cast_nonneg M).trans hM
  have hpow := mul_le_mul_of_nonneg_right hε hn'.le
  rw [add_mul, div_mul_cancel₀ _ hn'.ne'] at hpow
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right hM (Real.rpow_pos_of_pos (by norm_num) (b : ℝ)).le).trans ?_
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow) hp

/-! ## Exact projected covers -/

/-- The same input works for every polynomial prefactor, witness budget
and rate. For a fixed prefactor the lower cutoff on m is uniform in all
the remaining parameters. No witness literal contributes to the charged
clause or occurrence lower bounds. -/
theorem exact_obstruction (k : ℕ) (hk : 2000 ≤ k) :
    ∃ H : CNF (height k), positiveInput k H ∧
      ∀ P : ℕ → ℝ, PolyBound P → ∀ᶠ m : ℕ in atTop,
      ∀ {ε : ℝ} {b M : ℕ} {G : Fin M → Piece (size k m) b},
        (∀ i, Projected.Width (G i) k) →
        projected G = sol (copies k m H) →
        (M : ℝ) ≤ P (size k m) * (2 : ℝ)^(ε * size k m) →
        ε + (b : ℝ) / size k m ≤ epsilon (1/512000) k →
        ∃ i, Large (1/512000) k m (observed (G i)) ∧
          lower (1/512000) k m < ((G i).card : ℝ) := by
  obtain ⟨H,hH,hard⟩ := Flagship.exact_obstruction k hk
  refine ⟨H,hH,?_⟩
  intro P hP
  filter_upwards [hard P hP, eventually_gt_atTop (0 : ℕ)] with m obstruct hm
  intro ε b M G hw hcov hM he
  have hk' : 0 < k := by omega
  have hn : 0 < size k m := Nat.mul_pos hm (height_pos hk')
  obtain ⟨j,hj⟩ := obstruct (unroll_width hw) ((unroll_cover G).trans hcov)
    (unroll_count hn he hM)
  let i := (unrollIndex M b j).1
  have sub : charged k m (unroll G j) ⊆ charged k m (observed (G i)) :=
    charged_subset (hw i) (unrollIndex M b j).2
  have big := large_of_charged (by norm_num : (0 : ℝ) < 1/512000) hk'
    (hj.1.trans_le (Nat.cast_le.mpr (Finset.card_le_card sub)))
  exact ⟨i,big,big.2.1.trans_le (Nat.cast_le.mpr (observed_card _))⟩

/-- Each piece is allowed its own choice of budget. In the second option
we bound positive occurrences only at original coordinates. -/
def WithinBudget (k : ℕ) (C ε : ℝ) (G : Piece n b) : Prop :=
  (G.card : ℝ) ≤ (n : ℝ) * (C / ε)^k ∨
  ∀ v : Fin n, ((G.filter fun D => (.inl v, true) ∈ D).card : ℝ) ≤ (C / ε)^k

theorem observed_small {G : Piece n b} {C ε : ℝ} (h : WithinBudget k C (ε / 2) G) :
    Small k (2*C) ε (observed G) := by
  unfold WithinBudget at h
  rw [show C / (ε / 2) = 2*C / ε by rw [div_div_eq_mul_div]; ring] at h
  rcases h with h | h
  · exact Or.inl ((Nat.cast_le.mpr (observed_card G)).trans h)
  · exact Or.inr (fun v => (Nat.cast_le.mpr (observed_occurs G v)).trans (h v))

/-- A putative absolute base with up to εn witness variables per piece.
Each formula can use a different number of active bits inside this alphabet. -/
def ProjectedUniformBase : Prop :=
  ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ε ≤ η → ∃ P : ℕ → ℝ, PolyBound P ∧
    ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, positiveInput k F →
      ∃ (b M : ℕ) (G : Fin M → Piece n b),
        (b : ℝ) ≤ ε * n ∧ (∀ i, Projected.Width (G i) k) ∧ projected G = sol F ∧
        (M : ℝ) ≤ P n * (2 : ℝ)^(ε * n) ∧ ∀ i, WithinBudget k C ε (G i)

/-- Apply the obstruction at rate ε_k/2, leaving the other half for witnesses. -/
theorem no_uniform_base : ¬ ProjectedUniformBase := by
  rintro ⟨C,η,hC,hη,hu⟩
  have ha : (0 : ℝ) < 1/512000 := by norm_num
  obtain ⟨k,ub,hk,he,hc⟩ := (hu.and ((eventually_ge_atTop (2000 : ℕ)).and
    (((epsilon_tendsto (1/512000)).eventually_le_const hη).and
      (eventually_base ha (2*C))))).exists
  have hk' : 0 < k := by omega
  have hep := epsilon_pos ha hk'
  obtain ⟨P,hP,uf⟩ := ub (epsilon (1/512000) k / 2) (by positivity) (by linarith)
  obtain ⟨H,hH,hard⟩ := exact_obstruction k hk
  obtain ⟨m,obstruct,upper,hm⟩ := ((hard P hP).and
    (((size_tendsto hk').eventually uf).and (eventually_gt_atTop (0 : ℕ)))).exists
  obtain ⟨b,M,G,hb,hw,hcov,hM,hs⟩ := upper _ (positive_copies hH m)
  have hn : (0 : ℝ) < size k m := Nat.cast_pos.mpr (Nat.mul_pos hm (height_pos hk'))
  have hbits := (div_le_iff₀ hn).mpr hb
  obtain ⟨i,big,_⟩ := obstruct hw hcov hM (by linarith)
  exact Large.not_small ha hk' (by positivity) hc big (observed_small (hs i))

end
end Flagship.Existential
