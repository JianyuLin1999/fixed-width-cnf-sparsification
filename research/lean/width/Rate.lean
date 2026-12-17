import Mathlib

/-!
# Quantitative consequences of a single-piece estimate

This file proves the passage from Theorem 1 to Corollary 2.  The finite
single-piece estimate is an explicit hypothesis throughout.  No independence
or disjointness of the output pieces is assumed.
-/

namespace Flagship.Rate
open Filter Finset
open scoped Classical Topology
noncomputable section

/-! ## Numerical parameters -/

def height (k : ℕ) : ℕ := k * 2 ^ (5 * k)
def size (k m : ℕ) : ℕ := m * height k
def epsilon (a : ℝ) (k : ℕ) : ℝ := a * (k : ℝ)^2 / (2 * height k)
def constant (a : ℝ) : ℝ := a / (128 * (2 : ℝ)^100)

def threshold (k m : ℕ) : ℝ :=
  (m : ℝ) * ((2 : ℝ)^(100*k))⁻¹ * ((height k : ℝ) / k)^k

def pieceMass (a : ℝ) (k m : ℕ) : ℝ := (2 : ℝ)^(-(a * m * (k : ℝ)^2))
def lower (a : ℝ) (k m : ℕ) : ℝ :=
  (size k m : ℝ) * (constant a * k / epsilon a k)^k

theorem height_pos {k : ℕ} (hk : 0 < k) : 0 < height k := by
  unfold height
  positivity

theorem height_le (k : ℕ) : height k ≤ 64 ^ k := by
  calc
    height k ≤ 2^k * 2^(5*k) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k)).le
    _ = 64 ^ k := by rw [pow_mul, ← mul_pow]; norm_num

theorem epsilon_pos {a : ℝ} {k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    0 < epsilon a k := by
  have hh := height_pos hk
  unfold epsilon
  positivity

theorem constant_pos {a : ℝ} (ha : 0 < a) : 0 < constant a := by
  unfold constant
  positivity

theorem lower_le_threshold {a : ℝ} {k : ℕ} (ha : 0 < a) (hk : 0 < k) (m : ℕ) :
    lower a k m ≤ threshold k m := by
  have hh := height_pos hk
  have scale : constant a * k / epsilon a k =
      ((2 : ℝ)^100)⁻¹ * ((height k : ℝ) / k) / 64 := by
    unfold constant epsilon
    field_simp
    ring
  have h64 : (height k : ℝ) ≤ (64 : ℝ)^k := by exact_mod_cast height_le k
  unfold lower size threshold
  rw [scale, div_pow, mul_pow, inv_pow, ← pow_mul, Nat.cast_mul]
  calc
    _ ≤ ((m : ℝ) * (64 : ℝ)^k) *
        (((2 : ℝ)^(100*k))⁻¹ * ((height k : ℝ) / k)^k / 64^k) := by gcongr
    _ = _ := by field_simp

theorem size_tendsto {k : ℕ} (hk : 0 < k) : Tendsto (size k) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (height_pos hk)) tendsto_id

theorem epsilon_tendsto (a : ℝ) : Tendsto (epsilon a) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (r := (32 : ℝ)) (by norm_num)).const_mul (a / 2)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [epsilon, height, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_mul, show (2 : ℝ)^5 = 32 by norm_num]
  field_simp

/-- This includes arbitrary real polynomials and any function eventually
bounded above by a constant times a power. -/
def PolyBound (P : ℕ → ℝ) : Prop :=
  ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, P n ≤ A * (n : ℝ)^d

theorem polynomial_bound (p : Polynomial ℝ) :
    PolyBound (fun n => p.eval (n : ℝ)) := by
  induction p using Polynomial.induction_on' with
  | monomial d a =>
    refine ⟨|a|, d, abs_nonneg _, Eventually.of_forall fun n => ?_⟩
    simp only [Polynomial.eval_monomial]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  | add p q hp hq =>
    obtain ⟨A, d, hA, hp⟩ := hp
    obtain ⟨B, e, hB, hq⟩ := hq
    refine ⟨A+B, max d e, add_nonneg hA hB, ?_⟩
    filter_upwards [hp, hq, eventually_ge_atTop (1 : ℕ)] with n hn hm h1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    rw [Polynomial.eval_add, add_mul]
    exact add_le_add
      (hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (le_max_left _ _)) hA))
      (hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (le_max_right _ _)) hB))

/-- The exponential part of the allowed number of pieces cancels exactly
half of the exponent in the single-piece bound. -/
theorem rate_identity (a : ℝ) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (2 : ℝ)^(epsilon a k * size k m) * pieceMass a k m =
      (((2 : ℝ)^(a * (k : ℝ)^2 / 2))^m)⁻¹ := by
  have hh := height_pos hk
  unfold pieceMass epsilon size
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
  congr 1
  field_simp
  ring

theorem eventually_small {a δ : ℝ} {k : ℕ} {P : ℕ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hP : PolyBound P) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      P (size k m) * (2 : ℝ)^(epsilon a k * size k m) * pieceMass a k m < δ := by
  obtain ⟨A, d, _, hpol⟩ := hP
  let r := (2 : ℝ)^(a * (k : ℝ)^2 / 2)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul
    (A * (height k : ℝ)^d)
  rw [mul_zero] at ht
  filter_upwards [(size_tendsto hk).eventually hpol, ht.eventually_lt_const hδ] with m hm hlim
  rw [mul_assoc, rate_identity a hk]
  calc
    _ ≤ (A * (size k m : ℝ)^d) * (r^m)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (pow_nonneg (le_trans zero_le_one hr.le) _))
    _ = A * (height k : ℝ)^d * ((m : ℝ)^d / r^m) := by
      rw [size, Nat.cast_mul, mul_pow, div_eq_mul_inv]
      ring
    _ < δ := hlim

/-! ## The same-variable model and finite probability laws -/

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Clause (n : ℕ) := Finset (Fin n × Bool)
abbrev CNF (n : ℕ) := Finset (Clause n)

variable {n k m M : ℕ}

def sol (F : CNF n) : Set (Assignment n) :=
  {x | ∀ c ∈ F, ∃ l ∈ c, x l.1 = l.2}

def width (k : ℕ) (G : CNF n) : Prop := ∀ c ∈ G, c.card ≤ k

def positiveInput (k : ℕ) (F : CNF n) : Prop :=
  (∀ c ∈ F, c.card = k ∧ ∀ l ∈ c, l.2 = true) ∧
  (∀ v : Fin n, ∃ c ∈ F, (v, true) ∈ c)

def internal (k m : ℕ) (c : Clause (size k m)) : Prop :=
  ∃ i : Fin m, ∀ l ∈ c,
    ((finProdFinEquiv (m := m) (n := height k)).symm l.1).1 = i

def charged (k m : ℕ) (G : CNF (size k m)) : CNF (size k m) :=
  G.filter fun c => c.card = k ∧ (∀ l ∈ c, l.2 = true) ∧ internal k m c

def covered (G : Fin M → CNF n) : Set (Assignment n) :=
  {x | ∃ i, x ∈ sol (G i)}

structure Law (n : ℕ) where
  weight : Assignment n → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

def Law.mass (μ : Law n) (S : Set (Assignment n)) : ℝ :=
  ∑ x, if x ∈ S then μ.weight x else 0

/-- Overlap is allowed.  The index type may even be empty. -/
theorem mass_union_le (μ : Law n) (G : Fin M → CNF n) :
    μ.mass (covered G) ≤ ∑ i, μ.mass (sol (G i)) := by
  unfold Law.mass
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))]
  apply sum_le_sum
  intro x _
  have hpos : ∀ i ∈ (univ : Finset (Fin M)),
      (0 : ℝ) ≤ if x ∈ sol (G i) then μ.weight x else 0 := by
    intro i _
    split
    · exact μ.nonneg x
    · exact le_rfl
  by_cases hx : x ∈ covered G
  · rw [if_pos hx]
    obtain ⟨i, hi⟩ := hx
    simpa only [if_pos hi] using single_le_sum hpos (mem_univ i)
  · rw [if_neg hx]
    exact sum_nonneg hpos

/-- This is the entire probabilistic input required in the reduction.
The law can depend on the input and on both numerical parameters, but
the same law must work simultaneously for every sound output. -/
def OnePiece (a : ℝ) (k m : ℕ) (F : CNF (size k m)) (μ : Law (size k m)) : Prop :=
  μ.mass (sol F) = 1 ∧
  ∀ G : CNF (size k m), width k G → sol G ⊆ sol F →
    ((charged k m G).card : ℝ) ≤ threshold k m →
    μ.mass (sol G) ≤ pieceMass a k m

/-- The finite step keeps the dependence on both the family size and
the covered probability, and only charges internal pure positive clauses. -/
theorem finite_obstruction {a : ℝ} {F : CNF (size k m)} {μ : Law (size k m)}
    (one : OnePiece a k m F μ) {G : Fin M → CNF (size k m)}
    (hw : ∀ i, width k (G i)) (hs : ∀ i, sol (G i) ⊆ sol F)
    (hmass : (M : ℝ) * pieceMass a k m < μ.mass (covered G)) :
    ∃ i, threshold k m < ((charged k m (G i)).card : ℝ) := by
  by_contra! hsmall
  have hu := (mass_union_le μ G).trans (sum_le_sum fun i _ =>
    one.2 (G i) (hw i) (hs i) (hsmall i))
  exact (not_le_of_gt hmass) (by simpa using hu)

/-! ## Counting positive literal incidences -/

def occurs (G : CNF n) (v : Fin n) : ℕ :=
  (G.filter fun c => (v, true) ∈ c).card

theorem incidences (G : CNF (size k m)) :
    k * (charged k m G).card ≤ ∑ v, occurs G v := by
  have hc (c : Clause (size k m)) (h : c ∈ charged k m G) :
      (∑ v : Fin (size k m), if (v, true) ∈ c then 1 else 0) = k := by
    obtain ⟨_, he, hp, _⟩ := mem_filter.mp h
    have him : (univ.filter fun v => (v, true) ∈ c) = c.image Prod.fst := by
      ext v
      rw [mem_filter, mem_image]
      constructor
      · intro hv
        exact ⟨(v, true), hv.2, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨mem_univ _, by simpa only [← hp l hl, Prod.mk.eta] using hl⟩
    have inj : Set.InjOn Prod.fst (c : Set (Fin (size k m) × Bool)) := by
      intro l hl r hr eq
      exact Prod.ext eq ((hp l hl).trans (hp r hr).symm)
    rw [sum_boole, him, card_image_of_injOn inj, he, Nat.cast_id]
  calc
    k * (charged k m G).card = ∑ _c ∈ charged k m G, k := by simp [mul_comm]
    _ = ∑ c ∈ charged k m G, ∑ v : Fin (size k m),
        if (v, true) ∈ c then 1 else 0 := (sum_congr rfl hc).symm
    _ = ∑ v, occurs (charged k m G) v := by
      rw [sum_comm]
      simp [occurs, sum_boole]
    _ ≤ ∑ v, occurs G v := by
      apply sum_le_sum
      intro v _
      apply card_le_card
      intro c h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩

/-- The three conclusions are forced on one and the same output. -/
def Large (a : ℝ) (k m : ℕ) (G : CNF (size k m)) : Prop :=
  threshold k m < ((charged k m G).card : ℝ) ∧
  lower a k m < (G.card : ℝ) ∧
  ∃ v : Fin (size k m), (k : ℝ) * (constant a * k / epsilon a k)^k < (occurs G v : ℝ)

theorem large_of_charged {a : ℝ} (ha : 0 < a) (hk : 0 < k) {G : CNF (size k m)}
    (h : threshold k m < ((charged k m G).card : ℝ)) : Large a k m G := by
  have hlow := (lower_le_threshold ha hk m).trans_lt h
  have hsub : (charged k m G).card ≤ G.card := card_filter_le _ _
  refine ⟨h, hlow.trans_le (by exact_mod_cast hsub), ?_⟩
  by_contra! hocc
  have hcount : (k : ℝ) * ((charged k m G).card : ℝ) ≤
      ∑ v, (occurs G v : ℝ) := by exact_mod_cast incidences G
  have hupper := hcount.trans (sum_le_sum (fun v _ => hocc v))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at hupper
  exact (not_le_of_gt hlow) (le_of_mul_le_mul_left hupper (Nat.cast_pos.mpr hk))

/-! ## Eventual obstructions including polynomial factors -/

/-- For every fixed positive fraction and polynomial prefactor, the cutoff
in the number of blocks is independent of the formula, law, and cover. -/
theorem corollary_two {a δ : ℝ} {P : ℕ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hP : PolyBound P) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {F : CNF (size k m)} {μ : Law (size k m)}, OnePiece a k m F μ →
      ∀ {M : ℕ} {G : Fin M → CNF (size k m)},
        (∀ i, width k (G i)) → (∀ i, sol (G i) ⊆ sol F) →
        (M : ℝ) ≤ P (size k m) * (2 : ℝ)^(epsilon a k * size k m) →
        δ ≤ μ.mass (covered G) → ∃ i, Large a k m (G i) := by
  filter_upwards [eventually_small ha hk hP hδ] with m he
  intro F μ one M G hw hs hM hmass
  have hp : 0 ≤ pieceMass a k m := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hbig := ((mul_le_mul_of_nonneg_right hM hp).trans_lt he).trans_le hmass
  obtain ⟨i, hi⟩ := finite_obstruction one hw hs hbig
  exact ⟨i, large_of_charged ha hk hi⟩

theorem exact_cover {a : ℝ} {P : ℕ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hP : PolyBound P) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {F : CNF (size k m)} {μ : Law (size k m)}, OnePiece a k m F μ →
      ∀ {M : ℕ} {G : Fin M → CNF (size k m)},
        (∀ i, width k (G i)) → covered G = sol F →
        (M : ℝ) ≤ P (size k m) * (2 : ℝ)^(epsilon a k * size k m) →
        ∃ i, Large a k m (G i) := by
  filter_upwards [corollary_two ha hk hP zero_lt_one] with m h
  intro F μ one M G hw he hM
  apply h one hw _ hM
  · exact (he ▸ one.1.ge : (1 : ℝ) ≤ μ.mass (covered G))
  · intro i x hx
    rw [← he]
    exact ⟨i, hx⟩

/-! ## A block on numbered variables and its disjoint copies -/

def liftLit (k : ℕ) (i : Fin m) :
    Fin (height k) × Bool ↪ Fin (size k m) × Bool where
  toFun l := (finProdFinEquiv (i, l.1), l.2)
  inj' := by
    rintro ⟨v, b⟩ ⟨u, d⟩ h
    have hv : (i, v) = (i, u) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hb : b = d := congrArg (fun q : Fin (size k m) × Bool => q.2) h
    exact Prod.ext (congrArg Prod.snd hv) hb

def copies (k m : ℕ) (H : CNF (height k)) : CNF (size k m) :=
  univ.biUnion fun i : Fin m => H.image fun c => c.map (liftLit k i)

theorem sol_copies (H : CNF (height k)) (x : Assignment (size k m)) :
    x ∈ sol (copies k m H) ↔
      ∀ i : Fin m, (fun v => x (finProdFinEquiv (i, v))) ∈ sol H := by
  constructor
  · intro hx i c hc
    have hm : c.map (liftLit k i) ∈ copies k m H :=
      mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hc⟩
    obtain ⟨l, hl, he⟩ := hx _ hm
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hl
    exact ⟨p, hp, he⟩
  · intro h c hc
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hi
    obtain ⟨p, hp, he⟩ := h i d hd
    exact ⟨liftLit k i p, mem_map.mpr ⟨p, hp, rfl⟩, he⟩

theorem positive_copies {H : CNF (height k)} (hh : positiveInput k H) (m : ℕ) :
    positiveInput k (copies k m H) := by
  constructor
  · intro c hc
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hi
    refine ⟨(card_map _).trans (hh.1 d hd).1, ?_⟩
    intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hl
    exact (hh.1 d hd).2 p hp
  · intro v
    obtain ⟨⟨i, u⟩, rfl⟩ :=
      (finProdFinEquiv (m := m) (n := height k)).surjective v
    obtain ⟨c, hc, hu⟩ := hh.2 u
    refine ⟨c.map (liftLit k i), mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hc⟩, ?_⟩
    exact mem_map.mpr ⟨(u, true), hu, rfl⟩

/-- Precise interface for the construction and single-piece
probability estimate. The block precedes the quantifier on the copy count. -/
def TheoremOne (a : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ H : CNF (height k), positiveInput k H ∧
    ∀ m : ℕ, 0 < m → ∃ μ : Law (size k m), OnePiece a k m (copies k m H) μ

/-- A piece can meet either the density budget or the maximum positive
literal occurrence budget. Allowing this choice only helps an upper bound. -/
def Small (k : ℕ) (C ε : ℝ) (G : CNF n) : Prop :=
  (G.card : ℝ) ≤ (n : ℝ) * (C / ε)^k ∨
  ∀ v, (occurs G v : ℝ) ≤ (C / ε)^k

/-- We only require the putative upper bound on positive inputs of
exact width k in which all variables occur. The input-size threshold
and the polynomial prefactor may both depend on the width and the rate. -/
def UniformBase : Prop :=
  ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ε ≤ η → ∃ P : ℕ → ℝ, PolyBound P ∧
    ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, positiveInput k F →
      ∃ (M : ℕ) (G : Fin M → CNF n),
        (∀ i, width k (G i)) ∧ covered G = sol F ∧
        (M : ℝ) ≤ P n * (2 : ℝ)^(ε * n) ∧ ∀ i, Small k C ε (G i)

theorem Large.not_small {a C : ℝ} (ha : 0 < a) (hk : 0 < k) (hC : 0 ≤ C)
    (hc : C ≤ constant a * k) {G : CNF (size k m)} (h : Large a k m G) :
    ¬ Small k C (epsilon a k) G := by
  have he := epsilon_pos ha hk
  have hp : (C / epsilon a k)^k ≤ (constant a * k / epsilon a k)^k :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hc he.le) k
  rintro (hsize | hocc)
  · exact (not_le_of_gt h.2.1) (hsize.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
  · obtain ⟨v, hv⟩ := h.2.2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    have hpos := constant_pos ha
    exact (not_le_of_gt hv) ((hocc v).trans (hp.trans (le_mul_of_one_le_left (by positivity) hk1)))

theorem eventually_base {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C ≤ constant a * k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / constant a)
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [mul_comm]
  exact (div_le_iff₀ (constant_pos ha)).mp
    (hN.le.trans (by exact_mod_cast hk))

/-- The entire reduction, conditional only on the finite construction.
Neither the asymptotic mass conclusion nor a cover lower bound is assumed. -/
theorem no_uniform_base {a : ℝ} (ha : 0 < a) (hard : TheoremOne a) :
    ¬ UniformBase := by
  rintro ⟨C, η, hC, hη, hu⟩
  have casesK := hard.and (hu.and ((eventually_gt_atTop (0 : ℕ)).and
    (((epsilon_tendsto a).eventually_le_const hη).and (eventually_base ha C))))
  obtain ⟨k, ⟨H, hH, laws⟩, ub, hk, he, hc⟩ := casesK.exists
  obtain ⟨P, hP, uf⟩ := ub _ (epsilon_pos ha hk) he
  have casesM := (exact_cover ha hk hP).and
    (((size_tendsto hk).eventually uf).and (eventually_gt_atTop (0 : ℕ)))
  obtain ⟨m, obstruct, upper, hm⟩ := casesM.exists
  obtain ⟨μ, hμ⟩ := laws m hm
  obtain ⟨M, G, hw, hcov, hM, hs⟩ := upper _ (positive_copies hH m)
  obtain ⟨i, hi⟩ := obstruct hμ hw hcov hM
  exact Large.not_small ha hk hC hc hi (hs i)

/-! ## Interfaces for supplying the finite estimate -/

def proper (G : CNF n) : Prop :=
  ∀ c ∈ G, ∀ v : Fin n, (v, true) ∈ c → (v, false) ∉ c

def normalize (G : CNF n) : CNF n :=
  G.filter fun c => ∀ v : Fin n, (v, true) ∈ c → (v, false) ∉ c

theorem sol_normalize (G : CNF n) : sol (normalize G) = sol G := by
  ext x
  constructor
  · intro hx c hc
    by_cases hp : ∀ v : Fin n, (v, true) ∈ c → (v, false) ∉ c
    · exact hx c (mem_filter.mpr ⟨hc, hp⟩)
    · push Not at hp
      obtain ⟨v, ht, hf⟩ := hp
      cases hv : x v
      · exact ⟨(v, false), hf, hv⟩
      · exact ⟨(v, true), ht, hv⟩
  · intro hx c hc
    exact hx c (mem_filter.mp hc).1

/-- Tautologies can be discarded before checking the one-piece hypothesis.
Repetitions are absent by the finite-set representation. -/
theorem onePiece_of_proper {a : ℝ} {F : CNF (size k m)} {μ : Law (size k m)}
    (full : μ.mass (sol F) = 1)
    (h : ∀ G : CNF (size k m), proper G → width k G → sol G ⊆ sol F →
      ((charged k m G).card : ℝ) ≤ threshold k m → μ.mass (sol G) ≤ pieceMass a k m) :
    OnePiece a k m F μ := by
  refine ⟨full, ?_⟩
  intro G hw hs hc
  have hsub : charged k m (normalize G) ⊆ charged k m G := by
    intro c hmem
    obtain ⟨hg, ht⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1, ht⟩
  rw [← sol_normalize G] at hs ⊢
  exact h _ (fun _ hmem => (mem_filter.mp hmem).2)
    (fun _ hmem => hw _ (mem_filter.mp hmem).1) hs
    ((Nat.cast_le.mpr (card_le_card hsub)).trans hc)

variable {Ω : Type*} {V : Finset Ω}

/-- The pushforward of a uniform finite experiment. The realization map
may have fibers of arbitrary size, including empty fibers. -/
def sampleLaw (hne : V.Nonempty) (read : Ω → Assignment n) : Law n where
  weight x := ∑ _w ∈ V.filter (fun w => read w = x), (V.card : ℝ)⁻¹
  nonneg _ := sum_nonneg fun _ _ => by positivity
  total := by
    rw [sum_fiberwise V read (fun _ => (V.card : ℝ)⁻¹), sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr hne).ne')

theorem sampleLaw_mass (hne : V.Nonempty) (read : Ω → Assignment n) (S : Set (Assignment n)) :
    (sampleLaw hne read).mass S =
      ((V.filter fun w => read w ∈ S).card : ℝ) / V.card := by
  calc
    _ = ∑ x, ∑ w ∈ V.filter (fun w => read w = x),
        if read w ∈ S then (V.card : ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro x _
      have he : (∑ w ∈ V.filter (fun w => read w = x),
          if read w ∈ S then (V.card : ℝ)⁻¹ else 0) =
          ∑ _w ∈ V.filter (fun w => read w = x),
          if x ∈ S then (V.card : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro w hw
        rw [(mem_filter.mp hw).2]
      rw [he, sum_ite_irrel, sum_const_zero]
      rfl
    _ = _ := by
      rw [sum_fiberwise, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem onePiece_of_samples {a : ℝ} {F : CNF (size k m)}
    (hne : V.Nonempty) (read : Ω → Assignment (size k m))
    (legal : ∀ w ∈ V, read w ∈ sol F)
    (bound : ∀ G : CNF (size k m), proper G → width k G → sol G ⊆ sol F →
      ((charged k m G).card : ℝ) ≤ threshold k m →
      ((V.filter fun w => read w ∈ sol G).card : ℝ) / V.card ≤ pieceMass a k m) :
    OnePiece a k m F (sampleLaw hne read) := by
  apply onePiece_of_proper
  · rw [sampleLaw_mass, filter_eq_self.mpr legal]
    exact div_self (by exact_mod_cast (card_pos.mpr hne).ne')
  · intro G hp hw hs hc
    rw [sampleLaw_mass]
    exact bound G hp hw hs hc

end
end Flagship.Rate
