import Mathlib

/-!
# Mixing for binary dual rows

The proof uses unnormalized sums over the fixed ambient space, rather than
changing the vector space as rows are exposed. Off-diagonal compatibility
of two ordered pairs says that both cross dot products vanish.
-/

noncomputable section
open Finset
namespace Flagship.Dual

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Row (d : ℕ) := V d × V d
variable {d : ℕ}

def size (d : ℕ) : ℝ := 2 ^ d

lemma size_pos (d : ℕ) : 0 < size d := by unfold size; positivity

lemma size_one (d : ℕ) : 1 ≤ size d :=
  one_le_pow₀ (by norm_num)

@[simp] lemma card_V (d : ℕ) : (Fintype.card (V d) : ℝ) = size d := by
  simp [V, ZMod.card, size]

@[simp] lemma card_Row (d : ℕ) : (Fintype.card (Row d) : ℝ) = size d ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_V, sq]

def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have s : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases s a with rfl | rfl <;> rcases s b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

def χ (a x : V d) : ℝ := sign (a ⬝ᵥ x)

/-- Character orthogonality by translation in one differing bit. -/
lemma orthogonality (a b : V d) :
    ∑ x : V d, χ a x * χ b x = if a = b then size d else 0 := by
  split_ifs with h
  · subst b
    have e (x : V d) : χ a x * χ a x = 1 := by
      unfold χ sign
      split <;> norm_num
    simp [e, size]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (mt funext h)
    let e : V d := Pi.single i 1
    have ha : sign (a i) * sign (b i) = -1 := by
      generalize hx : a i = u at *
      generalize hy : b i = v at *
      have s : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases s u with rfl | rfl <;> rcases s v with rfl | rfl <;> norm_num [sign] at *
    have aux (c x : V d) : χ c (x + e) = χ c x * sign (c i) := by
      simp [χ, e, dotProduct_add, dotProduct_single, sign_add]
    have z := Equiv.sum_comp (Equiv.addRight e) (fun x => χ a x * χ b x)
    have eq (x : V d) : χ a (x + e) * χ b (x + e) = -(χ a x * χ b x) := by
      rw [aux, aux, mul_mul_mul_comm, ha]
      ring
    change ∑ x : V d, χ a (x + e) * χ b (x + e) = _ at z
    simp only [eq, sum_neg_distrib] at z
    linarith

def compatible (x y : Row d) : Prop :=
  y.1 ⬝ᵥ x.2 = 0 ∧ y.2 ⬝ᵥ x.1 = 0

instance (x y : Row d) : Decidable (compatible x y) := by
  unfold compatible; infer_instance

def slice (B : Finset (Row d)) (x : Row d) : Finset (Row d) :=
  B.filter (compatible x)

lemma slice_card_le (B : Finset (Row d)) (x : Row d) :
    ((slice B x).card : ℝ) ≤ B.card := by
  exact_mod_cast card_filter_le _ _

private lemma energy {α β : Type} [Fintype α] (S : Finset β)
    (f : α → β → ℝ) (C : ℝ)
    (h : ∀ a ∈ S, ∑ b ∈ S, ∑ x : α, f x a * f x b ≤ C) :
    ∑ x : α, (∑ a ∈ S, f x a)^2 ≤ S.card * C := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _a ∈ S, C := by
      apply sum_le_sum
      intro a ha
      rw [sum_comm]
      exact h a ha
    _ = _ := by simp

private lemma left_energy (S : Finset (Row d)) :
    ∑ x : Row d, (∑ a ∈ S, χ a.1 x.2)^2 ≤ S.card * size d ^ 3 := by
  refine energy S (fun (x : Row d) a => χ a.1 x.2) _ ?_
  intro a _
  have e (b : Row d) : (∑ x : Row d, χ a.1 x.2 * χ b.1 x.2) =
      if a.1 = b.1 then size d ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp [orthogonality, sq, size]
  simp only [e]
  calc
    _ ≤ ∑ b : Row d, if a.1 = b.1 then size d ^ 2 else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro b _ _; split <;> positivity
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [size]
      ring

private lemma right_energy (S : Finset (Row d)) :
    ∑ x : Row d, (∑ a ∈ S, χ a.2 x.1)^2 ≤ S.card * size d ^ 3 := by
  refine energy S (fun (x : Row d) a => χ a.2 x.1) _ ?_
  intro a _
  have e (b : Row d) : (∑ x : Row d, χ a.2 x.1 * χ b.2 x.1) =
      if a.2 = b.2 then size d ^ 2 else 0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [orthogonality, sq, size]
  simp only [e]
  calc
    _ ≤ ∑ b : Row d, if a.2 = b.2 then size d ^ 2 else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro b _ _; split <;> positivity
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [size]
      ring

private lemma mixed_energy (S : Finset (Row d)) :
    ∑ x : Row d, (∑ a ∈ S, χ a.1 x.2 * χ a.2 x.1)^2 ≤ S.card * size d ^ 3 := by
  refine energy S (fun (x : Row d) a => χ a.1 x.2 * χ a.2 x.1) _ ?_
  intro a ha
  have e (b : Row d) : (∑ x : Row d, (χ a.1 x.2 * χ a.2 x.1) *
      (χ b.1 x.2 * χ b.2 x.1)) = if a = b then size d ^ 2 else 0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [mul_mul_mul_comm (χ a.1 _) (χ a.2 _) (χ b.1 _) (χ b.2 _)]
    simp_rw [← Finset.mul_sum, orthogonality, ← Finset.sum_mul, orthogonality]
    by_cases h : a.1 = b.1 <;> simp [h, Prod.ext_iff, sq]
  simp only [e, sum_ite_eq, if_pos ha]
  exact pow_le_pow_right₀ (size_one d) (by decide : 2 ≤ 3)


private lemma split_error (S : Finset (Row d)) (x : Row d) :
    4 * ((slice S x).card : ℝ) - S.card =
      (∑ a ∈ S, χ a.1 x.2) + (∑ a ∈ S, χ a.2 x.1) +
      ∑ a ∈ S, χ a.1 x.2 * χ a.2 x.1 := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  have h (a : Row d) :
      χ a.1 x.2 + χ a.2 x.1 + χ a.1 x.2 * χ a.2 x.1 =
      4 * (if compatible x a then (1 : ℝ) else 0) - 1 := by
    by_cases u : a.1 ⬝ᵥ x.2 = 0 <;> by_cases v : a.2 ⬝ᵥ x.1 = 0 <;>
      norm_num [χ, sign, compatible, u, v]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [slice]

/-- The core mixing estimate. The square is summed over the unconditioned
pair, before conditioning on the diagonal dot product being one. -/
theorem slice_energy (S : Finset (Row d)) :
    ∑ x : Row d, (4 * ((slice S x).card : ℝ) - S.card) ^ 2 ≤
      9 * (S.card : ℝ) * size d ^ 3 := by
  have hs (a b c : ℝ) : (a+b+c)^2 ≤ 3 * (a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  simp_rw [split_error]
  refine (sum_le_sum (s := univ) fun x _ => hs _ _ _).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  linarith [left_energy S, right_energy S, mixed_energy S]

/-- Number of exceptional pairs is controlled for either tail. -/
theorem deviation (S : Finset (Row d)) (T : Finset (Row d)) (t : ℝ)
    (hn : 0 ≤ t) (ht : ∀ x ∈ T, t ≤ |4 * ((slice S x).card : ℝ) - S.card|) :
    T.card * t ^ 2 ≤ 9 * (S.card : ℝ) * size d ^ 3 := by
  calc
    _ = ∑ _x ∈ T, t^2 := by simp
    _ ≤ ∑ x ∈ T, (4 * ((slice S x).card : ℝ) - S.card) ^ 2 := by
      apply sum_le_sum
      intro x hx
      rw [← sq_abs (4 * ((slice S x).card : ℝ) - S.card)]
      exact pow_le_pow_left₀ hn (ht x hx) 2
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun _ _ _ => sq_nonneg _)).trans (slice_energy S)


/-! ## Pivot bounds with explicit constants -/

variable {Q q : ℕ}

/-- Numerical conditions at the starting rank Q. -/
structure Scale (d Q : ℕ) where
  D : ℝ
  hlo : 32 ≤ D
  hq : (Q : ℝ) * 16 ≤ D
  hpow : (4 : ℝ)^Q ≤ D^2
  hdim : D^100 ≤ size d

def parameters (hq : 1 ≤ Q) (h : 1000 * Q ≤ d) : Scale d Q where
  D := 2 ^ (Q+4)
  hlo := by
    rw [show (32:ℝ) = 2 ^ 5 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  hq := by
    have l : (Q:ℝ) ≤ 2 ^ Q := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [pow_add]
    norm_num
    gcongr
  hpow := by
    rw [← pow_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  hdim := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace Scale

variable (p : Scale d Q)

lemma pos : 0 < p.D := by linarith [p.hlo]

lemma ge : 1 ≤ p.D := by linarith [p.hlo]

lemma eps_small {q : ℕ} (hq : q ≤ Q) : (q:ℝ) / p.D ≤ 1/16 := by
  have h : (q:ℝ) ≤ Q := by exact_mod_cast hq
  rw [div_le_iff₀ p.pos]
  linarith [p.hq]

lemma eps_one : 0 < 1 / p.D ∧ 1 / p.D ≤ 1/16 := by
  constructor
  · exact one_div_pos.mpr p.pos
  rw [div_le_iff₀ p.pos]
  linarith [p.hlo]

lemma pow_lower (hq : q ≤ Q) :
    (15:ℝ)/16 ≤ (1 - 1/p.D)^q := by
  have a := one_add_mul_le_pow (a := -(1 / p.D)) (by linarith [p.eps_one.2]) q
  rw [← sub_eq_add_neg, mul_neg, mul_one_div] at a
  linarith [p.eps_small hq]

lemma pow_upper (hq : q ≤ Q) :
    (1 + 1/p.D)^q ≤ (5:ℝ)/4 := by
  have h0 : 0 ≤ 1 - 1/p.D := by linarith [p.eps_one.2]
  have h1 : 0 ≤ 1 + 1/p.D := by linarith [p.eps_one.1]
  have h2 : (1 + 1/p.D)^q * (1 - 1/p.D)^q ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg h1 h0)
      (by nlinarith [sq_nonneg (1/p.D)])
  have hz := mul_le_mul_of_nonneg_left (p.pow_lower hq) (pow_nonneg h1 q)
  linarith

def large (S : Finset (Row d)) : Prop := size d ^ 2 ≤ p.D ^ 16 * S.card

def bad (S : Finset (Row d)) : Finset (Row d) := by
  classical
  exact univ.filter fun x => p.large S ∧
    (S.card : ℝ) / p.D ≤ |4 * ((slice S x).card : ℝ) - S.card|

lemma bad_iff {S : Finset (Row d)} {x : Row d} :
    x ∈ p.bad S ↔ p.large S ∧
      (S.card : ℝ) / p.D ≤ |4 * ((slice S x).card : ℝ) - S.card| := by
  classical
  simp [bad]

lemma bad_card (S : Finset (Row d)) :
    ((p.bad S).card : ℝ) * p.D ^ 30 ≤ size d ^ 2 := by
  classical
  have hN := size_pos d
  have hD := p.pos
  by_cases h : p.large S
  · unfold large at h
    have hS : 0 < (S.card : ℝ) := pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) h) (by positivity)
    have e := deviation S (p.bad S) (S.card / p.D) (by positivity)
      (fun x hx => (p.bad_iff.mp hx).2)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at e
    have f : (p.bad S).card * (S.card:ℝ) ≤ 9 * size d ^ 3 * p.D ^ 2 := by
      apply le_of_mul_le_mul_right _ hS
      linarith
    have hd : 9 * p.D ^ 48 ≤ size d := by
      calc
        _ ≤ p.D * p.D ^ 48 := by gcongr; linarith [p.hlo]
        _ = p.D ^ 49 := by ring
        _ ≤ p.D ^ 100 := pow_le_pow_right₀ p.ge (by decide)
        _ ≤ _ := p.hdim
    apply le_of_mul_le_mul_right _ (show 0 < size d ^ 2 by positivity)
    calc
      _ ≤ (p.bad S).card * p.D ^ 30 * (p.D ^ 16 * S.card) := by gcongr
      _ = ((p.bad S).card * (S.card:ℝ)) * p.D ^ 46 := by ring
      _ ≤ (9 * size d ^ 3 * p.D ^ 2) * p.D ^ 46 := by gcongr
      _ = size d ^ 3 * (9 * p.D ^ 48) := by ring
      _ ≤ size d ^ 3 * size d := by gcongr
      _ = _ := by ring
  · have eq : p.bad S = ∅ := by ext x; simp [p.bad_iff, h]
    rw [eq]
    simp [sq_nonneg]

lemma good_slice {S : Finset (Row d)} {x : Row d} (h : p.large S)
    (hx : x ∉ p.bad S) :
    (1 - 1/p.D) * S.card ≤ 4 * ((slice S x).card : ℝ) ∧
    4 * ((slice S x).card : ℝ) ≤ (1 + 1/p.D) * S.card := by
  have ht := abs_lt.mp (lt_of_not_ge (fun hn => hx (p.bad_iff.mpr ⟨h, hn⟩)))
  rw [sub_mul, add_mul, one_mul, one_div, inv_mul_eq_div]
  constructor <;> linarith [ht.1, ht.2]

end Scale


namespace Scale
variable (p : Scale d Q)

/-- Uniformly over any q further row tests, even charging the entire
failure set at cost 4^q, the contribution is a small fraction of S. -/
lemma many_bad {S : Finset (Row d)} (h : p.large S) (hq : q ≤ Q)
    (B : Fin q → Finset (Row d)) :
    4 ^ q * (((univ.biUnion fun i => p.bad (B i)).card : ℝ)) ≤ S.card / 16 := by
  have hD := p.pos
  let E := univ.biUnion fun i => p.bad (B i)
  have a : (E.card:ℝ) ≤ ∑ i, ((p.bad (B i)).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s := univ) (t := fun i => p.bad (B i)))
  have b : (E.card:ℝ) * p.D ^ 30 ≤ q * size d ^ 2 := by
    calc
      _ ≤ (∑ i, ((p.bad (B i)).card:ℝ)) * p.D ^ 30 := by gcongr
      _ = ∑ i, (p.bad (B i)).card * p.D ^ 30 := sum_mul _ _ _
      _ ≤ ∑ _ : Fin q, size d ^ 2 := sum_le_sum fun i _ => p.bad_card (B i)
      _ = _ := by simp
  have c : (4:ℝ)^q ≤ p.D ^ 2 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hq).trans p.hpow
  have eq : (q:ℝ)*16 ≤ p.D := le_trans (by gcongr) p.hq
  unfold large at h
  change (4:ℝ)^q * E.card ≤ _
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  apply le_of_mul_le_mul_right _ (show 0 < p.D ^ 30 by positivity)
  calc
    _ = (4:ℝ)^q * ((E.card:ℝ) * p.D ^ 30) * 16 := by ring
    _ ≤ (p.D ^ 2) * (q * size d ^ 2) * 16 := by gcongr
    _ = ((q:ℝ) * 16) * size d ^ 2 * p.D ^ 2 := by ring
    _ ≤ p.D * (p.D ^ 16 * S.card) * p.D ^ 2 := by gcongr
    _ = S.card * p.D ^ 19 := by ring
    _ ≤ _ := by gcongr; exact p.ge; decide

lemma one_bad {S : Finset (Row d)} (h : p.large S) :
    ((p.bad S).card : ℝ) ≤ S.card / 16 := by
  have hd := p.pos
  unfold large at h
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  apply le_of_mul_le_mul_right _ (show 0 < p.D ^ 16 by positivity)
  calc
    _ = ((p.bad S).card:ℝ) * (16 * p.D ^ 16) := by ring
    _ ≤ ((p.bad S).card:ℝ) * (p.D * p.D ^ 16) := by gcongr; linarith [p.hlo]
    _ = ((p.bad S).card:ℝ) * p.D ^ 17 := by ring
    _ ≤ ((p.bad S).card:ℝ) * p.D ^ 30 := by gcongr; exact p.ge; decide
    _ ≤ _ := (p.bad_card S).trans (by linarith)

end Scale

/-- A row price is a majorant on the number of usable rows, with a
second condition ensuring room to absorb very small events. -/
structure Price (Q q : ℕ) (B : Finset (Row d)) (u : ℝ) : Prop where
  bound : (B.card:ℝ) ≤ u
  reserve : (B.card:ℝ)^3 * size d ^ 2 ≤ (u * 4^(Q-q))^4

namespace Price
variable {B : Finset (Row d)} {u : ℝ} (P : Price Q q B u)
include P

lemma nn : 0 ≤ u := le_trans (Nat.cast_nonneg _) P.bound

lemma small (p : Scale d Q) (hq : q ≤ Q) (hn : ¬p.large B) :
    (B.card:ℝ) * 4^q ≤ u := by
  have hn' := le_of_not_ge (show ¬size d ^2 ≤ p.D^16 * B.card from hn)
  have hd := p.pos
  have h4 : ((4:ℝ)^Q)^4 ≤ p.D ^16 := by
    calc
      _ ≤ (p.D ^ 2)^4 := by gcongr; exact p.hpow
      _ = p.D^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ p.ge (by decide)
  apply le_of_mul_le_mul_right _ (show 0 < (4:ℝ)^(Q-q) by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg P.nn (by positivity))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hq, mul_pow]
  calc
    _ ≤ (B.card:ℝ)^4 * p.D^16 := by gcongr
    _ = (B.card:ℝ)^3 * (p.D^16 * B.card) := by ring
    _ ≤ (B.card:ℝ)^3 * size d ^2 := by gcongr
    _ ≤ _ := P.reserve

lemma sliced {i : ℕ} (hq : q = i + 1) (hle : q ≤ Q)
    (x : Row d) (v : ℝ) (hv : u ≤ v*4) (h : ((slice B x).card:ℝ) ≤ v) :
    Price Q i (slice B x) v := by
  refine ⟨h, ?_⟩
  calc
    _ ≤ (B.card:ℝ)^3 * size d ^2 := by gcongr; exact filter_subset _ _
    _ ≤ _ := P.reserve
    _ ≤ (v * (4:ℝ)^(Q-i))^4 := by
      rw [show Q-i = (Q-q)+1 by omega, pow_succ (4:ℝ) (Q-q), mul_comm _ (4:ℝ), ← mul_assoc v]
      have := P.nn
      gcongr

end Price


/-- Number of tuples with all distinct-row cross products zero, multiplied by
4 for every unordered pair of rows. The factor cancels in all probabilities. -/
def count : (q : ℕ) → (Fin q → Finset (Row d)) → ℝ
  | 0, _ => 1
  | q+1, B => ∑ x ∈ B 0, 4^q * count q (fun i => slice (B i.succ) x)

namespace Scale
variable (p : Scale d Q)
include p

lemma good_price (h : q+1 ≤ Q) (B : Finset (Row d)) (u : ℝ)
    (P : Price Q (q+1) B u) (x : Row d) (hx : x ∉ p.bad B) :
    Price Q q (slice B x) (((1 + 1 / p.D) / 4) * u) := by
  have hu := P.nn
  have he := p.eps_one.1
  refine P.sliced rfl h x _ (by nlinarith) ?_
  by_cases hb : p.large B
  · have H := (p.good_slice hb hx).2
    have hmul := mul_le_mul_of_nonneg_left P.bound
      (by linarith : 0 ≤ 1 + 1 / p.D)
    linarith
  · have H := P.small p h hb
    have hpow : (4:ℝ) ≤ 4^(q+1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 1 ≤ q+1)
    have hsmall := (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg B.card)).trans H
    nlinarith [slice_card_le B x]

lemma count_upper_aux (n : ℕ) (hn : n ≤ Q)
    (B : Fin n → Finset (Row d)) (u : Fin n → ℝ)
    (hb : ∀ i, Price Q n (B i) (u i)) :
    count n B ≤ (3/2:ℝ)^n * ∏ i, u i := by
  induction n with
  | zero => simp [count]
  | succ q ih =>
    have hq : q ≤ Q := by omega
    let T := (3/2:ℝ)^q * ∏ i : Fin q, u i.succ
    have hu (i : Fin (q+1)) : 0 ≤ u i := (hb i).nn
    have hT : 0 ≤ T := mul_nonneg (by positivity) (prod_nonneg fun i _ => hu _)
    let f := fun x : Row d => 4^q * count q (fun i => slice (B i.succ) x)
    let E := univ.biUnion fun i : Fin q => p.bad (B i.succ)
    have crude (x : Row d) : f x ≤ 4^q * T := by
      refine mul_le_mul_of_nonneg_left (ih hq _ (fun i => u i.succ) ?_) (by positivity)
      intro i
      exact (hb i.succ).sliced rfl hn _ _ (by linarith [hu i.succ]) ((slice_card_le _ _).trans (hb i.succ).bound)
    have typical (x : Row d) (hx : x ∉ E) : f x ≤ 5/4 * T := by
      let r := (1 + 1 / p.D) / 4
      have H := ih hq (fun i => slice (B i.succ) x) (fun i => r * u i.succ)
        (fun i => p.good_price hn _ _ (hb i.succ) x
          (fun he => hx (mem_biUnion.mpr ⟨i, mem_univ _, he⟩)))
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at H
      refine (mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ 4^q)).trans ?_
      calc
        _ = (4*r)^q * T := by unfold T; rw [mul_pow]; ring
        _ ≤ _ := by
          rw [show 4*r = 1 + 1/p.D by unfold r; ring]
          exact mul_le_mul_of_nonneg_right (p.pow_upper hq) hT
    rw [count, pow_succ, Fin.prod_univ_succ]
    change (∑ x ∈ B 0, f x) ≤ _
    suffices (∑ x ∈ B 0, f x) ≤ 3/2 * u 0 * T by
      unfold T at this
      linarith
    by_cases hs : p.large (B 0)
    · have HC : (4:ℝ)^q * E.card ≤ (B 0).card / 16 :=
        p.many_bad hs hq (fun i => B i.succ)
      calc
        _ ≤ ∑ x ∈ B 0, (5/4 * T + if x ∈ E then 4^q * T else 0) := by
          apply sum_le_sum
          intro x _
          by_cases hx : x ∈ E
          · rw [if_pos hx]; linarith [crude x]
          · rw [if_neg hx, add_zero]; exact typical x hx
        _ ≤ ∑ _x ∈ B 0, 5/4*T + ∑ x : Row d, if x ∈ E then 4^q * T else 0 := by
          rw [sum_add_distrib]
          apply add_le_add le_rfl
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro _ _ _; split <;> positivity
        _ = ((5/4) * (B 0).card + 4^q * E.card) * T := by
          rw [← sum_filter, show univ.filter (fun x => x ∈ E) = E by ext; simp]
          simp only [sum_const, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hT
          linarith [(hb 0).bound, hu 0]
    · have HC := (hb 0).small p hn hs
      calc
        _ ≤ ∑ _x ∈ B 0, 4^q * T := sum_le_sum fun x _ => crude x
        _ = ((B 0).card * (4:ℝ)^q) * T := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hT
          rw [pow_succ] at HC
          linarith [hu 0]

end Scale


lemma count_nn (q : ℕ) (B : Fin q → Finset (Row d)) : 0 ≤ count q B := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [count]
    exact sum_nonneg fun x _ => mul_nonneg (by positivity) (ih _)

namespace Scale
variable (p : Scale d Q)
include p

lemma count_lower_aux (n : ℕ) (hn : n ≤ Q) (B : Finset (Row d))
    (hB : size d ^ 2 ≤ 4 * 8 ^ (Q-n) * (B.card:ℝ)) :
    (3/4 * (B.card:ℝ))^n ≤ count n (fun _ => B) := by
  induction n generalizing B with
  | zero => simp [count]
  | succ q ih =>
    have hD := p.pos
    have hq : q ≤ Q := by omega
    have hlarge : p.large B := by
      unfold large
      refine hB.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      calc
        _ ≤ p.D * ((4:ℝ)^Q)^2 := by
          apply mul_le_mul (by linarith [p.hlo]) _ (by positivity) hD.le
          calc
            _ ≤ (8:ℝ)^Q := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
            _ ≤ ((4:ℝ)^2)^Q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p.D * (p.D^2)^2 := by gcongr; exact p.hpow
        _ = p.D ^ 5 := by ring
        _ ≤ _ := pow_le_pow_right₀ p.ge (by decide)
    let T := B \ p.bad B
    have ht : 15 / 16 * (B.card:ℝ) ≤ T.card := by
      have H : (B.card:ℝ) ≤ (T.card:ℝ) + (p.bad B).card := by
        exact_mod_cast (show B.card ≤ T.card + (p.bad B).card from card_le_card_sdiff_add_card)
      linarith [p.one_bad hlarge]
    let F := fun x : Row d => 4^q * count q (fun _ => slice B x)
    let v := (3/4 * (B.card:ℝ))^q
    have lower (x : Row d) (hx : x ∈ T) : 15/16 * v ≤ F x := by
      have hgood := (p.good_slice hlarge (mem_sdiff.mp hx).2).1
      have hsmall : (B.card:ℝ) ≤ 8 * (slice B x).card := by
        nlinarith [p.eps_one.2, Nat.cast_nonneg (α := ℝ) B.card]
      have hnext : size d ^ 2 ≤ 4 * 8 ^ (Q-q) * ((slice B x).card:ℝ) := by
        apply hB.trans
        rw [show Q-q = (Q-(q+1))+1 by omega, pow_succ (8:ℝ) (Q-(q+1)),
          ← mul_assoc, mul_assoc _ (8:ℝ)]
        exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      calc
        _ ≤ (1-1/p.D)^q * v := mul_le_mul_of_nonneg_right (p.pow_lower hq)
          (by unfold v; positivity)
        _ = ((1-1/p.D) * (3/4 * (B.card:ℝ)))^q := by unfold v; rw [mul_pow (1-1/p.D)]
        _ ≤ (4 * (3/4 * ((slice B x).card:ℝ)))^q := by
          apply pow_le_pow_left₀ _ _ q
          · exact mul_nonneg (by linarith [p.eps_one.2]) (by positivity)
          · linarith
        _ ≤ F x := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (ih hq _ hnext) (by positivity)
    rw [count, pow_succ]
    change v * _ ≤ ∑ x ∈ B, F x
    calc
      _ ≤ T.card * (15/16 * v) := by
        have hz : 0 ≤ v := by unfold v; positivity
        nlinarith [mul_le_mul_of_nonneg_right ht hz, mul_nonneg hz (Nat.cast_nonneg (α := ℝ) B.card)]
      _ = ∑ _x ∈ T, 15/16 * v := by simp
      _ ≤ ∑ x ∈ T, F x := sum_le_sum lower
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun x _ _ => mul_nonneg (by positivity) (count_nn _ _))

end Scale


/-! ## Joint-hit inequality -/

/-- Rows with diagonal pairing one. -/
def diag (d : ℕ) : Finset (Row d) := univ.filter (fun a => a.1 ⬝ᵥ a.2 = 1)

lemma diag_count (d : ℕ) :
    2 * ((diag d).card:ℝ) = size d ^2 - size d := by
  have hzero (a : V d) :
      ∑ x : V d, χ a x = if a = 0 then size d else 0 := by
    simpa [χ, sign] using orthogonality a 0
  have hsum : ∑ x : Row d, χ x.1 x.2 = size d := by
    rw [Fintype.sum_prod_type]
    simp [hzero]
  have eq (a : Row d) :
      2 * (if a.1 ⬝ᵥ a.2 = 1 then (1:ℝ) else 0) = 1 - χ a.1 a.2 := by
    have s : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases s (a.1 ⬝ᵥ a.2) with h | h <;> norm_num [χ, sign, h]
  unfold diag
  rw [← sum_boole, mul_sum]
  simp_rw [eq]
  rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul, mul_one, card_univ, card_Row]

lemma diag_size (hd : 1 ≤ d) : size d ^ 2 ≤ 4 * ((diag d).card:ℝ) := by
  have ht : 2 ≤ size d := by
    simpa [size] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  nlinarith [diag_count d]

/-- Ambient density, not conditioned on the diagonal pairing. -/
def density (B : Finset (Row d)) : ℝ := B.card / size d ^ 2

lemma initial_price (Q : ℕ) (B : Finset (Row d)) :
    Price Q Q (B ∩ diag d) (size d ^ 2 * density B ^ ((3:ℝ)/4)) := by
  let u := size d ^ 2 * density B ^ ((3:ℝ)/4)
  have hsize := size_pos d
  have hd : 0 ≤ density B := by unfold density; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have e : u ^ 4 = (B.card:ℝ)^3 * size d ^ 2 := by
    unfold u
    rw [mul_pow, ← Real.rpow_mul_natCast hd, show (3:ℝ)/4 * (↑(4:ℕ):ℝ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
    unfold density
    field_simp
  have hle : (B.card:ℝ) ≤ size d ^ 2 := by
    rw [← card_Row]
    exact_mod_cast card_le_univ B
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hu
    rw [e]
    calc
      _ ≤ (B.card:ℝ)^4 := by gcongr; exact inter_subset_left
      _ = (B.card:ℝ)^3 * B.card := by ring
      _ ≤ _ := by gcongr
  · rw [Nat.sub_self, pow_zero, mul_one, e]
    gcongr
    exact inter_subset_left

/-- Ratio for the uniform law of partial dual systems. The factors of
four in the recursive counts cancel. -/
def rowProbability (B : Fin Q → Finset (Row d)) : ℝ :=
  count Q (fun i => B i ∩ diag d) / count Q (fun _ => diag d)

/-- Lemma 4(A) in the uniform partial-dual-system model. -/
theorem joint_hit (hd : 1000 * Q ≤ d) (B : Fin Q → Finset (Row d)) :
    rowProbability B ≤ 8 ^ Q * ∏ i, density (B i) ^ ((3:ℝ)/4) := by
  by_cases hq : 1 ≤ Q
  · let p := parameters hq hd
    have hD := diag_size (d := d) (by omega)
    have hn := size_pos d
    have hl := p.count_lower_aux Q le_rfl (diag d) (by simpa using hD)
    have hpos : 0 < ((diag d).card:ℝ) := by nlinarith [sq_pos_of_pos hn]
    have ht := p.count_upper_aux Q le_rfl (fun i => B i ∩ diag d)
      (fun i => size d ^ 2 * density (B i) ^ ((3:ℝ)/4)) (fun i => initial_price Q (B i))
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at ht
    let z := ∏ i, density (B i) ^ ((3:ℝ)/4)
    have hz : 0 ≤ z := prod_nonneg fun i _ => Real.rpow_nonneg
      (by unfold density; positivity) _
    unfold rowProbability
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hl)]
    apply ht.trans
    change _ * (_ * z) ≤ 8 ^ Q * z * _
    calc
      _ = (3/2 * size d ^ 2) ^ Q * z := by rw [mul_pow, mul_assoc]
      _ ≤ (8 * (3/4 * ((diag d).card:ℝ))) ^ Q * z := by
        apply mul_le_mul_of_nonneg_right _ hz
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 8 ^ Q * z * ((3/4:ℝ) * (diag d).card)^Q := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · have h : Q = 0 := by omega
    subst Q
    simp [rowProbability, count]


/-! ## Exact counting semantics for finite dual systems -/

def Meets (B : Fin q → Finset (Row d)) (z : Fin q → Row d) : Prop :=
  (∀ i, z i ∈ B i) ∧ (∀ i j, i ≠ j → compatible (z i) (z j))

instance (B : Fin q → Finset (Row d)) (z : Fin q → Row d) :
    Decidable (Meets B z) := by unfold Meets; infer_instance

lemma comp_symm {x y : Row d} (h : compatible x y) : compatible y x := by
  exact ⟨by rw [dotProduct_comm]; exact h.2, by rw [dotProduct_comm]; exact h.1⟩

lemma meets_cons (B : Fin (q+1) → Finset (Row d)) (x : Row d)
    (z : Fin q → Row d) :
    Meets B (Fin.cons x z) ↔
    x ∈ B 0 ∧ Meets (fun i => slice (B i.succ) x) z := by
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨by simpa using hm 0, ?_, ?_⟩
    · intro i
      exact mem_filter.mpr ⟨by simpa using hm i.succ,
        by simpa using hc 0 i.succ (Fin.succ_ne_zero i).symm⟩
    · intro i j hij
      simpa using hc i.succ j.succ (by simpa using hij)
  · rintro ⟨hx, hm, hc⟩
    have h (i : Fin q) := mem_filter.mp (hm i)
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using (h i).1
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rename_i j; simpa using (h j).2
      · rename_i i; simpa using comp_symm (h i).2
      · rename_i i j; simpa using hc i j (by simpa using hij)

def factor : ℕ → ℝ
  | 0 => 1
  | q+1 => 4^q * factor q

lemma factor_pos (q : ℕ) : 0 < factor q := by
  induction q with
  | zero => simp [factor]
  | succ q ih => rw [factor]; positivity

lemma count_as_sum (q : ℕ) (B : Fin q → Finset (Row d)) :
    count q B = factor q * ∑ z : Fin q → Row d, if Meets B z then (1:ℝ) else 0 := by
  induction q with
  | zero => simp [count, factor, Meets]
  | succ q ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (q+1) => Row d)),
      Fintype.sum_prod_type, count, factor, mul_sum]
    rw [← Fintype.sum_extend_by_zero (B 0)]
    refine sum_congr rfl ?_
    intro x _
    by_cases hx : x ∈ B 0
    · rw [if_pos hx, ih, ← mul_assoc]
      congr 1
      apply sum_congr rfl
      intro z _
      change _ = if Meets B (Fin.cons x z) then (1:ℝ) else 0
      simp only [meets_cons, hx, true_and]
    · rw [if_neg hx]
      have hz (z : Fin q → Row d) : ¬ Meets B (Fin.cons x z) := by
        rw [meets_cons]; simp [hx]
      change _ = _ * ∑ z : Fin q → Row d, if Meets B (Fin.cons x z) then (1:ℝ) else 0
      simp [hz]

/-- All ordered length-q systems with xᵢ · yⱼ = δᵢⱼ. -/
def systems (d q : ℕ) : Finset (Fin q → Row d) :=
  univ.filter (Meets (fun _ => diag d))

lemma mem_systems {z : Fin q → Row d} :
    z ∈ systems d q ↔ ∀ i j, (z i).1 ⬝ᵥ (z j).2 = if i = j then 1 else 0 := by
  unfold systems
  rw [Finset.mem_filter, and_iff_right (mem_univ _)]
  unfold Meets
  simp only [diag, Finset.mem_filter, mem_univ, true_and, compatible]
  constructor
  · rintro ⟨hm, hc⟩ i j
    by_cases h : i = j
    · subst i; simpa using hm j
    · rw [if_neg h]; exact (hc j i (Ne.symm h)).1
  · intro h
    exact ⟨fun i => by simpa using h i i, fun i j hij =>
      ⟨by simpa [Ne.symm hij] using h j i,
       by rw [dotProduct_comm]; simpa [hij] using h i j⟩⟩

lemma systems_nonempty (h : q ≤ d) : (systems d q).Nonempty := by
  let v := fun i : Fin q => (Pi.single (Fin.castLE h i) 1 : V d)
  refine ⟨fun i => (v i, v i), mem_systems.mpr ?_⟩
  intro i j
  change v i ⬝ᵥ v j = _
  simp [v, dotProduct_single, Pi.single_apply, eq_comm]

lemma count_card (q : ℕ) (B : Fin q → Finset (Row d)) :
    count q (fun i => B i ∩ diag d) =
    factor q * (((systems d q).filter (fun z => ∀ i, z i ∈ B i)).card : ℝ) := by
  rw [count_as_sum, sum_boole]
  congr 3
  ext z
  unfold systems
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, Meets, mem_inter, forall_and]
  tauto

lemma count_diag_card (d q : ℕ) :
    count q (fun _ => diag d) = factor q * ((systems d q).card : ℝ) := by
  rw [count_as_sum, sum_boole]
  rfl

theorem probability_eq (B : Fin q → Finset (Row d)) :
    rowProbability B =
    (((systems d q).filter (fun z => ∀ i, z i ∈ B i)).card : ℝ) /
      ((systems d q).card : ℝ) := by
  rw [rowProbability, count_card, count_diag_card, mul_div_mul_left _ _ (factor_pos q).ne']

/-- Event form with an explicit ratio of numbers of dual systems. -/
theorem event_bound (hd : 1000 * q ≤ d) (B : Fin q → Finset (Row d)) :
    (((systems d q).filter (fun z => ∀ i, z i ∈ B i)).card : ℝ) /
      ((systems d q).card : ℝ) ≤ 8 ^ q * ∏ i, density (B i) ^ ((3:ℝ)/4) := by
  rw [← probability_eq]
  exact joint_hit hd B


/-! ## Nonnegative row functions via finite geometric levels -/

/-- Root mean square in the ambient independent-pair law. -/
def rms (f : Row d → ℝ) : ℝ :=
  Real.sqrt ((∑ x : Row d, f x ^ 2) / size d ^ 2)

lemma rms_nn (f : Row d → ℝ) : 0 ≤ rms f := Real.sqrt_nonneg _

lemma rms_id (f : Row d → ℝ) :
    rms f ^ 2 * size d ^ 2 = ∑ x : Row d, f x ^ 2 := by
  unfold rms
  have h := size_pos d
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]

lemma point_le (f : Row d → ℝ) (x : Row d) :
    f x ≤ rms f * size d := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (rms_nn f) (size_pos d).le)
  rw [mul_pow, rms_id]
  exact single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

lemma density_nn (S : Finset (Row d)) : 0 ≤ density S := by
  unfold density; positivity

lemma density_univ (d : ℕ) : density (univ : Finset (Row d)) = 1 := by
  unfold density
  rw [card_univ, card_Row, div_self (pow_ne_zero _ (size_pos d).ne')]

def layer (f : Row d → ℝ) (i : ℕ) : Finset (Row d) :=
  univ.filter fun x => rms f * (25/16:ℝ) ^ i ≤ f x

lemma layer_bound (f : Row d → ℝ) (hf : 0 < rms f) (i : ℕ) :
    density (layer f i) * ((25/16:ℝ)^i)^2 ≤ 1 := by
  have hn := size_pos d
  have e : ((layer f i).card:ℝ) * (rms f * (25/16:ℝ)^i)^2 ≤ rms f ^ 2 * size d ^ 2 := by
    rw [rms_id]
    calc
      _ = ∑ _x ∈ layer f i, (rms f * (25/16:ℝ)^i)^2 := by simp
      _ ≤ ∑ x ∈ layer f i, f x ^ 2 := by
        apply sum_le_sum
        intro x hx
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hx).2 _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold density
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  apply le_of_mul_le_mul_right _ (show 0 < rms f ^2 by positivity)
  rw [mul_pow] at e
  linarith

lemma layer_decay (f : Row d → ℝ) (hf : 0 < rms f) (i : ℕ) :
    (25/16:ℝ)^i * density (layer f i) ^ ((3:ℝ)/4) ≤ (4/5:ℝ)^i := by
  let a := (25/16:ℝ)^i
  let z := density (layer f i)
  have hz : 0 ≤ z := density_nn _
  have he : (z ^ ((3:ℝ)/4))^4 = z^3 := by
    rw [← Real.rpow_mul_natCast hz, show (3:ℝ)/4 * (↑(4:ℕ):ℝ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  have ha : 0 < a := by unfold a; positivity
  have hb : z * a ^ 2 ≤ 1 := layer_bound f hf i
  change a * z ^ ((3:ℝ)/4) ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < a ^ 2 by positivity)
  calc
    _ = (z * a ^ 2)^3 := by rw [mul_pow, he]; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hb
    _ = ((4/5:ℝ)^i)^4 * a^2 := by
      unfold a
      rw [← pow_mul, ← pow_mul, Nat.mul_comm i 4, Nat.mul_comm i 2,
        pow_mul, pow_mul, ← mul_pow]
      norm_num

def levels (f : Row d → ℝ) {n : ℕ} : Option (Fin n) → Finset (Row d)
  | none => univ
  | some i => layer f i

def coeff (f : Row d → ℝ) {n : ℕ} : Option (Fin n) → ℝ
  | none => rms f
  | some i => 9/16 * rms f * (25/16:ℝ)^i.val

lemma coeff_nn (f : Row d → ℝ) {n : ℕ} (j : Option (Fin n)) : 0 ≤ coeff f j := by
  have h := rms_nn f
  cases j <;> simp only [coeff] <;> positivity

lemma levels_cover_aux (f : Row d → ℝ) (x : Row d) (n : ℕ) :
    min (f x) (rms f * (25/16:ℝ)^n) ≤
      rms f + ∑ i ∈ range n, if x ∈ layer f i then
        (9/16:ℝ) * rms f * (25/16:ℝ)^i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, pow_succ]
    by_cases hx : x ∈ layer f n
    · have he := (mem_filter.mp hx).2
      rw [if_pos hx]
      rw [min_eq_right he] at ih
      exact (min_le_right _ _).trans (by linarith)
    · have he : f x < rms f * (25/16:ℝ)^n :=
        lt_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [if_neg hx, add_zero]
      rw [min_eq_left he.le] at ih
      exact (min_le_left _ _).trans ih

lemma levels_cover (f : Row d → ℝ) {n : ℕ} (hn : size d ≤ (25/16:ℝ)^n) (x : Row d) :
    f x ≤ ∑ j : Option (Fin n), if x ∈ levels f j then coeff f j else 0 := by
  have h := levels_cover_aux f x n
  have hl := (point_le f x).trans (mul_le_mul_of_nonneg_left hn (rms_nn f))
  rw [min_eq_left hl] at h
  rw [Fintype.sum_option]
  simp only [levels, coeff, mem_univ, if_true]
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

lemma level_cost (f : Row d → ℝ) (n : ℕ) :
    ∑ j : Option (Fin n), coeff f j * density (levels f j) ^ ((3:ℝ)/4) ≤ 4 * rms f := by
  rw [Fintype.sum_option]
  simp only [levels, coeff, density_univ, Real.one_rpow, mul_one]
  have hr := rms_nn f
  calc
    _ ≤ rms f + ∑ i : Fin n, 9/16 * rms f * (4/5:ℝ)^i.val := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i _
      rcases hr.eq_or_lt with h|h
      · simp [← h]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (layer_decay f h _) (by positivity)
    _ = rms f + (9/16 * rms f) * ∑ i : Fin n, (4/5:ℝ)^i.val := by rw [mul_sum]
    _ ≤ 4 * rms f := by
      have H : ∑ i : Fin n, (4/5:ℝ)^i.val ≤ 5 := by
        rw [Fin.sum_univ_eq_sum_range]
        have e := geom_sum_mul (4/5:ℝ) n
        linarith [show 0 ≤ (4/5:ℝ)^n by positivity]
      nlinarith


/-- Nonnegative functions of the rows of a uniform dual system obey the
L² estimate with constant 32. The finite geometric decomposition replaces
the continuous integral used for constant 24 in the manuscript. -/
theorem moment_bound (hd : 1000 * q ≤ d) (f : Fin q → Row d → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) :
    (∑ z ∈ systems d q, ∏ i, f i (z i)) / (systems d q).card ≤
      32^q * ∏ i, rms (f i) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (size d) (by norm_num : (1:ℝ) < 25/16)
  let A := systems d q
  let v := fun (j : Fin q → Option (Fin n)) => ∏ i, coeff (f i) (j i)
  let S := fun (j : Fin q → Option (Fin n)) i => levels (f i) (j i)
  have hv (j : Fin q → Option (Fin n)) : 0 ≤ v j := prod_nonneg fun i _ => coeff_nn _ _
  have individual (z : Fin q → Row d) :
      (∏ i, f i (z i)) ≤ ∑ j : Fin q → Option (Fin n),
        if ∀ i, z i ∈ S j i then v j else 0 := by
    refine (prod_le_prod (fun i _ => hf i (z i))
      (fun i _ => levels_cover (f i) hn.le (z i))).trans ?_
    rw [Fintype.prod_sum]
    apply sum_le_sum
    intro j _
    simp only [prod_ite_zero, mem_univ, true_implies, v, S]
    exact le_rfl
  have hsingle (j : Fin q → Option (Fin n)) :
      (∑ z ∈ A, if ∀ i, z i ∈ S j i then v j else 0) / A.card ≤
      8^q * ∏ i, (coeff (f i) (j i) * density (levels (f i) (j i)) ^ ((3:ℝ)/4)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, prod_mul_distrib]
    calc
      _ = v j * (((A.filter (fun z => ∀ i, z i ∈ S j i)).card:ℝ) / A.card) := by ring
      _ ≤ v j * (8^q * ∏ i, density (S j i) ^ ((3:ℝ)/4)) :=
        mul_le_mul_of_nonneg_left (event_bound hd (S j)) (hv j)
      _ = _ := by unfold S v; ring
  calc
    _ ≤ (∑ z ∈ A, ∑ j : Fin q → Option (Fin n),
        if ∀ i, z i ∈ S j i then v j else 0) / A.card :=
      div_le_div_of_nonneg_right (sum_le_sum fun z _ => individual z) (Nat.cast_nonneg _)
    _ ≤ ∑ j : Fin q → Option (Fin n),
        8^q * ∏ i, (coeff (f i) (j i) * density (levels (f i) (j i)) ^ ((3:ℝ)/4)) := by
      rw [sum_comm, sum_div]
      exact sum_le_sum fun j _ => hsingle j
    _ = 8^q * ∏ i, ∑ r : Option (Fin n),
        coeff (f i) r * density (levels (f i) r) ^ ((3:ℝ)/4) := by
      rw [Fintype.prod_sum, mul_sum]
    _ ≤ 8^q * ∏ i, (4 * rms (f i)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply prod_le_prod _ (fun i _ => level_cost (f i) n)
      intro i _
      exact sum_nonneg fun j _ => mul_nonneg (coeff_nn _ _)
        (Real.rpow_nonneg (density_nn _) _)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
        ← mul_pow]
      norm_num


/-! ## Tensorization over independent path edges -/

abbrev System (d q : ℕ) := ↥(systems d q)

/-- Uniform average on an explicitly finite type. -/
def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

def norm2 {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  Real.sqrt (avg (fun x => f x ^ 2))

variable {m : ℕ}

lemma avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_mul {α : Type} [Fintype α] (a : ℝ) (f : α → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

lemma avg_succ {α : Type} [Fintype α] (f : (Fin (m+1) → α) → ℝ) :
    avg f = avg (fun x : α => avg (fun z : Fin m → α => f (Fin.cons x z))) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)) f, Fintype.sum_prod_type,
    ← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (m+1) => α)), Fintype.card_prod,
    Nat.cast_mul, ← sum_div, div_div, mul_comm (Fintype.card α : ℝ)]
  rfl

lemma norm2_succ (f : (Fin (m+1) → Row d) → ℝ) :
    norm2 f = rms (fun x => norm2 (fun z : Fin m → Row d => f (Fin.cons x z))) := by
  unfold norm2 rms
  rw [avg_succ]
  congr 1
  unfold avg
  rw [card_Row]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Real.sq_sqrt (by positivity)]

lemma moment_avg (hd : 1000 * q ≤ d) (f : Fin q → Row d → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) :
    avg (fun z : System d q => ∏ i, f i (z.val i)) ≤
      32^q * ∏ i, rms (f i) := by
  unfold avg System
  rw [sum_coe_sort (systems d q) (fun z => ∏ i, f i (z i)), Fintype.card_coe]
  exact moment_bound hd f hf

/-- Independent uniform dual systems at m edges. Each row function may
use its entire trajectory, and the norms on the right use independent
uniform labels on all edges. -/
theorem tensor_bound (hd : 1000 * q ≤ d) (m : ℕ)
    (f : Fin q → (Fin m → Row d) → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    avg (fun z : Fin m → System d q => ∏ i, f i (fun j => (z j).val i)) ≤
      32^(m*q) * ∏ i, norm2 (f i) := by
  induction m with
  | zero =>
    have eq (i : Fin q) (z : Fin 0 → Row d) : norm2 (f i) = f i z := by
      unfold norm2 avg
      rw [Fintype.sum_unique]
      simp [Real.sqrt_sq (hf i _)]
      exact congrArg (f i) (Subsingleton.elim _ _)
    rw [avg, Fintype.sum_unique]
    simp [norm2, avg, Real.sqrt_sq (hf _ _)]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    rw [← eq i]
    exact eq i _
  | succ m ih =>
    let g := fun i (x : Row d) => norm2 (fun z : Fin m → Row d => f i (Fin.cons x z))
    have hg (i : Fin q) (x : Row d) : 0 ≤ g i x := Real.sqrt_nonneg _
    rw [avg_succ]
    calc
      _ ≤ avg (fun x : System d q =>
            32^(m*q) * ∏ i, g i (x.val i)) := by
        apply avg_mono
        intro x
        have e (z : Fin m → System d q) (i : Fin q) :
            (fun j => (Fin.cons (α := fun _ : Fin (m+1) => System d q) x z j).val i)
              = Fin.cons (α := fun _ : Fin (m+1) => Row d) (x.val i)
                (fun j => (z j).val i) := by
          funext j
          cases j using Fin.cases <;> simp
        simp_rw [e]
        exact ih (fun i z => f i (Fin.cons (x.val i) z)) (fun i _ => hf _ _)
      _ ≤ 32^(m*q) * (32^q * ∏ i, rms (g i)) := by
        rw [avg_mul]
        exact mul_le_mul_of_nonneg_left (moment_avg hd g hg) (by positivity)
      _ = _ := by
        rw [Nat.succ_mul, pow_add, mul_assoc]
        have e (i : Fin q) : norm2 (f i) = rms (g i) := norm2_succ _
        simp_rw [e]


/-! ## Independent endpoint labels and row tests in [0,1] -/

lemma avg_nonneg {α : Type} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg f := div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma avg_prod {α : Type} [Fintype α] (f : Fin q → α → ℝ) :
    avg (fun z : Fin q → α => ∏ i, f i (z i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [← Fintype.prod_sum f, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

lemma avg_unit_sq {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : avg f ^ 2 ≤ avg f := by
  have hn := avg_nonneg fun x => (hf x).1
  have he : avg f ≤ 1 := by
    have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
    refine (avg_mono (g := fun _ => 1) (fun x => (hf x).2)).trans ?_
    simp [avg, hc.ne']
  nlinarith

/-- Conditional on all matrices, the unused endpoints are independent
uniform pairs. Under the independent reference law, the full path and
one extra pair encode all 2(m+1) label vectors of a row. -/
theorem path_test (hd : 1000 * q ≤ d)
    (f : Fin q → (Fin m → Row d) → Row d → ℝ)
    (hf : ∀ i z a, 0 ≤ f i z a ∧ f i z a ≤ 1) :
    avg (fun z : Fin m → System d q =>
      avg (fun a : Fin q → Row d => ∏ i, f i (fun j => (z j).val i) (a i))) ≤
      32^(m*q) * ∏ i, Real.sqrt (avg (fun y => avg (f i y))) := by
  let g := fun i y => avg (f i y)
  have hg (i : Fin q) (y : Fin m → Row d) : 0 ≤ g i y :=
    avg_nonneg (fun a => (hf i y a).1)
  have H (z : Fin m → System d q) :
      avg (fun a : Fin q → Row d => ∏ i, f i (fun j => (z j).val i) (a i)) =
      ∏ i, g i (fun j => (z j).val i) :=
    avg_prod (fun i => f i (fun j => (z j).val i))
  simp_rw [H]
  apply (tensor_bound hd m g hg).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod (fun _ _ => Real.sqrt_nonneg _)
  intro i _
  exact Real.sqrt_le_sqrt (avg_mono fun y => avg_unit_sq _ (hf i y))

/-- Joint tail for any selected slots in the full system. Other slots
are given the constant-one function. No marginalization theorem about
uniform invertible matrices is needed. -/
theorem selected_rows (hd : 1000 * q ≤ d) (s : Finset (Fin q))
    (f : Fin q → (Fin m → Row d) → Row d → ℝ)
    (hf : ∀ i z a, 0 ≤ f i z a ∧ f i z a ≤ 1)
    (b : ℝ) (hb : ∀ i ∈ s, avg (fun y => avg (f i y)) ≤ b) :
    avg (fun z : Fin m → System d q => avg (fun a : Fin q → Row d =>
      if ∀ i ∈ s, 1/4 ≤ f i (fun j => (z j).val i) (a i) then (1:ℝ) else 0)) ≤
      4^s.card * (32^(m*q) * Real.sqrt b ^ s.card) := by
  let g := fun i y a => if i ∈ s then f i y a else 1
  have hg (i : Fin q) (y : Fin m → Row d) (a : Row d) : 0 ≤ g i y a ∧ g i y a ≤ 1 := by
    unfold g
    split
    · exact hf i y a
    · norm_num
  have hp (z : Fin m → System d q) (a : Fin q → Row d) :
      (if ∀ i ∈ s, 1/4 ≤ f i (fun j => (z j).val i) (a i) then (1:ℝ) else 0) ≤
      4^s.card * ∏ i, g i (fun j => (z j).val i) (a i) := by
    split
    · rename_i h
      have eq : (∏ i, g i (fun j => (z j).val i) (a i)) =
          ∏ i ∈ s, f i (fun j => (z j).val i) (a i) := by
        unfold g
        rw [← prod_filter]
        simp
      rw [eq]
      have hprod := prod_le_prod (s := s) (f := fun _ => (1:ℝ)/4)
        (fun _ _ => by norm_num) (fun i hi => h i hi)
      rw [prod_const] at hprod
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (4:ℝ)^s.card))
      rw [← mul_pow]
      norm_num
    · exact mul_nonneg (by positivity) (prod_nonneg fun i _ => (hg i _ _).1)
  have hrow (i : Fin q) : Real.sqrt (avg (fun y => avg (g i y))) ≤
      (if i ∈ s then Real.sqrt b else 1) := by
    by_cases hi : i ∈ s
    · simp only [g, if_pos hi]
      exact Real.sqrt_le_sqrt (hb i hi)
    · have hs : 0 < (Fintype.card (Row d) : ℝ) := by exact_mod_cast Fintype.card_pos
      have ht : 0 < (Fintype.card (Fin m → Row d) : ℝ) := by exact_mod_cast Fintype.card_pos
      have H : avg (fun _ : Row d => (1:ℝ)) = 1 := by
        unfold avg
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hs.ne']
      have H' : avg (fun _ : Fin m → Row d => (1:ℝ)) = 1 := by
        unfold avg
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, div_self ht.ne']
      simp [g, hi, H, H']
  have hcard := prod_le_prod (s := univ)
    (fun i _ => Real.sqrt_nonneg (avg (fun y => avg (g i y)))) (fun i _ => hrow i)
  rw [← prod_filter, show univ.filter (fun i => i ∈ s) = s by ext; simp, prod_const] at hcard
  refine (avg_mono (fun z => avg_mono (fun a => hp z a))).trans ?_
  simp_rw [avg_mul]
  exact mul_le_mul_of_nonneg_left ((path_test hd g hg).trans
    (mul_le_mul_of_nonneg_left hcard (by positivity))) (by positivity)

end Flagship.Dual
