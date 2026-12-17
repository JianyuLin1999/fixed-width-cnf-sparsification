import Split

/-!
# Exponential averaging over unordered disjoint blocks

Use the same inequality twice: first for the cost of missing edges in
blocks of size p, then for the cost of falling outside the region in
blocks of size k. The averaging argument is deterministic.
-/
namespace Typical.Blocks
open Finset
open scoped Classical
noncomputable section
variable {n k p j l : ℕ}

theorem tangent_sum {X : Type*} (F : Finset X) (f : X → ℝ) {a : ℝ}
    (h : ∑ x ∈ F, f x = (F.card:ℝ) * a) :
    (F.card:ℝ) * Real.exp a ≤ ∑ x ∈ F, Real.exp (f x) := by
  calc
    _ = ∑ x ∈ F, ((f x - a) + 1) * Real.exp a := by
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,h]
      simp
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      exact (le_div_iff₀ (Real.exp_pos a)).mp (by
        rw [← Real.exp_sub]
        exact Real.add_one_le_exp _)

def weight (D : Graph n k) (b : ℝ) (l : ℕ) (X : Point n) : ℝ :=
  Real.exp (-(b*l)*density D X)

theorem weight_pos (D : Graph n k) (b : ℝ) (l : ℕ) (X : Point n) :
    0 < weight D b l X := Real.exp_pos _

theorem weight_le_one (D : Graph n k) {b : ℝ} (hb : 0 ≤ b) (l : ℕ) (X : Point n) :
    weight D b l X ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hb (Nat.cast_nonneg _)))
    (by unfold density missing; positivity)

theorem weight_small (D : Graph n k) {b : ℝ} (hb : 0 ≤ b)
    (X : Point n) (hc : X.card = p) (hk : k ≤ p) (h : X ∉ layer p D) :
    weight D b 1 X ≤ Real.exp (-(b / p.choose k)) := by
  have hn : ¬ edges n k X ⊆ D :=
    fun hs => h (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,hc⟩)
  have hm : (1:ℝ) ≤ missing D X :=
    by unfold missing; exact_mod_cast (show 1 ≤ misses (edges n k) D X from card_pos.mpr (sdiff_nonempty.mpr hn))
  have hp : (0:ℝ) < p.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [weight,density,hc,Nat.cast_one,mul_one,Real.exp_le_exp]
  field_simp
  nlinarith

theorem step (D : Graph n k) (b : ℝ)
    (X : Point n) (hk : k ≤ p) (hx : X.card = p + j)
    (hj : k ≤ j ∨ l = 0) :
    ((p+j).choose p:ℝ) * weight D b (l+1) X ≤
      ∑ U ∈ X.powersetCard p, weight D b 1 U * weight D b l (X \ U) := by
  have hp : p ≤ X.card := by omega
  have hs : ∑ U ∈ X.powersetCard p, (-(b*l)*density D (X \ U)) =
      ((p+j).choose p:ℝ) * (-(b*l)*density D X) := by
    rcases hj with hj | rfl
    · rw [← mul_sum,sum_complement X p hp (density D),
        density_sum D X (show k ≤ X.card-p by omega),Nat.choose_symm hp,hx]
      ring
    · simp
  have he : ((p+j).choose p:ℝ) = ((X.powersetCard p).card:ℝ) := by
    rw [card_powersetCard,hx]
  simp only [weight, ← Real.exp_add]
  rw [he]
  apply tangent_sum
  rw [sum_add_distrib,hs,← mul_sum,density_sum D X hk,card_powersetCard,hx]
  push_cast
  ring

theorem block_step (D : Graph n k) (b : ℝ) (hk : k ≤ p)
    (hj : k ≤ j ∨ l = 0)
    {F A : Finset (Point n)} {B : Point n → Finset (Point n)}
    (hf : ∀ X ∈ F, X.card = p+j)
    (h : ∀ U T, U ∈ A ∧ T ∈ B U ↔ Disjoint U T ∧ U.card = p ∧ U ∪ T ∈ F) :
    ((p+j).factorial:ℝ) * ∑ X ∈ F, weight D b (l+1) X ≤
      (p.factorial:ℝ) * ∑ U ∈ A, weight D b 1 U *
        ((j.factorial:ℝ) * ∑ T ∈ B U, weight D b l T) := by
  have hs : ((p+j).choose p:ℝ) * ∑ X ∈ F, weight D b (l+1) X ≤
      ∑ U ∈ A, ∑ T ∈ B U, weight D b 1 U * weight D b l T := by
    rw [mul_sum,← sum_split h]
    exact sum_le_sum fun X hX => step D b X hk (hf X hX) hj
  have hid : ((p+j).factorial:ℝ) =
      (p.factorial:ℝ) * j.factorial * ((p+j).choose p:ℝ) := by
    have he := Nat.choose_mul_factorial_mul_factorial (show p ≤ p+j by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast (show (p+j).factorial = _ from by rw [← he]; ring)
  rw [hid,mul_assoc (_ * (j.factorial:ℝ))]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun U _ => by rw [← mul_sum, mul_left_comm]

end
end Typical.Blocks

namespace Typical.Blocks
open Finset
open scoped Classical
noncomputable section
variable {n k j p m : ℕ}

def sets (n t : ℕ) : Finset (Point n) := (univ : Point n).powersetCard t

@[simp] theorem mem_sets {X : Point n} : X ∈ sets n p ↔ X.card = p := by
  simp [sets]

@[simp] theorem card_sets (n p : ℕ) : (sets n p).card = n.choose p := by
  simp [sets]

theorem as_edges {G : Type*} [AddCommMonoid G] (g : Point n → G) :
    ∑ X ∈ sets n k, g X = ∑ e : Edge n k, g e.val :=
  sum_subtype _ (fun _ => Iff.rfl) g

theorem split_sets (U T : Point n) :
    U ∈ sets n k ∧ T ∈ (sets n j).filter (Disjoint U) ↔
      Disjoint U T ∧ U.card = k ∧ U ∪ T ∈ sets n (k+j) := by
  rw [mem_filter,mem_sets,mem_sets,mem_sets]
  constructor
  · rintro ⟨hu,ht,hd⟩
    exact ⟨hd,hu,by rw [card_union_of_disjoint hd,hu,ht]⟩
  · rintro ⟨hd,hu,hc⟩
    rw [card_union_of_disjoint hd,hu] at hc
    exact ⟨hu,by omega,hd⟩

theorem edge_swap {G : Type*} [AddCommMonoid G] (g : Point n → Point n → G) :
    ∑ X ∈ sets n (k+j), ∑ U ∈ X.powersetCard k, g U (X \ U) =
      ∑ Y ∈ sets n j, ∑ e : Edge n k, if Disjoint e.val Y then g e.val Y else 0 := by
  rw [sum_split (A:=sets n k) (B:=fun U => (sets n j).filter (Disjoint U)) split_sets,
    as_edges]
  simp_rw [sum_filter]
  rw [sum_comm]

/-- The sum of weights for all l-block configurations, omitting
the disjointness constraint only at the final inequality. -/
theorem free_blocks (D : Graph n k) (b : ℝ) (hk : k ≤ p) (l : ℕ) :
    ((p*l).factorial:ℝ) * ∑ X ∈ sets n (p*l), weight D b l X ≤
      ((p.factorial:ℝ) * ∑ U ∈ sets n p, weight D b 1 U) ^ l := by
  induction l with
  | zero => simp [sets,weight]
  | succ l ih =>
    rw [Nat.mul_succ, Nat.add_comm, pow_succ']
    have hj : k ≤ p*l ∨ l = 0 := by
      by_cases hl : l = 0
      · exact Or.inr hl
      exact Or.inl (hk.trans (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hl)))
    refine (block_step D b hk hj (B:=fun U => (sets n (p*l)).filter (Disjoint U))
      (A:=sets n p) (fun _ hX => mem_sets.mp hX) split_sets).trans ?_
    rw [mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (weight_pos _ _ _ _).le
    refine le_trans ?_ ih
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (weight_pos _ _ _ _).le))
      (by positivity)

theorem kset_layer (D : Graph n k) (e : Edge n k) :
    e.val ∈ layer k D ↔ e ∈ D := by
  have hc := (mem_powersetCard.mp e.property).2
  simp only [layer,mem_filter,hc,and_true,clique_iff]
  constructor
  · exact fun h => h e Subset.rfl
  intro h z hz
  have he := eq_of_subset_of_card_le hz (show e.val.card ≤ z.val.card by
    rw [hc,(mem_powersetCard.mp z.property).2])
  rwa [show z = e from Subtype.ext he]

theorem one_block (D : Graph n k) {b : ℝ} (hb : 0 ≤ b) :
    ∑ U ∈ sets n k, weight D b 1 U ≤ (D.card:ℝ) + n.choose k * Real.exp (-b) := by
  rw [as_edges]
  calc
    _ ≤ ∑ e : Edge n k, ((if e ∈ D then (1:ℝ) else 0) + Real.exp (-b)) := by
      apply sum_le_sum
      intro e _
      by_cases he : e ∈ D
      · rw [if_pos he]
        exact (weight_le_one _ hb _ _).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      rw [if_neg he,zero_add]
      have hu := weight_small D hb e.val (mem_powersetCard.mp e.property).2 le_rfl
        (mt (kset_layer _ _).mp he)
      simpa using hu
    _ = _ := by
      rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,card_univ,edge_count,filter_mem_eq_inter,univ_inter]

/-- If a k-region has density ≤d, its exponential tilt of a random
p-set is at most (d + exp(-b))^(p/k) in ordered normalization. -/
theorem region_blocks (D : Graph n k) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : (D.card:ℝ) ≤ d * n.choose k) (m : ℕ) :
    ((k*m).factorial:ℝ) * ∑ X ∈ sets n (k*m), weight D b m X ≤
      ((n:ℝ)^(k*m)) * (d + Real.exp (-b))^m := by
  apply (free_blocks D b le_rfl m).trans
  rw [pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ _ _ m
  · exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => (weight_pos _ _ _ _).le))
  apply (mul_le_mul_of_nonneg_left (one_block D hb)
    (by positivity : 0 ≤ (k.factorial:ℝ))).trans
  have hf : (k.factorial:ℝ) * n.choose k ≤ (n:ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸
      Nat.descFactorial_le_pow n k : k.factorial * n.choose k ≤ n^k)
  calc
    _ ≤ (k.factorial:ℝ) * (d * n.choose k + n.choose k * Real.exp (-b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (k.factorial:ℝ)*n.choose k*(d + Real.exp (-b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

end
end Typical.Blocks
