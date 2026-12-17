import CliqueResilience

/-!
# First-order counting cost of forbidding sets of different ranks
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def factor (s : ℕ) : ℝ := 2^(s.choose 2)
def mass (q : ℝ) (F : Finset (Point n)) := ∑ E ∈ F, q^E.card
def toll (q : ℝ) (F : Finset (Point n)) := ∑ E ∈ F, factor E.card * q^E.card
def shields (G F : Finset (Point n)) := ∀ C, Free G C → Free F C
def Capped (q : ℝ) (G : Finset (Point n)) :=
  ∀ S : Point n, S.Nonempty → mass q (G.filter (S ⊆ ·)) ≤ q^S.card

theorem factor_one (s : ℕ) : 1 ≤ factor s := one_le_pow₀ (by norm_num)
theorem factor_pos (s : ℕ) : 0 < factor s := by unfold factor; positivity

theorem factor_mono (hs : s ≤ h) : factor s ≤ factor h :=
  pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose _ hs)

theorem factor_succ (s : ℕ) : factor (s+1) = 2^s * factor s := by
  rw [factor,factor,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]

theorem mass_nn (hq : 0 ≤ q) (F : Finset (Point n)) : 0 ≤ mass q F :=
  sum_nonneg fun _ _ => by positivity

theorem mass_mono (hq : 0 ≤ q) (hh : F ⊆ G) : mass q F ≤ mass q G :=
  sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => by positivity

theorem mass_le (hq : 0 ≤ q) (F : Finset (Point n)) : mass q F ≤ toll q F :=
  sum_le_sum fun E _ => le_mul_of_one_le_left (by positivity) (factor_one _)

theorem toll_nn (hq : 0 ≤ q) (F : Finset (Point n)) : 0 ≤ toll q F :=
  (mass_nn hq F).trans (mass_le hq F)

theorem toll_le (hq : 0 ≤ q) (hf : Ranked h F) : toll q F ≤ factor h * mass q F := by
  rw [mass,mul_sum]
  exact sum_le_sum fun E he => mul_le_mul_of_nonneg_right (factor_mono (hf E he).2) (by positivity)

theorem mass_union (hq : 0 ≤ q) (F G : Finset (Point n)) :
    mass q (F ∪ G) ≤ mass q F + mass q G :=
  (le_add_of_nonneg_right (mass_nn hq (F ∩ G))).trans_eq sum_union_inter

theorem toll_union (hq : 0 ≤ q) (F G : Finset (Point n)) :
    toll q (F ∪ G) ≤ toll q F + toll q G :=
  (le_add_of_nonneg_right (toll_nn hq (F ∩ G))).trans_eq sum_union_inter

theorem Ranked.union (hf : Ranked h F) (hg : Ranked h G) : Ranked h (F ∪ G) :=
  fun E he => (mem_union.mp he).elim (hf E) (hg E)

theorem Ranked.mono (hf : Ranked h F) (hr : h ≤ r) : Ranked r F :=
  fun _ he => ⟨(hf _ he).1,(hf _ he).2.trans hr⟩

theorem toll_uniform (hf : Uniform F h) (q : ℝ) :
    toll q F = F.card * (factor h * q^h) := by
  unfold toll
  rw [sum_congr rfl (g:=fun _ => factor h * q^h) (fun E he => by rw [hf _ he]),
    sum_const,nsmul_eq_mul]

end
end Typical.Survival
